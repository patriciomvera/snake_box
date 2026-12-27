import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s24147 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131955624009812) (lf 155655) (lf 155655)) (node (lf 1482931) (lf 1152996279988125704) (lf 1482931) (lf 1482931)) (lf 53332555767837) (lf 3227907)) (node (node (lf 10604380294) (lf 131951864692764) (lf 10604380294) (lf 10604380294)) (node (lf 68723839311901) (lf 7305793443383040573466) (lf 68723839311901) (lf 68723839311901)) (lf 130307497681093) (lf 3293509)) (node (node (lf 4093878285) (lf 1080987069293789256) (lf 4093878285) (lf 4093878285)) (node (lf 1728707) (lf 8707863105269526151228) (lf 1728707) (lf 1728707)) (lf 2023635) (lf 107212585435160)) (node (node (lf 15503532199) (lf 1062957276212330564) (lf 15503532199) (lf 15503532199)) (lf 184724396580942) (lf 141304224768189) (lf 131954482937896))) (node (node (node (lf 13221568645) (lf 1117018065000661092) (lf 13221568645) (lf 13221568645)) (node (lf 1564851) (lf 7305703363693911605260) (lf 1564851) (lf 1564851)) (lf 8265136760400524181660) (lf 3260685)) (node (node (lf 945853788618670227) (lf 9371720695450234617886) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103915996946589) (lf 8707854079378573721626) (lf 103915996946589) (lf 103915996946589)) (lf 8121016393) (lf 3539287)) (node (node (lf 1288081174635470870) (lf 846775145363636232) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 98530627489893313900199942) (lf 9445795923012080205892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712114357) (lf 878287699444989976)) (node (node (lf 1409186) (lf 5682227753418909384712) (lf 1409186) (lf 1409186)) (lf 16443416773) (lf 9445872513900345000124) (lf 109964249595950))) (node (node (node (lf 1122313) (lf 131951865495580) (lf 1122313) (lf 1122313)) (node (lf 12953526453) (lf 8191237151226128269324) (lf 12953526453) (lf 12953526453)) (lf 1008928926708973726) (lf 3490077)) (node (node (lf 14429642899) (lf 1080973873006575656) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 891809488611885104) (lf 8523341871) (lf 8523341871)) (lf 1639378441399468076) (lf 3539303)) (node (node (lf 10537345169) (lf 1112492472388780058) (lf 10537345169) (lf 10537345169)) (node (lf 44535120437257) (lf 1153051255569743952) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 107212853067804)) (node (node (lf 11879686285) (lf 8191047997842755108872) (lf 11879686285) (lf 11879686285)) (lf 14430052505) (lf 70927023841401) (lf 1144021519816441908))) (node (node (node (lf 106507) (lf 9371846792941266337816) (lf 106507) (lf 106507)) (node (lf 16845873339) (lf 9445732841830971326476) (lf 16845873339) (lf 16845873339)) (lf 17248821469) (lf 3506491)) (node (node (lf 87421711769747) (lf 1117024660258488360) (lf 87421711769747) (lf 87421711769747)) (node (lf 11806492703664705568816) (lf 8117450201319434911804) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 2080998) (lf 3449251)) (node (node (lf 1859747) (lf 103366106153020) (lf 1859747) (lf 1859747)) (lf 1794243) (lf 17114816699) (lf 954870333990141982)) (node (node (lf 106114751766697) (lf 8707709954294892953608) (lf 106114751766697) (lf 106114751766697)) (lf 1794139) (lf 141304358904001) (lf 1116999922857476160)))) (node (node (node (node (lf 1106053) (lf 1008923977362178134) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 8707863076682223829000) (lf 1482805) (lf 1482805)) (lf 12839366271999406669852) (lf 3416479)) (node (node (lf 1294470) (lf 9371846795140289593372) (lf 1294470) (lf 1294470)) (node (lf 95509714830349899516968988) (lf 8707745992987516633114) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 129757741859012) (lf 3227975)) (node (node (lf 10478164998020038606860) (lf 9150611991234194735176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1459212463588810818) (lf 8117459212916736180292) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1859763) (lf 107214464483380)) (node (node (lf 3288670217) (lf 990900781685899334) (lf 3288670217) (lf 3288670217)) (lf 14698586323) (lf 141304224719085) (lf 878300894926897196))) (node (node (node (lf 1543577607) (lf 1117019164512288870) (lf 1543577607) (lf 1543577607)) (node (lf 2023615) (lf 8707655913298387664908) (lf 2023615) (lf 2023615)) (lf 9298167940976408625308) (lf 3227925)) (node (node (lf 5704687645) (lf 8264916056523206393896) (lf 5704687645) (lf 5704687645)) (node (lf 9298023808194401697964) (lf 7305757426680649449520) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8120999977) (lf 3277149)) (node (node (lf 1564831) (lf 135798813491208) (lf 1564831) (lf 1564831)) (node (lf 963880284776317062) (lf 1153030364848586822) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443547861) (lf 900827138058944536)) (node (node (lf 1417261) (lf 7305541231908302716936) (lf 1417261) (lf 1417261)) (lf 12618104422856248672278) (lf 2089087) (lf 138551552344110))) (node (node (node (lf 9740205152083657170950) (lf 1026913083681701928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953526441) (lf 8117459182130410602508) (lf 12953526441) (lf 12953526441)) (lf 53332690051153) (lf 3260709)) (node (node (lf 1253401) (lf 9298113868637915480104) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 9445624775231123537968) (lf 17114341567) (lf 17114341567)) (lf 139104396091565) (lf 3195245)) (node (node (lf 15101075613) (lf 846773490995847216) (lf 15101075613) (lf 15101075613)) (lf 110514274869385) (lf 17249018041) (lf 954870333855924252)) (node (node (lf 15906218125) (lf 7231916385199915925512) (lf 15906218125) (lf 15906218125)) (lf 15101239449) (lf 70927023808577) (lf 963877535123947578))) (node (node (node (lf 147337511018506) (lf 6346436651858344083484) (lf 147337511018506) (lf 147337511018506)) (node (lf 1548349) (lf 792718202181648410) (lf 1548349) (lf 1548349)) (lf 15369789603) (lf 3309885)) (node (node (lf 837756402579759250) (lf 9372080988917983051816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17248559295) (lf 891816085681651772) (lf 17248559295) (lf 17248559295)) (lf 141303419347121) (lf 3219847)) (node (node (lf 6778363945) (lf 1062952878165819452) (lf 6778363945) (lf 6778363945)) (lf 13758931085) (lf 70926889607277) (lf 1035935127282958366)) (node (node (lf 132503030833297) (lf 8117450172732132589576) (lf 132503030833297) (lf 132503030833297)) (lf 14967087323) (lf 141304224686305) (lf 963880284506996808)))) (node (node (node (node (lf 1204359) (lf 1026943873429831776) (lf 1204359) (lf 1204359)) (node (lf 1098981675520925874) (lf 6936669403027247153164) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 121510733455517) (lf 3178761)) (node (node (lf 1187977) (lf 1080987066340999196) (lf 1187977) (lf 1187977)) (node (lf 103916399665309) (lf 8191246166121964421146) (lf 103916399665309) (lf 103916399665309)) (lf 1892455) (lf 3244369)) (node (node (lf 103914386186381) (lf 9372081006510169096264) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747289221) (lf 990899676335702084) (lf 117111747289221) (lf 117111747289221)) (lf 8121131093) (lf 116561319952468)) (node (node (lf 97318121824393) (lf 129749620490291) (lf 97318121824393) (lf 97318121824393)) (lf 5704933445) (lf 141304224653501) (lf 1026927928967725100))) (node (node (node (lf 10134560903) (lf 138554572824700) (lf 10134560903) (lf 10134560903)) (node (lf 3825639449) (lf 846753701128798220) (lf 3825639449) (lf 3825639449)) (lf 69825498701855) (lf 3424537)) (node (node (lf 1237015) (lf 8265006128515753967656) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 8707709976285125509168) (lf 4362592315) (lf 4362592315)) (lf 1621361843396739112) (lf 3277151)) (node (node (lf 10671595665) (lf 891811141905858572) (lf 10671595665) (lf 10671595665)) (node (lf 1646665) (lf 8707863110767084290118) (lf 1646665) (lf 1646665)) (lf 991351) (lf 1026927927625547800)) (node (node (lf 33538393350157) (lf 8707493781512778776584) (lf 33538393350157) (lf 33538393350157)) (lf 14430036119) (lf 14093889002893308837950) (lf 900827139937992756))) (node (node (node (lf 110512261177481) (lf 131952939237420) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622825) (lf 990868890010124300) (lf 16711622825) (lf 16711622825)) (lf 1585337444088922204) (lf 3309873)) (node (node (lf 12416393353) (lf 9150593959243499175976) (lf 12416393353) (lf 12416393353)) (node (lf 1144019871287689374) (lf 1153018270220681264) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1080994217999302828) (lf 3285391)) (node (node (lf 864778000343957648) (lf 999895880608145456) (lf 864778000343957648) (lf 864778000343957648)) (lf 647235) (lf 8389615723) (lf 131954482839580)) (node (node (lf 130304812884109) (lf 8191147077034557440008) (lf 130304812884109) (lf 130304812884109)) (lf 15101141145) (lf 70926889394241) (lf 1144021520219095098))) (node (node (node (lf 112711552868493) (lf 7822176177757792567324) (lf 112711552868493) (lf 112711552868493)) (node (lf 68723839311931) (lf 9445525683944693301274) (lf 68723839311931) (lf 68723839311931)) (lf 827491) (lf 3408193)) (node (node (lf 981886983952621714) (lf 8412580087702768582708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526449) (lf 9445624781828193304636) (lf 12953526449) (lf 12953526449)) (lf 111830139851395718072385586) (lf 3441021)) (node (node (lf 1315106069726691362) (lf 891820490371940420) (lf 1315106069726691362) (lf 1315106069726691362)) (lf 1062970472097415308) (lf 68726792364093) (lf 878300894658461736)) (node (node (lf 132504104607889) (lf 891787498379329544) (lf 132504104607889) (lf 132504104607889)) (lf 14967070931) (lf 141303419248833) (lf 131954818703432)))) (node (node (node (node (lf 1597587) (lf 1135030264486920288) (lf 1597587) (lf 1597587)) (node (lf 516119) (lf 8117261023746805940236) (lf 516119) (lf 516119)) (lf 139103322218653) (lf 3326217)) (node (node (lf 11879456909) (lf 9150620974244193681436) (lf 11879456909) (lf 11879456909)) (node (lf 139100906021021) (lf 999883785980477466) (lf 139100906021021) (lf 139100906021021)) (lf 1108012517094375590) (lf 3375445)) (node (node (lf 121508719730829) (lf 1135039062794535012) (lf 121508719730829) (lf 121508719730829)) (node (lf 8412670170696942895236) (lf 8191345268403510935620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389566517) (lf 16107724944)) (node (node (lf 828759099802173576) (lf 999920069864292403) (lf 828759099802173576) (lf 828759099802173576)) (lf 14832804051) (lf 139104664395965) (lf 1135014320024813612))) (node (node (node (lf 1368199) (lf 1144052856904466556) (lf 1368199) (lf 1368199)) (node (lf 8120705081) (lf 9445579719443640451084) (lf 8120705081) (lf 8120705081)) (lf 140202833862815) (lf 3244315)) (node (node (lf 2080563219) (lf 7822320299542938452008) (lf 2080563219) (lf 2080563219)) (node (lf 4228341807) (lf 8117450194722365145136) (lf 4228341807) (lf 4228341807)) (lf 68726792429613) (lf 3440993)) (node (node (lf 12953313433) (lf 999897532962947084) (lf 12953313433) (lf 12953313433)) (node (lf 5436416071) (lf 1062970465587003472) (lf 5436416071) (lf 5436416071)) (lf 2040055) (lf 1135014318682636312)) (node (node (lf 7315365933) (lf 7231817306008113594376) (lf 7315365933) (lf 7315365933)) (lf 16711868629) (lf 17249067199) (lf 1035935128759353396))) (node (node (node (lf 7379454313395251101828) (lf 131954818285640) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11585104751533025091634) (lf 8191345237617185357836) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1843423) (lf 3522871)) (node (node (lf 85232590831888008332066826) (lf 1080989266169593896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 70922862567473) (lf 8707863098672456384560) (lf 70922862567473) (lf 70922862567473)) (lf 17047617766) (lf 3252619)) (node (node (lf 1008911880251703440) (lf 1153018270221000752) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 876635) (lf 17114833147) (lf 107212987285534)) (node (node (lf 35737416622121) (lf 7305757404690416893960) (lf 35737416622121) (lf 35737416622121)) (lf 1117015867253227672) (lf 141304359002337) (lf 1008913531800387648))) (node (node (node (lf 918828891648401540) (lf 1080956280014962716) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35738221977629) (lf 8117414153830718210074) (lf 35738221977629) (lf 35738221977629)) (lf 893029) (lf 3178821)) (node (node (lf 6241361947) (lf 9371810782835944980538) (lf 6241361947) (lf 6241361947)) (node (lf 565315) (lf 1153024867290447932) (lf 565315) (lf 565315)) (lf 2007251) (lf 3408255)) (node (node (lf 6912532515) (lf 999906875724562483) (lf 6912532515) (lf 6912532515)) (lf 53331750412361) (lf 114852675792889672121417788) (lf 963877533915988008)) (node (node (lf 1080969475564830864) (lf 9445624753240890982408) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 16846119067) (lf 9482770506746634698944) (lf 963886881576763476))))) (node (node (node (node (node (lf 286727) (lf 1117009268907638868) (lf 286727) (lf 286727)) (node (lf 1532083) (lf 8191345235418162102280) (lf 1532083) (lf 1532083)) (lf 68725987057693) (lf 3252619)) (node (node (lf 10604380294) (lf 1080969474154692636) (lf 10604380294) (lf 10604380294)) (node (lf 68723570810925) (lf 882790194729222170) (lf 68723570810925) (lf 68723570810925)) (lf 134706081079493) (lf 3342661)) (node (node (lf 6241361933) (lf 9371954905720602493000) (lf 6241361933) (lf 6241361933)) (node (lf 1859779) (lf 9445732868219250393148) (lf 1859779) (lf 1859779)) (lf 2056419) (lf 107212853870620)) (node (node (lf 15503515811) (lf 1112518863486812228) (lf 15503515811) (lf 15503515811)) (lf 184724396580936) (lf 139105067180253) (lf 1116999921246863400))) (node (node (node (lf 13221601413) (lf 1135032463510175844) (lf 13221601413) (lf 13221601413)) (node (lf 1466535) (lf 792710505600253964) (lf 1466535) (lf 1466535)) (lf 9298167940976811344028) (lf 3293453)) (node (node (lf 3557007385) (lf 9371846796239801221150) (lf 3557007385) (lf 3557007385)) (node (lf 139100905971885) (lf 8707863086577828479002) (lf 139100905971885) (lf 139100905971885)) (lf 8121016361) (lf 3178845)) (node (node (lf 1302683) (lf 1112492471180820488) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 990900775847329862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980549861) (lf 878294296514854936)) (node (node (lf 1523884) (lf 6493884492663606050824) (lf 1523884) (lf 1523884)) (lf 134705007206597) (lf 9445872513899808129212) (lf 116561319460910))) (node (node (node (lf 1188972293469052934) (lf 1134992877669023772) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12416622761) (lf 8707745985290935238668) (lf 12416622761) (lf 12416622761)) (lf 1144037465621479582) (lf 3440927)) (node (node (lf 10671546503) (lf 9150485872852442087464) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 8117459201921619902512) (lf 8523341855) (lf 8523341855)) (lf 139104396091621) (lf 3309929)) (node (node (lf 12953297049) (lf 882803943590625306) (lf 12953297049) (lf 12953297049)) (node (lf 4899512329) (lf 8707863122861712195676) (lf 4899512329) (lf 4899512329)) (lf 13872528070710259515448) (lf 878300893853155356)) (node (node (lf 15906250925) (lf 8707556831907562078216) (lf 15906250925) (lf 15906250925)) (lf 16711868569) (lf 70927023841377) (lf 878307492936286266))) (node (node (node (lf 221195) (lf 7895918118056491204636) (lf 221195) (lf 221195)) (node (lf 12819325083) (lf 6936768489915630878746) (lf 12819325083) (lf 12819325083)) (lf 2105569) (lf 3522875)) (node (node (lf 102815008792731) (lf 1135039058768003112) (lf 102815008792731) (lf 102815008792731)) (node (lf 11806492703664571351088) (lf 8191237177614407335996) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 17248952557) (lf 3506553)) (node (node (lf 6778331171) (lf 135802303152188) (lf 6778331171) (lf 6778331171)) (lf 14631403714) (lf 16846119099) (lf 963877533244899358)) (node (node (lf 132503030833321) (lf 9445579717244617195528) (lf 132503030833321) (lf 132503030833321)) (lf 6376104027) (lf 141304358772929) (lf 1135014321366990912)))) (node (node (node (node (lf 1204357) (lf 131955758227542) (lf 1204357) (lf 1204357)) (node (lf 499765) (lf 9445732839631948070920) (lf 499765) (lf 499765)) (lf 12839492374438441861148) (lf 3514795)) (node (node (lf 9731940489) (lf 1080980469271134236) (lf 9731940489) (lf 9731940489)) (node (lf 106115557187765) (lf 9445615755937240875034) (lf 106115557187765) (lf 106115557187765)) (lf 134155788370116) (lf 3162443)) (node (node (lf 10537361549) (lf 1080990367828721736) (lf 10537361549) (lf 10537361549)) (node (lf 1459221259681833026) (lf 8191246189211708604484) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 9224480056518695862450) (lf 107214867136570)) (node (node (lf 401449) (lf 1112510067527876678) (lf 401449) (lf 401449)) (lf 14295916691) (lf 141304224719069) (lf 878307491996762156))) (node (node (node (lf 2617319431) (lf 1135033563021803622) (lf 2617319431) (lf 2617319431)) (node (lf 1368215) (lf 9445525676248111906828) (lf 1368215) (lf 1368215)) (lf 1826911) (lf 3277077)) (node (node (lf 1243022086335823890) (lf 1080958479843557416) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 9298023808194401697948) (lf 846773492338098224) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6778593321) (lf 3342685)) (node (node (lf 1826975) (lf 990890333439754248) (lf 1826975) (lf 1826975)) (node (lf 1035937878814244998) (lf 8191345269503022563398) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443547829) (lf 954870333587488792)) (node (node (lf 4094042157) (lf 630578719991365640) (lf 4094042157) (lf 4094042157)) (lf 14430134471) (lf 14093889002893577470046) (lf 139651063988270))) (node (node (node (lf 1188989886728962057) (lf 131952670801960) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12953526425) (lf 8191246158425383026700) (lf 12953526425) (lf 12953526425)) (lf 70925010329693) (lf 3309861)) (node (node (lf 3825410057) (lf 1080981569588084776) (lf 3825410057) (lf 3825410057)) (node (lf 12819325087) (lf 990888681219424304) (lf 12819325087) (lf 12819325087)) (lf 132507057627309) (lf 3244397)) (node (node (lf 12953264273) (lf 846773494955343920) (lf 12953264273) (lf 12953264273)) (lf 13490512009) (lf 1153058410315284664) (lf 963877533110681628)) (node (node (lf 103915728511117) (lf 7305703361494888349704) (lf 103915728511117) (lf 103915728511117)) (lf 16711852233) (lf 70927023611969) (lf 1008913531397734458))) (node (node (node (lf 1206988891270258698) (lf 6862945485923151052828) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35738222026805) (lf 8117360110635189665818) (lf 35738222026805) (lf 35738222026805)) (lf 15504007331) (lf 3326269)) (node (node (lf 981871590655615122) (lf 8265105209906579554348) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953559225) (lf 8117459208518689669180) (lf 12953559225) (lf 12953559225)) (lf 140753663525040) (lf 3375485)) (node (node (lf 6778429481) (lf 1112518862949941308) (lf 6778429481) (lf 6778429481)) (lf 15906611405) (lf 70926889492573) (lf 1116999920575774750)) (node (node (lf 106114751733905) (lf 8191237149027105013768) (lf 106114751733905) (lf 106114751733905)) (lf 14832853203) (lf 141304224686273) (lf 1008916280780783688)))) (node (node (node (node (lf 1335431) (lf 1035951072684589152) (lf 1335431) (lf 1335431)) (node (lf 134152768102578) (lf 7231817308207136849932) (lf 134152768102578) (lf 134152768102578)) (lf 139103053766813) (lf 3211529)) (node (node (lf 11879456905) (lf 9371954881531346681884) (lf 11879456905) (lf 11879456905)) (node (lf 139100906021045) (lf 8707755000186771390490) (lf 139100906021045) (lf 139100906021045)) (lf 13208400238163494748198) (lf 3260753)) (node (node (lf 12684861581) (lf 9372063005305799114848) (lf 12684861581) (lf 12684861581)) (node (lf 8412670172896167502018) (lf 999906875724660804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8121131061) (lf 123158389719136)) (node (node (lf 101716705222793) (lf 129750358917200) (lf 101716705222793) (lf 101716705222793)) (lf 6241820741) (lf 141304224522429) (lf 1035935128222482476))) (node (node (node (lf 11208302727) (lf 139654084452478) (lf 11208302727) (lf 11208302727)) (node (lf 8120639541) (lf 8117414146134136815628) (lf 8120639541) (lf 8120639541)) (lf 69825364418591) (lf 3490073)) (node (node (lf 2080579607) (lf 1080969474959999016) (lf 2080579607) (lf 2080579607)) (node (lf 4362592303) (lf 9445579739234849751088) (lf 4362592303) (lf 4362592303)) (lf 1621361843262521384) (lf 3318163)) (node (node (lf 12953313437) (lf 1112497969007476748) (lf 12953313437) (lf 12953313437)) (node (lf 44535120453701) (lf 9445732873716808532038) (lf 44535120453701) (lf 44535120453701)) (lf 1040503) (lf 1035935126880305176)) (node (node (lf 59927477755949) (lf 9445363544462503018504) (lf 59927477755949) (lf 59927477755949)) (lf 9076798001593970114710) (lf 17249067259) (lf 954870335466537012))) (node (node (node (lf 110512261243017) (lf 1135001673762045996) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622809) (lf 999876089399083020) (lf 16711622809) (lf 16711622809)) (lf 1585337444088905808) (lf 3359031)) (node (node (lf 1253513) (lf 9298167911833444024360) (lf 1253513) (lf 1253513)) (node (lf 1581121) (lf 8191345257408394657840) (lf 1581121) (lf 1581121)) (lf 1135039063399170220) (lf 3482023)) (node (node (lf 1008893188419813520) (lf 999897535378866224) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 745551) (lf 8389615675) (lf 1116999920441557020)) (node (node (lf 1062952877965025420) (lf 8707655911099364409352) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16711950489) (lf 70926620958785) (lf 900827140743299136))) (node (node (node (lf 112711552966797) (lf 8264898035527627112476) (lf 112711552966797) (lf 112711552966797)) (node (lf 68723570860085) (lf 7231970438291049119770) (lf 68723570860085) (lf 68723570860085)) (lf 7315693667) (lf 3440961)) (node (node (lf 1286173) (lf 9371846808334429126708) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 990895278289190972) (lf 17248559289) (lf 17248559289)) (lf 2023669) (lf 3539325)) (node (node (lf 1315106070263595048) (lf 1112497972765573188) (lf 1315106070263595048) (lf 1315106070263595048)) (lf 5436465223) (lf 114852675792889672658419804) (lf 878307491728326696)) (node (node (lf 864788446778294416) (lf 8117459179931387346952) (lf 864788446778294416) (lf 864788446778294416)) (lf 16846151899) (lf 9482770506747171700960) (lf 1117002671837872200)))) (node (node (node (node (lf 1597603) (lf 1144037463741677664) (lf 1597603) (lf 1597603)) (node (lf 93696104730989123072213014) (lf 8707556834106585333772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139103053717709) (lf 3178765)) (node (node (lf 11879456905) (lf 1080956280149180446) (lf 11879456905) (lf 11879456905)) (node (lf 106115557138605) (lf 1062934181703188506) (lf 106115557138605) (lf 106115557138605)) (lf 8121016421) (lf 3359063)) (node (node (lf 990895282651873420) (lf 1117024664419237990) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670172895966150788) (lf 8707854102468317904964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16980582645) (lf 136352529252472)) (node (node (lf 101166882300040) (lf 999920075568562268) (lf 101166882300040) (lf 101166882300040)) (lf 14295916741) (lf 139104127525053) (lf 107214463729710))) (node (node (node (lf 1630343) (lf 900803498022076440) (lf 1630343) (lf 1630343)) (node (lf 3825541145) (lf 7305793435686459179020) (lf 3825541145) (lf 3825541145)) (lf 140202699612319) (lf 3277083)) (node (node (lf 5838725143) (lf 8265042157312772997160) (lf 5838725143) (lf 5838725143)) (node (lf 4228341791) (lf 8191237171017337569328) (lf 4228341791) (lf 4228341791)) (lf 1639378441399517284) (lf 3490145)) (node (node (lf 12953313425) (lf 1153019920293822476) (lf 12953313425) (lf 12953313425)) (node (lf 44535120453641) (lf 1153042459476590672) (lf 44535120453641) (lf 44535120453641)) (lf 2089207) (lf 1144021517937393688)) (node (node (lf 7315234829) (lf 7305604282303086018568) (lf 7315234829) (lf 7315234829)) (lf 14430150809) (lf 17114587327) (lf 131954483036212))) (node (node (node (lf 7379454317793297612932) (lf 131956428898400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 94905178124558541550665754) (lf 8707854071681992327180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17248821471) (lf 3359035)) (node (node (lf 85232590957989897477251082) (lf 9150611973642008690728) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96718788228421268288241712) (lf 9445732861622180626480) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1966310) (lf 3375481)) (node (node (lf 1008911880117485712) (lf 1153057306105086000) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 12175328519692063621130) (lf 16980599003) (lf 878300893987373086)) (node (node (lf 35737416605737) (lf 846751502105542664) (lf 35737416605737) (lf 35737416605737)) (lf 1117010369560772760) (lf 141304358969585) (lf 1026927930309902400))) (node (node (node (lf 918828892453732493) (lf 9150341751067296202780) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 68723839311925) (lf 8191201130125690634266) (lf 68723839311925) (lf 68723839311925)) (lf 827461) (lf 3195205)) (node (node (lf 33537051025421) (lf 9371846814931498893376) (lf 33537051025421) (lf 33537051025421)) (node (lf 581699) (lf 8191345264005464424508) (lf 581699) (lf 581699)) (lf 2007219) (lf 3441023)) (node (node (lf 6912598055) (lf 999906881429028932) (lf 6912598055) (lf 6912598055)) (lf 1513262256791076936) (lf 114852675792886373586534460) (lf 1008913530189774888)) (node (node (lf 434227) (lf 990866690986868744) (lf 434227) (lf 434227)) (lf 9224371956933029675162) (lf 9482770504547611443392) (lf 1008922877850550356))))) (node (node (node (node (node (lf 286739) (lf 1135023667417153620) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 8707854069482969071624) (lf 1466531) (lf 1466531)) (lf 68725718556701) (lf 3318163)) (node (node (lf 1179782) (lf 8412616103305648078876) (lf 1179782) (lf 1179782)) (node (lf 68723570745373) (lf 8117450182627737239578) (lf 68723570745373) (lf 68723570745373)) (lf 1099008066820260036) (lf 3162439)) (node (node (lf 6241624093) (lf 8486529204579442917448) (lf 6241624093) (lf 6241624093)) (node (lf 1613893) (lf 9445795918614033694780) (lf 1613893) (lf 1613893)) (lf 2056371) (lf 107212988088350)) (node (node (lf 1384489) (lf 108863664291910) (lf 1384489) (lf 1384489)) (lf 5839167571) (lf 139105067180221) (lf 1135014319756378152))) (node (node (node (lf 107761535877253) (lf 1144039662764933220) (lf 107761535877253) (lf 107761535877253)) (node (lf 1564839) (lf 8117360102938608271372) (lf 1564839) (lf 1564839)) (lf 9298167940976811278492) (lf 3326221)) (node (node (lf 5704491033) (lf 6641602578033813061672) (lf 5704491033) (lf 5704491033)) (node (lf 139100905971869) (lf 9445732849527552720922) (lf 139100905971869) (lf 139100905971869)) (lf 6912811049) (lf 3195229)) (node (node (lf 14966579355) (lf 1112497968739041288) (lf 14966579355) (lf 14966579355)) (node (lf 127008023060679) (lf 999907975236288582) (lf 127008023060679) (lf 127008023060679)) (lf 16980549845) (lf 878300893584719896)) (node (node (lf 12483657890) (lf 6936606350433440595976) (lf 12483657890) (lf 12483657890)) (lf 1098999269653364932) (lf 9335178535360133824700) (lf 123158389325870))) (node (node (node (lf 1188989885655097350) (lf 900812294115098664) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12416622745) (lf 9445615748240659480588) (lf 12416622745) (lf 12416622745)) (lf 1144037465621446814) (lf 3195173)) (node (node (lf 14429708439) (lf 8265096200508301541416) (lf 14429708439) (lf 14429708439)) (node (lf 12953575611) (lf 8191246178216592326704) (lf 12953575611) (lf 12953575611)) (lf 132507057823917) (lf 3457387)) (node (node (lf 12953297041) (lf 98416626106394) (lf 12953297041) (lf 12953297041)) (lf 5436416009) (lf 17249018101) (lf 878307490923020316)) (node (node (lf 12684992653) (lf 9445426594857286320136) (lf 12684992653) (lf 12684992653)) (lf 15101239497) (lf 70927023841345) (lf 900827140340645946))) (node (node (node (lf 1155085) (lf 8264852999531353325596) (lf 1155085) (lf 1155085)) (node (lf 16845889723) (lf 7231916395095520575514) (lf 16845889723) (lf 16845889723)) (lf 7181475939) (lf 3195197)) (node (node (lf 120409073885339) (lf 1144046258022760488) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575613) (lf 8707746011679214305340) (lf 12953575613) (lf 12953575613)) (lf 16175177905) (lf 3539321)) (node (node (lf 3557138467) (lf 999902483382517820) (lf 3557138467) (lf 3557138467)) (lf 14832738501) (lf 1144052860663316666) (lf 1008913529518686238)) (node (node (lf 106114751766673) (lf 7305793433487435923464) (lf 106114751766673) (lf 106114751766673)) (lf 6241869851) (lf 141304224751857) (lf 1144021520621748288)))) (node (node (node (node (lf 1335429) (lf 1117010368419266646) (lf 1335429) (lf 1335429)) (node (lf 103366442524850) (lf 9445795890026731372552) (lf 103366442524850) (lf 103366442524850)) (lf 12839492372788973043740) (lf 3547567)) (node (node (lf 1187981) (lf 8265105201110486532124) (lf 1187981) (lf 1187981)) (node (lf 106115557187757) (lf 891797393983979546) (lf 106115557187757) (lf 106115557187757)) (lf 1099008066820260036) (lf 3178833)) (node (node (lf 12684861595) (lf 9150620998433449492552) (lf 12684861595) (lf 12684861595)) (node (lf 1459221260487139394) (lf 8707755023276515573828) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8389599349) (lf 107215269789760)) (node (node (lf 335881) (lf 1153030368271532102) (lf 335881) (lf 335881)) (lf 14698602707) (lf 141304224719037) (lf 900827139401121836))) (node (node (node (lf 4764803079) (lf 1144040762276560998) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361316282518) (lf 7231970430594467725324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825498701911) (lf 3375385)) (node (node (lf 1243039678521868306) (lf 900812289283047464) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 9298010295745849426076) (lf 8117414165925346115632) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120770601) (lf 3162463)) (node (node (lf 14966579355) (lf 1112510063367127048) (lf 14966579355) (lf 14966579355)) (node (lf 8486466154191170060422) (lf 8707854103567829532742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443416757) (lf 963877532842246168)) (node (node (lf 3288702989) (lf 8117197971152999383048) (lf 3288702989) (lf 3288702989)) (lf 14967038151) (lf 14093889002893577470014) (lf 878304193998700596))) (node (node (node (lf 92919001391241) (lf 810742500590780460) (lf 92919001391241) (lf 92919001391241)) (node (lf 16711688377) (lf 8707754992490189996044) (lf 16711688377) (lf 16711688377)) (lf 70925010329681) (lf 3211569)) (node (node (lf 1261038683667218440) (lf 8412724196293774934056) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114325179) (lf 999895880608383024) (lf 17114325179) (lf 17114325179)) (lf 139104127590573) (lf 3260781)) (node (node (lf 15101075609) (lf 1112496871911751728) (lf 15101075609) (lf 15101075609)) (lf 13490495625) (lf 2056315) (lf 1008913529384468508)) (node (node (lf 130304812916909) (lf 792708306576998408) (lf 130304812916909) (lf 130304812916909)) (lf 16711852185) (lf 70926889590881) (lf 1026927929907249210))) (node (node (node (lf 1206988891270258698) (lf 7084306414808068325404) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35738222026797) (lf 8191147086930162090010) (lf 35738222026797) (lf 35738222026797)) (lf 1035953273856082082) (lf 3350935)) (node (node (lf 981886983952629915) (lf 9371909854331165917228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953559217) (lf 8191246184813662093372) (lf 12953559217) (lf 12953559217)) (lf 1007733) (lf 3391869)) (node (node (lf 6778429485) (lf 1153024870713393212) (lf 6778429485) (lf 6778429485)) (lf 14832738445) (lf 70926889492541) (lf 1135014319085289502)) (node (node (lf 132504104607913) (lf 8707745983091911983112) (lf 132504104607913) (lf 132504104607913)) (lf 16846135515) (lf 141303956250849) (lf 1026930679290298440)))) (node (node (node (node (lf 1597575) (lf 131956429316192) (lf 1597575) (lf 1597575)) (node (lf 134153036538034) (lf 7305604284502109274124) (lf 134153036538034) (lf 134153036538034)) (lf 139103322218709) (lf 3227913)) (node (node (lf 1450129) (lf 8486529180390187106332) (lf 1450129) (lf 1450129)) (node (lf 103916399599773) (lf 9445624763136495632410) (lf 103916399599773) (lf 103916399599773)) (lf 15504007367) (lf 3293521)) (node (node (lf 14832345229) (lf 9150621013826612281444) (lf 14832345229) (lf 14832345229)) (node (lf 7822338331541218279556) (lf 1062957271447371844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389566565) (lf 125357412974692)) (node (node (lf 101166882300070) (lf 140746078945331) (lf 101166882300070) (lf 101166882300070)) (lf 7852433477) (lf 139104664527069) (lf 131954482970668))) (node (node (node (lf 13355786375) (lf 1135043458626453624) (lf 13355786375) (lf 13355786375)) (node (lf 4362543145) (lf 8191201122429109239820) (lf 4362543145) (lf 4362543145)) (lf 105784551419033653416149022) (lf 3162395)) (node (node (lf 1677910023) (lf 9150449844055423057960) (lf 1677910023) (lf 1677910023)) (node (lf 4362592287) (lf 7305793455477668479024) (lf 4362592287) (lf 4362592287)) (lf 1630370142566047842) (lf 3342687)) (node (node (lf 15100797085) (lf 98415686582284) (lf 15100797085) (lf 15100797085)) (node (lf 4899528773) (lf 9445795924111591833670) (lf 4899528773) (lf 4899528773)) (lf 974951) (lf 131954482806808)) (node (node (lf 59926672416781) (lf 6493947543058389352456) (lf 59926672416781) (lf 59926672416781)) (lf 15101255893) (lf 141304358985951) (lf 1008913530995081268))) (node (node (node (lf 6198790635083801870468) (lf 900818891184865332) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 9150449853405299277976) (lf 1062926485121794060) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345490653) (lf 3408183)) (node (node (lf 1515673) (lf 9371954888128416448552) (lf 1515673) (lf 1515673)) (node (lf 35738356260913) (lf 8707854091473201627184) (lf 35738356260913) (lf 35738356260913)) (lf 1135037413527748780) (lf 3359091)) (node (node (lf 1008911880251736216) (lf 1153018270220443696) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 876623) (lf 8523833403) (lf 1135014318951071772)) (node (node (lf 1450033) (lf 9445525674049088651272) (lf 1450033) (lf 1450033)) (lf 16711753881) (lf 141304359002361) (lf 954870336271843392))) (node (node (node (lf 774704907479523460) (lf 8412471988117571960860) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 68723570860061) (lf 7305757414586021543962) (lf 68723570860061) (lf 68723570860061)) (lf 7852630117) (lf 3522881)) (node (node (lf 1946378253) (lf 1080989266974900276) (lf 1946378253) (lf 1946378253)) (node (lf 17248559281) (lf 999902477678149692) (lf 17248559281) (lf 17248559281)) (lf 2056437) (lf 3359103)) (node (node (lf 1368103) (lf 107764152664132) (lf 1368103) (lf 1368103)) (lf 6376005711) (lf 114852675792889672658419772) (lf 900827139132686376)) (node (node (lf 1080961228892078224) (lf 8191246156226359771144) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14967070875) (lf 9482770506747171700928) (lf 1135017070347386952)))) (node (node (node (node (lf 873787397950718084) (lf 1035953271707844708) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1515699) (lf 6936768482219049484300) (lf 1515699) (lf 1515699)) (lf 139103053717661) (lf 3195149)) (node (node (lf 1204243) (lf 7895981169550786134046) (lf 1204243) (lf 1204243)) (node (lf 106115557073053) (lf 1153006175592775706) (lf 106115557073053) (lf 106115557073053)) (lf 6913040457) (lf 3424599)) (node (node (lf 1302559) (lf 1112466082901360648) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8707863109667572662340) (lf 1630279) (lf 1630279)) (lf 16712114405) (lf 138551552508028)) (node (node (lf 12550774947) (lf 999920071542030428) (lf 12550774947) (lf 12550774947)) (lf 14832804037) (lf 9445872513900345131228) (lf 107214866432046))) (node (node (node (lf 13355901063) (lf 756690508969213980) (lf 13355901063) (lf 13355901063)) (node (lf 8120639529) (lf 882782498147827724) (lf 8120639529) (lf 8120639529)) (lf 140202699579551) (lf 3293467)) (node (node (lf 14429659287) (lf 8412616109902717845544) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 8707746005082144538672) (lf 8523341883) (lf 8523341883)) (lf 1639370194860933164) (lf 3514795)) (node (node (lf 15100797073) (lf 1153057303689166860) (lf 15100797073) (lf 15100797073)) (node (lf 4899528713) (lf 1062971565098647632) (lf 4899528713) (lf 4899528713)) (lf 2023655) (lf 878288799225069596)) (node (node (lf 59927477723149) (lf 693629114774667272) (lf 59927477723149) (lf 59927477723149)) (lf 16711950551) (lf 9445881521099733975230) (lf 1116999922052169780))) (node (node (node (lf 7379454317793767399558) (lf 131956697333860) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819341499) (lf 9445723834631716569100) (lf 12819341499) (lf 12819341499)) (lf 17248821469) (lf 3391803)) (node (node (lf 85232590957988797898440714) (lf 1080990365681238056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705601592) (lf 7305793462074738245692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 2081008) (lf 3408249)) (node (node (lf 1335331) (lf 891816092325429308) (lf 1335331) (lf 1335331)) (lf 1679555) (lf 16980598971) (lf 878307491057238046)) (node (node (lf 1369121227842879528) (lf 8117414143935113560072) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1117015867253129368) (lf 141304358969537) (lf 1035935129564659776))) (node (node (node (lf 918828892453707908) (lf 9297915703657241051164) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35738221912093) (lf 8707709964190497603610) (lf 35738221912093) (lf 35738221912093)) (lf 7315693637) (lf 3227973)) (node (node (lf 51129237069837) (lf 9371900862525073948744) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 8707854098070271393852) (lf 1614019) (lf 1614019)) (lf 2056439) (lf 3506559)) (node (node (lf 11342766243) (lf 999906877402497092) (lf 11342766243) (lf 11342766243)) (lf 1513262256791076936) (lf 141304224768237) (lf 1026927928699289640)) (node (node (lf 483379) (lf 999873890375827464) (lf 483379) (lf 483379)) (lf 1810525) (lf 9482761497348356702400) (lf 1026937276360065108))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1144030866671910996) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1466515) (lf 9445723832432693313544) (lf 1466515) (lf 1466515)) (lf 12839492374438441861204) (lf 3326211)) (node (node (lf 1294480) (lf 1080973872201269276) (lf 1294480) (lf 1294480)) (node (lf 95509714830349899919622172) (lf 8191237158922709663770) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 134156258156770) (lf 3211591)) (node (node (lf 51131384569869) (lf 1080989268317077576) (lf 51131384569869) (lf 51131384569869)) (node (lf 55531042054213) (lf 891820483728162884) (lf 55531042054213) (lf 55531042054213)) (lf 1859795) (lf 13087408174)) (node (node (lf 26940786663433) (lf 135802974240838) (lf 26940786663433) (lf 26940786663433)) (lf 14430150867) (lf 139105067049149) (lf 1144021519011135528))) (node (node (node (lf 1105927) (lf 131956831969382) (lf 1105927) (lf 1105927)) (node (lf 1564823) (lf 8191147079233580695564) (lf 1564823) (lf 1564823)) (lf 9298154428528259072156) (lf 3195157)) (node (node (lf 5704687641) (lf 7379472340983537303592) (lf 5704687641) (lf 5704687641)) (node (lf 139100905906333) (lf 7231970450385677025328) (lf 139100905906333) (lf 139100905906333)) (lf 8121000009) (lf 3244381)) (node (node (lf 1302679) (lf 98415418146824) (lf 1302679) (lf 1302679)) (node (lf 1035945575462789314) (lf 1062958370958999622) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16980549813) (lf 878307490654584856)) (node (node (lf 1523874) (lf 7231754255613330292744) (lf 1523874) (lf 1523874)) (lf 1761367) (lf 9445872510601273245884) (lf 136352529055790))) (node (node (node (lf 1188989886728839174) (lf 1008898685172187176) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 16711622837) (lf 891789697402585100) (lf 16711622837) (lf 16711622837)) (lf 1843297) (lf 3227941)) (node (node (lf 14429642887) (lf 1080980470076440616) (lf 14429642887) (lf 14429642887)) (node (lf 12953575583) (lf 8707755012281399296048) (lf 12953575583) (lf 12953575583)) (lf 139104396091597) (lf 3178861)) (node (node (lf 15100780689) (lf 135800021450778) (lf 15100780689) (lf 15100780689)) (lf 13490512069) (lf 16712114361) (lf 900827138327379996)) (node (node (lf 15906349229) (lf 6936768480020026228744) (lf 15906349229) (lf 15906349229)) (lf 16711950549) (lf 70927023808609) (lf 954870335869190202))) (node (node (node (lf 147336437276682) (lf 9371657643955939688476) (lf 147336437276682) (lf 147336437276682)) (node (lf 9224227824150620029082) (lf 7305703371390492999706) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15504023779) (lf 3277117)) (node (node (lf 120409073901723) (lf 9298275998224501112872) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575601) (lf 9445615774628938547260) (lf 12953575601) (lf 12953575601)) (lf 17248952497) (lf 3187075)) (node (node (lf 3557138473) (lf 1112511166368432188) (lf 3557138473) (lf 3557138473)) (lf 15906480325) (lf 2072701) (lf 1026927928028200990)) (node (node (lf 132504104607917) (lf 882780299124572168) (lf 132504104607917) (lf 132504104607917)) (lf 6376087579) (lf 141304224751809) (lf 954873085252239432)))) (node (node (node (node (lf 1597573) (lf 1144031966183538774) (lf 1597573) (lf 1597573)) (node (lf 1098981675520925874) (lf 6493947545257412608012) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 139103053766869) (lf 3383707)) (node (node (lf 11879456909) (lf 9371909845535072895004) (lf 11879456909) (lf 11879456909)) (node (lf 106115557187741) (lf 8117459189826991996954) (lf 106115557187741) (lf 106115557187741)) (lf 134156258156740) (lf 3211601)) (node (node (lf 14832345243) (lf 1117024662405972040) (lf 14832345243) (lf 14832345243)) (node (lf 125908377215173) (lf 9445624786226239815748) (lf 125908377215173) (lf 125908377215173)) (lf 8121131109) (lf 109964250185800)) (node (node (lf 3288670217) (lf 1153057307581481030) (lf 3288670217) (lf 3288670217)) (lf 1744981) (lf 141304224653533) (lf 1008913530458210348))) (node (node (node (lf 1122439) (lf 136355549569144) (lf 1122439) (lf 1122439)) (node (lf 4362543157) (lf 7305757406889440149516) (lf 4362543157) (lf 4362543157)) (lf 53332690001951) (lf 3408153)) (node (node (lf 1243039680132513810) (lf 7379562412976084877352) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 9298023808193998979228) (lf 8191201142220318539824) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1621351947657871400) (lf 3211615)) (node (node (lf 10671595673) (lf 999897532694511624) (lf 10671595673) (lf 10671595673)) (node (lf 1035945575395639430) (lf 9445723866517553774662) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298276040562678857908) (lf 1008913529116033048)) (node (node (lf 7315267629) (lf 8190984947447971807240) (lf 7315267629) (lf 7315267629)) (lf 14967038103) (lf 115457138711704186634616894) (lf 878307492533633076))) (node (node (node (lf 110511187435657) (lf 864785696119324716) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524441) (lf 9445624755439914237964) (lf 12416524441) (lf 12416524441)) (lf 70925010313297) (lf 3244337)) (node (node (lf 1253527) (lf 1080987067146305576) (lf 1253527) (lf 1253527)) (node (lf 17114325151) (lf 1062946276331094064) (lf 17114325151) (lf 17114325151)) (lf 1135039063399366860) (lf 3309933)) (node (node (lf 15101075601) (lf 1112497971423395888) (lf 15101075601) (lf 15101075601)) (lf 110514207752328) (lf 8523849851) (lf 1026927927893983260)) (node (node (lf 130304007577741) (lf 8117360100739585015816) (lf 130304007577741) (lf 130304007577741)) (lf 16711950537) (lf 70926889590849) (lf 1116999922454822970))) (node (node (node (lf 95118293082253) (lf 7379454319987958022172) (lf 95118293082253) (lf 95118293082253)) (node (lf 35738222026781) (lf 8707655920994969059354) (lf 35738222026781) (lf 35738222026781)) (lf 1876069) (lf 3375425)) (node (node (lf 981886983818403986) (lf 9371954890327439704108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17248559293) (lf 8707755018878469062716) (lf 17248559293) (lf 17248559293)) (lf 958547) (lf 3416479)) (node (node (lf 1315079681447624738) (lf 1153057306910392380) (lf 1315079681447624738) (lf 1315079681447624738)) (lf 15906480269) (lf 70926889361469) (lf 1144021518340046878)) (node (node (lf 132503030800529) (lf 9445615746041636225032) (lf 132503030800529) (lf 132503030800529)) (lf 14832853147) (lf 141303956250817) (lf 1035937878545055816)))) (node (node (node (node (lf 1335443) (lf 1117015865977405536) (lf 1335443) (lf 1335443)) (node (lf 516153) (lf 693631313797922828) (lf 516153) (lf 516153)) (lf 123709890928797) (lf 3293449)) (node (node (lf 9731940489) (lf 9150611967044938924060) (lf 9731940489) (lf 9731940489)) (node (lf 139100906021037) (lf 990876586591518746) (lf 139100906021037) (lf 139100906021037)) (lf 15503777959) (lf 3342673)) (node (node (lf 14832607389) (lf 1117024664285020260) (lf 14832607389) (lf 14832607389)) (node (lf 8412634141899923931268) (lf 1153029265336959044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389566549) (lf 126456924602470)) (node (node (lf 96768366002312) (lf 140746079264848) (lf 96768366002312) (lf 96768366002312)) (lf 12544308438262509879364) (lf 139104664527037) (lf 1116999921515298860))) (node (node (node (lf 1237127) (lf 1144050657881211000) (lf 1237127) (lf 1237127)) (node (lf 4362543129) (lf 8707709956493916209164) (lf 4362543129) (lf 4362543129)) (lf 105785658228184424664121374) (lf 3195163)) (node (node (lf 5838675991) (lf 9371810772940340330536) (lf 5838675991) (lf 5838675991)) (node (lf 8523358271) (lf 882802289357127728) (lf 8523358271) (lf 8523358271)) (lf 1941613) (lf 3375457)) (node (node (lf 10671562897) (lf 135799081926668) (lf 10671562897) (lf 10671562897)) (node (lf 40136939708425) (lf 999920069864292432) (lf 40136939708425) (lf 40136939708425)) (lf 974935) (lf 1116999920173121560)) (node (node (lf 4094009357) (lf 6936669400828223897608) (lf 4094009357) (lf 4094009357)) (lf 14430150857) (lf 17249067231) (lf 1026927929504596020))) (node (node (node (lf 7379382255801213173892) (lf 1026930675867746376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1531963) (lf 1152998479011381260) (lf 1531963) (lf 1531963)) (lf 15101321437) (lf 3424567)) (node (node (lf 32437673631771) (lf 8486529186987256873000) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222010417) (lf 9445723854422925869104) (lf 35738222010417) (lf 35738222010417)) (lf 17114734823) (lf 3473779)) (node (node (lf 1008911880251736208) (lf 1153019922709741616) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 647179) (lf 8255266875) (lf 1144021518205829148)) (node (node (lf 35737416622125) (lf 7231970428395444469768) (lf 35737416622125) (lf 35737416622125)) (lf 1117015867253227720) (lf 141304359002353) (lf 963877535526600768))) (node (node (node (lf 918820095555379332) (lf 8486258964412544385052) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35738221977645) (lf 846761397710192666) (lf 35738221977645) (lf 35738221977645)) (lf 7315693637) (lf 3547567)) (node (node (lf 4093878299) (lf 1135039059573309492) (lf 4093878299) (lf 4093878299)) (node (lf 9445602264933595545776) (lf 1062952873400860732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2007267) (lf 3383707)) (node (node (lf 3154452519) (lf 135802840023108) (lf 3154452519) (lf 3154452519)) (lf 6375989319) (lf 114852675792889672658288700) (lf 954870334661230632)) (node (node (lf 1080969475564863632) (lf 8707754990291166740488) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 14698569883) (lf 9482770506747171569856) (lf 1144024269602144328)))) (node (node (node (node (lf 9463472261) (lf 131956697751652) (lf 9463472261) (lf 9463472261)) (node (lf 1515687) (lf 7231916387398939181068) (lf 1515687) (lf 1515687)) (lf 9298167940976811344076) (lf 3244301)) (node (node (lf 221203) (lf 8264916051025648255006) (lf 221203) (lf 221203)) (node (lf 139101174472877) (lf 8191345245313766752282) (lf 139101174472877) (lf 139101174472877)) (lf 6913040425) (lf 3490135)) (node (node (lf 52228882915351) (lf 1112485874110955528) (lf 52228882915351) (lf 52228882915351)) (node (lf 56630687899719) (lf 9445732872617296904260) (lf 56630687899719) (lf 56630687899719)) (lf 16712114389) (lf 139651064135806)) (node (node (lf 12483657890) (lf 1062971569863491678) (lf 12483657890) (lf 12483657890)) (lf 16443482325) (lf 9445872513900345131196) (lf 107215269134382))) (node (node (node (lf 13356032135) (lf 900805697045331996) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 8117450174931155845132) (lf 8120639513) (lf 8120639513)) (lf 1144037465621479638) (lf 3326235)) (node (node (lf 10671546515) (lf 8486403086197690269736) (lf 10671546515) (lf 10671546515)) (node (lf 4228243487) (lf 9445615768031868780592) (lf 4228243487) (lf 4228243487)) (lf 1639378441399517228) (lf 3539297)) (node (node (lf 15101075615) (lf 846775146571595802) (lf 15101075615) (lf 15101075615)) (node (lf 5436416069) (lf 1153043558988234832) (lf 5436416069) (lf 5436416069)) (lf 2023639) (lf 878294296783290396)) (node (node (lf 12685025453) (lf 8117261021547782684680) (lf 12685025453) (lf 12685025453)) (lf 16711868617) (lf 2105473) (lf 1135014320561684532))) (node (node (node (lf 7379454317793767399556) (lf 138554572406908) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12685107355) (lf 8707863078881247084556) (lf 12685107355) (lf 12685107355)) (lf 1843421) (lf 3440955)) (node (node (lf 85232590957989897410068490) (lf 9150620980841263448104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11806492703664705601584) (lf 882808886426894396) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 17047617766) (lf 3424633)) (node (node (lf 1368227) (lf 1112497972228702268) (lf 1368227) (lf 1368227)) (lf 1794253) (lf 17114816731) (lf 900827138461597726)) (node (node (lf 1369129474381414440) (lf 8191201120230085984264) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1117015867118911640) (lf 141304358904033) (lf 131954483134528))) (node (node (node (lf 10671497351) (lf 9371702679952213475356) (lf 10671497351) (lf 10671497351)) (node (lf 68723839311917) (lf 9445579727140221845530) (lf 68723839311917) (lf 68723839311917)) (lf 7852564549) (lf 3260741)) (node (node (lf 51131384569883) (lf 9371909869724328706120) (lf 51131384569883) (lf 51131384569883)) (node (lf 1630403) (lf 9445723861019995635772) (lf 1630403) (lf 1630403)) (lf 2023651) (lf 3539327)) (node (node (lf 11342766215) (lf 1112511166905303108) (lf 11342766215) (lf 11342766215)) (lf 184723389923400) (lf 141304224768221) (lf 1035935127954047016)) (node (node (lf 417827) (lf 1062924286098538504) (lf 417827) (lf 417827)) (lf 68725987057749) (lf 3162371) (lf 1035944475614822484))))))
set_option maxRecDepth 524288 in
private def p24147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae6034861d0dd2184c37b4643816a04cc1b9837506f20d5c1aa844706be0da41b28b2b165a262c524898903762cbc0958443088216ec1d7864315d61ae4035861d0dd2184c0448027005e00e44f9822d01aa0bac0ac809515861bde0c480468d730d94596836914922cbc3218aeb06be03cc07a8a8f04be03b2321c56d097e1b3c3598623020201aa05ac88b016918ee368863a8243137427381d28173036c06e80b90c8604822d8c5b708851636223832a8b0316042c6850a8837062c5c1432b86be2f92132c6cf0d66188c033419b8b6201a205ac13306e60dd41bc835706aa0d4c05a819b00760d941b48b311656292c0dd86b883370d941b4819b16622cac52581bb02060992188c5710ded09961b48a4b083601aa0cdc36506d2111c1ae834706520cac29f83ab076209941c7831107720e8424a849712a6142c2d982e90bee16cc0428091012a0224091813103350ba617482f30459254e1ae8939840e081400e419b8ace16fc2c0855d03362b4c56c8a27155e1bde08181bd0deb019c2d8cb5b097d066e49c8b43133a29642288a0315f62a7c0da86b701ee0c9437b888903361bd42d849399272297c5048103031e254a49cc939135e28d40c7810512a7065c4374939836a12fc36686d10d52040c2064265888e0d741a3832907620eac29f832b06ca0da424a849704ca24e44cd899f010a02544a981b50d7311e40818bd884cb1ae44bd85490a8a08b428584dd06be1794132856492f70f7c06a8bdb01111ae62d985b90a1608b42a280d507bd03460688056864b063c5c040b586e60dd4585803b01120dd458c836d14820ff41b98b0b007604cc58e85bf06f2021419284e7157606d405a441b8c461acc3678b56816b25e44be809108a227ac35c818f00d21b84311861d0cae1acc37486510c2607740ef8047009608dc15980b50056086a192c37506e62c2c01d80851632136c26e8495092e16cc2dc803b12f625fc2238beb064a2f6c09b813b0a920f6420d85fc97d70d7419483ab0762142c116858b0a8a0e7c2fe824b07bd2c661ba8373161600ec0998371110f0234042413386e60dd41bc836706de0dac5f5813317da2c645858a410076138c42c8089024604c454380fd110d2fb64458beb86d60d9c1b98375088e0d7c58f8be917ca2c225f4c373088e0d7c2278be5161d2c7e58f844f163104ce1b3837306ea111c099888b161625fc4bd803b09c6022404284db09ba0b3c0938137064a125c116854907b12f9e35986509117111c1af85b70256110a099cbe7071e0dac1b7836706e60dd458c8b0b148200ec1a583cb020604ca0ccc12301d504ce271835706a6111c0cc80670c4a19b4355840d0ace17f40a28133010106661b5836706e60dd41ab8353088e0d744458be713d62c64585803b09c6019c4208625012a0edc1e5866d15760cbc355818f092e103443c81990ace0bcc2fe4be7876e111c1af8be29117138c4454be5875a2f8e095844097c30df41a9840897bf0dbc03e4bdd86d60d8a5edc127025208b25ecc06d16b612f25ebc6b30d9d2f561b4807c972714ec1668b928b7b14ec2de4211840209141084bd388ae10925e8c67b0d1d2f3e0348bcd86fa2f2e312866d0d2d2f2616482f6978f187c0238bc58db218525e1c6e90d912f0628f854a84b707f406b825a977f1bdc37a454b8a7209442a54bbd813e03625ddcbb500d119ee374867a97732d7430d4bb780ce0c245dac6250cda1a0a5d9c6ad0dce1a3233ac6750cee1bca32dc6f70cb52ec60c08498975f14e42a54bad81a6015a5c8c53917212eae1d6844097530e642854ba78a46130c2ce4ba58a7209445c84b8584920b240f682f68c87086c5c286429747041450c4ba18a7a2e52304c6090cba09625cfc6730dbf1b8436f45a18a4616825cec0cd0c161b8a10ac20104292e6e2ac859e973307a4275460d8c1a19d2318c63101992e5e29c851d172a087c2a546d58a721484123854a8c1f183c36a84f0972b119c24c4b938ac216f2329c60f0ca6086a318c6310dc219ca5c8c51b0a9518ce29582128c17182c3194b5f840614ec2b0850a916f0a9c08d420f8402083a109c201042509660fe82588d371bdc34d462b8da218aa2d3c3ef01d50836100820c8b47169c27a85a289ef148c2d28503090d123e15982e104362d7c3374489891213dc24748b5916e22c42e388b4971f04545c6c02300ed178e2f182c90b791b0e1d68328895f1a0425786058c0a1b0a5c5c6cb17131b6433e4b87844a0bda5a4c02316912e16370865691f30bfc19542b980460da403c419b85660ae416088f8832f065c10f819a970706b45c0c06903ba2dfe30e86e90c992df619e8b628c0701a430f86030cfa0c2a5bdc47709792de6035840b16ef18845bac6d10d512dce17c8b7188fa0c2a5b7c18d02e12db60c6804696d71a04325c6b30c952da61f8850a96cf0fd41b14b5996b201a6030806896cb062419b8b63805a011a5b0c18b08f605c2127c24f03291a16373868496bf1bdc3294b4f859e15645a74b5d8dce18d25adc6cf0d66188a5acc1710c3e191e36c864696af11e425e4b5587fe145c2bb46bb8d7a1aea5a9c2b103fa09b412c4b51870a0ea25a7c53b087217642de4b4d8a7a06041164b4b859a15841334b4986d20c5a5a3c2b505c123c6119823911e12d161d980bd07bd) (q (ReplayFast.packedGroup 6 0x12be370869c84cb09942578bbd16f61b3a5dec4af04ca0dd45de8be517d702344c74be5965615c45984bd3805e022c0424bbd895e2dee4a9808d17e12cce1f48bd2931b00bc00f808b00b1190e0138044895f09945f584af0c861b3c1ba898d0256262c5fd8b1f80d2187437486130112009c54ac3450ded26361ab835517f925ee095845a8d9f2c9c2b88b228c8729342b88a48895f2fac13284af131a25ec5938a470ada2ca42308355152a0fbc5bd8a8d160e03ec32186230c36187435986e70dd21b3c31a8613097a11bc5f2836108c226144c3898b011227c40048027007200dc18d831705d210441988bbd02a92a562b3835706a6109420f80f3021e0e3c58f497b97d60d5c1ba8a4b166215b45998461152a0fbc5fb8a9100d6186c373863506ae0d4c04f897b01ba301e08e8c0584ae300e0d3801301112a562b3835706a6109420f80f3021e0e3c0358a95152126362b383e908ae109420f80f3021e0e3c4c64b1f963e2a324c6cbeb06ae0d4c4c6856d149a2a4c58fc06b152b027c30d861f0dce1b6431a8629163d263609583e906ae0d4c4c6806b0c36187c37386d90c6a18a422a8a95013e2c7e06e8273015d12be5f58365095e2c7c5938c03148d2c7e5f5835506ea292c5988b1f161512be1b28beb06aa12bc5938a47163e2c1a601cb0716f70d5458fcb7b00d112be257898f8256021a257cbeb095e2934095809108aa27dc0348b350c460b64328c6b30ca2263a257c2650ada0d7c0958091131a0404257498d88b6293a257c42b04ca15b40958b1f17d60d5c03586250cda1a5c22b835f0256110c132856d06ca159c044801308aa26345878341070612bc0878b4b034d300617e8021069a0c5a5bdc6230d661b3c5bd4bff87ea03b22d8c161034d116e22d85b097fb2cc41888b2a97f70d5c1aa89a913ee0c444f94bf98b6e137239ec73d02761d125fac3030a15267e085899f00ed199632686e90cc92e0e225840a965f092417b46cb85d20562132c26515d22fd413286cb165e048c07b8a8c965f03cc0468b5701062c8c008800901fe01dc546899f86be03aa365c26517ea2cbc04686cb023a048c1ab835506a62c9c54686c7897e1b1c37386351706036a365c26517ea2d5c597808d06ae0d541a98b27133e2c8c25f82d30d8e1b2c36686e70db21b4431a86290d52102c223815702b2042c0648a8d013e037413580aa97eb0994574826517d62fd25fbca4b01f62a425facb270336291a5f9c013034d2fc6004808497df002c077499f965e267a5f6c38f08192cbe0d98b26933f2cbc4cf89f0965f0d5459784bf164d2fae0d981b114992fa6336862497cb04744bd4bbd81920112321c35701f601aa1bcc39d084109961bc811d06ea0d5c095812315da190c54886c70dce18d45de826514952ef61ab8353011a2e0c07b80da9707095c5c0c1a716f3004c042497b86ae0d4c5de49718dce18d406d825710bf074c0d1426581f60992352c6e90d4919f60d3801b06c51636009898886f32c641bc8aef033625cc5174379963225ec1ba835706aa262c1bc89f7163e27cc188897313510de658c83750b1a0de4598819b12e6292a2c6c375163225ec5c081d50b462de404684eb10bd0de61ba8b1912f62e0422d89730b1a1ba42db8613088611141b0835f07ea14fc33e8a4d165a25c41bc8089004e1bda33ec35506a612fc0cd86cb0d9a292450a86d90da203fc33e86a9081a102c1c78379011213840048039172a2dcc18d8a3a97032d5c5bc84551662066c5254b79966a066c5274b57811a254c0048082965f1b24374864d131d2c7e4fa89f908ab0fa42db845508852c660d581af15dd267e017808b010525ee4b9897a93370d141c1498f831e077a4c5c02f0122020a4bdc35512f612fc36686d10cce0dd40cd8a2f14960b64044801100262624079898b149203fc4bf8a14931703cc2d380f7142925ee57782d913160234041800912a62cb4227897a93172bbc52680890022004c03486230d6619a44c480f3020e03ec59685a7152526261438257034d25fe1fa80ea92f72bbc4b88a4d12e70234043497186ae0d4c0838b788c870d54598864315d9254e1b6808d022a01da321c1b3097d163630e86c906aa12fc0348a4c83370d540cd44af86f20d5c1a88447084a108c05a838f176d0cae23d818d02c712bc185413380ce186c30e86e70dd218d430980d90002011a05ac0b50b1a058c01d835d075d02d62c683650656058c05a813306ea0de401d83470bfe13ac569885901220bc4501458d82c602d4099837506ae0d4c2c68b1f0076022458e836d148206ec321488b822e056a321c123150e04741b685bb148117fe04a80848b7701a430d86e70c6a03d45de432b82c602d4099837506f20ff4227832b17d22c7a1d7c3470d850cae01d844706560d1c042809501222b6c2758a0b05e3063c0cb88c082c702d4099837306ea0de41ab835506a2111c1af82f1089e2c3c59a898f166626341b4812b149e110c22083110b760ebc5788089004e00bc01c89f9045a0354175815502b203cc086809500ce2a54564861b0c3a027c0da86e70dd22f642ff8613000e058c02342f182660dcc1ba8379088e0d7c3218b0d16162c241b68a3b0256110c22085bb075e02244b88973004e00bc01c89e5045a03544458ab5012a0bc40ac488b836a) (ReplayFast.packedGroup 6 0x16be29985ae8b5714cc2d545ad8a6616b206fc06301bd037603180dc81b7018c06d432385f60c8a06cc06301b10c8617d832080cf0184033406d80c201b2331c6770cc5086e370821a800f19b4003466b8cda19aa31fc66d0c7d191637486448d171af434f46418d7a190225ac6d309691a2637786ec8cbb1bbc32e46698d6619a2300c6d90c01195e36c868886b71b9c1ad46558dce1ab2278c6d709e112d636284b486b71a2c1ad421b8cae086a303c6550435001e30380068c0318040034c2580420c5a5d8c53d17612e162f08b848bc714ec2f14c1986862dca197c2ff065d0c9e17f8326862b0bf418a40a1840e028224cc53d09310cb617f832c86530bfc194446d860611b2189c2fd06250c6e17e831a86330bf418c431785fa0c5a1d9c53f0765305e2f28ba496930bf45a44c0b871e10822d3c5a715d22aac5ecc0950da300ec04246b18da21ac22ddc0610b752e5633d861291d30fbc1bcc45f06f118961f688e886f30d941bc45a79556302c51880950c4a00bc2d380f514ee18d609180808b4f2e542d3863485cf064c0c88bdb05ce054231ac09515ee302c31a8a30972b025457b8c0b1462043c31aca77005e06ec23c806100da186c3738635013e2f641ac80d913230474040462595ee302c51889910c4a03cc07a85a714ed18964ed8adf066e302c3128a308b4f025409184bf0b4d26465ca899097c7048c60b4b95863a02545f88b95177b0d9417e839d06352e564b184e712f62e5426d4991981628c460c899088af0fa422b8be2932302545de8bf106ca0bf422f839d084210a418d83ed13212ef66058a31012a2fc40878a7706ca0e7404f82fd012a2bdc030831b08de06ec0368bd90c360d643738635177a0362173cbdb012a0b9c611c22d006e0202610c4790981307e010836505fa0e741a68314983b06ec3014c1b837601a260cc36501e6117c1ce842107de305e07a8a76981702641b68115038201ea312c0610c492e3e0308b8e96e3025c605462585f6019c312866d0d062dc260ac56708de1302609c33116d9303e5c584bc98170db408a8c09803e01da4cbc333132e0dfa30cc66d0c312e3e4cb899296970d945c74ae1821e169a4cbc68f0c3a019a4cac33906fd264e19d837e80bf06345be405d80ba002402f49918a46167a4c4c571081525ee01c808492e30e241fd48e987d6142a473cb4b09b9196610d86770cb118de37486368deb08b401c80888b1b0fd4096858c8d9b063c02546c98c261876374861c8d8f0c041b146a995c215ac573466784062d2a328c7d90fca171c3f046298d521b4433f458d81d612fe008808288ab157c2de43578ae212fa1a8c18f00d22dfc0ef42d791ce234c2e388e884cf080c165826684cb140c24c84e0813b080c133406b84ca0ddc1b9809d15ea2bdc095806b05aa03cc1b981b5033601a42b386250cda1a0c16b810315e50b5e1b9837715ea04ac4c589db06a2115c1f48bf708462b7c1c78c0880d709941b9809d06ee2bd40958af700d60b564b98a3080d70dcc1bb8af50256262c4ed802d06ae06d4035861d0dd2184c19e86f681730b64143409d84ca0ddc1b9809d05aa02e4095812315322dec07f8b3685ab0274046826506ee0dcc1ab835506a602e408e812b02462cf454c8b7b03562cdc2b886c6817325cc04ec26506ee0dcc04e811d0256048c54c81ab14a603ec0ea835706a601ac4b8861a813b09941bb8373013a02e40c3c101020a294205cc0b90202294a05cc2d507d211540c380b885ab040452a4187835615b40cd80f30112004407580f7142d02e60808a56813b262c132837303560ddc1ab8355013a26ac4fe89ff01720c444fd40b993160d5c1aa8455140215b437a409d84ca027405c837303560d5c0c38a5500d6188c35986690112004c4ca8988830f099404e80b903560d540c381ab132902e61b981ab06ee0d5c05c82d514a502e61b981ab06ae0fa422a80b914aa0b5603586510c4502e60d583550172061e25f86cd0da2199c2c6808881730dcc0d583570ada295c0358bf70c3a2c5c374861316c902764c5826506e606ac1ab8355013a02e44d589fb062227fa05cc26506e606ac4c5809d06ee0d5c1aa8c0b04ca0dcc0d5898b013a0b5416b82d906ee0d5c1a989950c5226444c98a55168225ec03583f50c36187454d86e70dd2301431a86130172061c5be462984ca0d5425f86290d9126561b98357132e15c44ca8a54932f0dcc1ab8a51132b01ac30e86298dd2184c606409d85b20ddc1b9809d13fa1154500409d85b20b4c1bb837306ae26545298b3d167e066c230806b0ace09c430d861f0dce1b6431a8629132e2a6408783ef0846169c0aa838f013a0324056499786ae0d4c6074995805a0b5416b82d906ee0dcc1ab835306a2115c1f484551682295c4cb8995033601ac2b382710c4a186c30e8bf70cda1b9c3748b170d0618d430983370612011c1c78187084602e40878a9c98230e1c2854c0f813e0372606c18f16f9185636c861516f9302e59b8a5306222cf2604c3370611180e23b860297fb00541b14b198d4a1a3a132cb1904ca2ba41ba8beb15d92c7e36486e90d1d2c661328ae9145e0dd45768b190256262c58f89d897f7009c0444bf786ca2fda313c6e90c4d2fde17e836297cb0b3c2de4bbd823a021a367c6d90c511a7631a86e70cf1))) (q (ReplayFast.packedGroup 6 0xb9c1b78963811a072403d496186de02640e7807a910b2ed461546e187ca03f406e458d82c211b2173c88501a62214048802f0b1a28c4003896112c601741738aab035a1b8404042e781220b9a56fc10300ce187c5c48c7a94ef1574133458d910a034c5188ae915be2f8c579888501220cc4003858d02060e4c18486790cfe2d745ba8409088e054c08e8123188e29da658c12b131532be048897b17b6262a27ec09109f92f8e44280d317c532ae1f38c3097c728c45748adf19562aac44280910662001c0d6847b06161a0c5f4806d17c632b622f815299572214654c02f0bfd329e0d6847b192f01a4645cbb5061532060d68c4d977631e2625c0f500cd2dbe0b0848a95eb124426d4ae9869a22124edc52709a9221664589db14622bd4579888515d22b7c17c834319052ba606d8c4b15d200ec19488f913b62aac0c7800706ce065c0d680690c46192c62683ab092a2ef45b783130772040c43a84a710f52dbe4b0896309062dbc285815d0ac6069a626c007020621ba625c9db15563204606488597b20254579800701b62ba419e86d709ca25ec6258bbd0246136c56f8a77174203f423d8884977b0bf41b3836295eb325c57482ff13b628c46458af51556063c6268007177a036a64bc9db191631340168ca7192e2b7a653c9db1462322c57a8aab031e313400380db05fa2ef60cb886f01ea2f741f78a7695eb2f644ed8c4d01b62ba40168bbd15be314433c86850dae139409584db15ea12441bb8322994b2e8426d4bbd93b631345de4ca38686325a650c1c309a1327e0cb8844989b036c1b5800712c2258c1a18adf08be0de41ce842907da0fac1898595189932761d383208d7306b435c4c9b978e01a264ac1c30341322e64583311462325456f89db17b22aac0c781ad08f6325c64cc00316b1325e0c68c51172b2e540234c95868e322a649c123011132461b38c638902120c6314c8f835a01a2645ca3119160d3a646c36b099e1b1e2ca85830c4a1b1c2854c8b81b60d9c17e8ae90662276c1b18bbd18962aac0d68c85990a3032625c0950dae13944bd812b0246136c26e84990abe141c1fd4bbd81b60bf41b3836313b62ba4016800712c2258c1ce845f07d210a457a859506ee18942408bbd001200342ff846d155612446258c0c99130474618c0f51861321e0d68b65190b1b240344c8382060e4c3624c818c26191e30e8b50800f036c323800718ff0dbc00f809718fb072403c4c5385fa0c5c18a8c5306c531de1288194800f28c40038c770c8e024437086e698f711ec6154c7795d231dc56f8a31000e03cc036861f171231e619a8c7098ef191c63b8091005e008402b812f010131de1a6864685ab008416a4c758b12142a639c58f099d31c623d830a98df0e4c184464781b6191c636c36f011a0724616807898a70fcc2408c588c8f276c06d8a310c8e070c5558c5315d200ec6344c6b80120c5a629c00701e61852323ca310c8e314c56f4c69810a04c40444c53800e03cc4ed8c5300d9191e06d82fd06ce191c01d8363034602240728c448c8f276c518800701e62ba43238aab0c2b062430a806c8c8f191c633c15d0341191e06d83670c8e276a631c62506c52dbe2378b6e8c8f063400380db0c8e05c42378c5c8c8f001c07986470c3e01b262ec4e509a1001e06d81a918ba0dbc0038165803e025c03c400798ba042c53b809f00c6045457980db06de06a407989db18c62b7c1c9800715d20bfc04686e700f20d8c0068c450349001e19b80070612059433f8c658c5602ba631cc5d0352023415c400785f200b419b80070d060c22630c18f0686011c5ca830898bf034c02a4c5d946206a40d68aab18b702545bccb79034131661cd83a10a15315e5f4806698ab0cc45d64c538c3e2e24628c47b06860c2a30ac6150c3d313e1b3848309aa149418d4c4d8902142a625c3230d0a184261fcc3f188d0e2e1c580a085ab0d2401a805681b7036c51882d5024602344bd8085002600ec0d382671893199c1324c47813e03e406c4c458ac6099a621c529074931062b584c0987f1a746154c3d8022015a16ac0db05a930ee294848698730d3418a4c3782e602bc237838f063530d618a805707760ca2619c3ad064d30c604f80d8985f1a141904b8d81a601722c6c3e507c629dc2c68af495ef02642d3499386d22e322d3c1c10571036e57b81bb0b4e2bcc4c9811d0256048c57a8a7707c603f406d861b00d9036e2d38af301fa01945ae80db04ae069c42f80130bfd264e57b86d7155606d403486d713262aaa0fcc2f509ce07e2331c6630dfd30b600681a088b70fd422d4c2b87260c32614c51d08ce121a613c61f178a017a02cc021006a0d2402c4c1d820601b25dbc3e5171f027c06e4b518206019a5a2c1bb00d926561f385ba8da706d403445a78da6169c370c1230dc229da2d3c6d300d2169c4c9c61f178a262c4ed80890076303457446ef8cea15da376c61d00d11ba60c8819304591b9e01d80828dc3047409585bb07ce2bd236cc03b01111b5e04a80868da706ec57b416385f2058a27ec02f0109099627e82648d8b01845db432b86860caa35ec53f16891ace1b98b8e8d5b0dcc4ca469f86e6264a301c2f90c0519de17c8c1c892714d4249430985f20c22186c2f906190c2e17c830a875314dc1d4466d8a6e2d422a1c5310a85) (q (ReplayFast.packedGroup 6 0x194a6b9c1a919bd35c6349837c979b2f340334d6f8c3a1a3c1c14d6d80760ca26afcbc50d220e0a6acc347062535561a0837c9a730d9418d4d37823a0222685c1b700d916c61b283128b170db408a807a8a63166c2cc8484882714442a14411882a14942ce411986da046403e421b8a6208fc059821a833b1acc4f04121813e357406e40a19aaa28a2012c0250b26162c09080a10826163c0e98d5882430fbc273819d0cce1372050cb71004a162c2c9840f0242357c2d883eb07da0fbc1f480a1013a199c113822909c2189424a83b3069e0f5a050c0250b160672012c5b10142104401283ef07da35bc6ab8d371a160e7c0ce4d3785de34e2012c0a10242357c2d8802505de17f42fb84e30a76135c1cf862509121632012c5b107de0fb46858d37004a35b409c8c029adf03540124d39838a0aba090c39d014235941af858f0b160484011831b090e13fc23383ef1a72199c27041218b16163c6b2835f024235c418d41218b16163c1f7800d1ade14f469c81a10cce04826b8c48708ce35be26d85d709c135b62fe84e310bd35ae5e8837c9ad30d040224d67838a001a6afc4fb1abd358e035837e8b6314e42a2802507de0f346b186251aca16c433384dd0bca02866b283ef06be0d8405084229acb045c2c984229ac715146af4d61831623626afc2030339354630e868f06fd342e3338d0b0bed34de17a84e70bf934d623b833f061533ee27184d2804b0d841af83ef004a045c050c1150141239e105818b02e50306060801c833b356c69c40a198d233ec00981a1034e080c47384e303a500961f683ef1ab6009469b8d350b1e350c6228d511a7100966ac83eb07de0d841778593038a056c0aa8423012201fc0938d5f0a5a0e8c15580a1004a067400e4d5f8b26108c0e28d5b1a7206741f583ef06c20e74050802500390cae17c832a9abb18ec310806c9ab714f429d84e09ab30fac1f781a10346004c1028161010a022409d8c450b260abc211852d0c4a2d7c29c85f69aaf14b41094d55835a06dc5584d538c4a162c1cf84229aa3162c29484229a9f0e7c3124d4d885a19b26a5cbbf0d6d352623c88bc9a8f1a3c3564d459a8a351c4f3833513e1351e1a1833d160d351619f8339068a279268bcbd106fd245e68b837e920f245c4834d4386be138c2674bbb97760c226a0c37306fd34fe29e853b09b134f61af807d001a069269dc0fb00d934e60d385b1040a189248bcd3911c212ac48b4d39895a129c46c49079182241c254890e9a6f0fb41f7835f06c233ec69a8c4510be069c00689529a6b05546858c029a670bfc01d86c29a6303f41f280d89a5f00d40698d2d803e025c02b4d2b82062d44694cb770811349e09586d89a4b1a3c33d8c6e88530ee4194442388460d7c21441cb8232072c03d43f980420fe2623c3e5188d19ae33586aa9a47118c177815a9a430c2431484089a3f2f2c1c04d1d86be097c0778d1b802e069268cc02d0641345e5e883089a2b03f40334d1384be03ba688c0b30199156e2ad83629a1f0b042d64d0d8252021a671c47919c517662ac85d90b39342e162809c9a0f153c2d64cf98b8a243615b82dc92130ad416e4905854a0842461c0e304cd22fe48288c3117e126c45e4905921212a425189049213243424f8908973f173c11c8543173e0b7267bc35517071a441bf4aeb87c62e0a4afc09900f525761f48362924325744e389d9069e001c490895f0352070467089a492bf27744918d031349248e32386ac92430d3c4908af7134924864ec8007124206a46704921800e0d3c49089d91246257c67b89e092bf1ab4347861d183525761a78331000e33e4554895d15d6257c57b8a2e92bf2d44311861d17ae1a3c68381a903862bbc23c895e9a0f341c57781a102be058424c8d0989ca136a683c18d037611e45e3cb5900d2000c5e346478c8e1a3a4aec34f15ee25745174d03811e0ae24aec331000e25740d481c300d22bbc311861d08f22f5c347895f86fe0d5425e495d869e25744af8331031a340c02386130c3a01a40dd8aef19ef0bf467b4d03831a25744af82fd0006340c57781a1001a05846278d058c4a2f72681c1bb1a0311e45ac4cff82062ab267ec44906f533ee2ff86d706c6004c67ac12319e933e6674800699ef324462e4cf5988a069a673c45d19cd33be0858cee99e7043c1f7842092c304544b04cf181aa033c1164cef824a054a676c0950246054a675c12b010533a602f86ad0d2f186434b4b6b96d60c8a673c58f083d339632b869099c712f45adcb5b00d133863568cdf979601a266ec37306ea2aa45768b7d82561b5a5b5c49f16f92d8623d8b6116d60c2a66dc52b041d336618586810d06192c30c8cd782e23356001804699a7157404e4c7d86de31f2668cb6b02e1333e04781c116f1333600981a0999719ec18543f387e60d8a664c3f307e2330a186c47d0619331e1d88328998b00d417f834b0d8530d6056800100890fe6017834918690fde1fc83f719871204241850a84ab150412a4cc1873a0d1c18a4cbf88de2d6265ec523090d32ee1f48bdc99731dd425487f2996f06340254cb587ce0362659c45d083d322e17c8c8298f700dc01c822c97c70bfc5ee4bb585fe0d8a579c03f04592ba630f8b8918e12aae07980669463322c03342e7803e025c03b40db811a2112003c0db000e) (ReplayFast.packedGroup 6 0x73c27e89e28b4f034c16a41cf94fe28e43218b0506de169c5738af915fe0e4c04680070682362c3418b890c321a4467e8b031b0a33ac578800916ca073c03c4af994fe28e43218b0512db02340e4858a8c8729fc51c85a715ce001c1a0864315fe064c58183751a2d190e2d38ae7072629fc51c808d15f2169c57380070682362c3418b890c321a444b68cfd160604ac675864302a525b600385a715ce362c5c4869114fe28e404680f312da11245818d850d3e2bc257cc4470b4e2b9c003834114fe28e40468c830dce2bc41b98af89907111c2d38ae7000e0d040958b0306ea2be61be868f0cf62dca53fc5a715ce0d0c53f8af88d931b240254a7f8b4e2b9c6e0868f0cf60c2c6df85a715ce3704347867b1b160e3c30e806701e60be407a8c8314fe2bfc1f7845f06d6108267ec37519f937062d38ae705f2320c57f837f06ea0dcc5818af1075a115a6dfc47716092fd61808bf4983706d43014be1893e3622559c08f010925b61a08d8b0cfe2e245ba869117c1169e2d3808d1835169e2d3800712da2acc275834510b1169e2d38c1a95670d1c60d82b9000e2bc40e08ab31b7b06246d04d71800605c260dc96d160a28e460d8007068a18743478d7115e20dfc1ba8b031b7700ec1d74d719472001c670896d03762c12660cc0d0d921b4a631c4390b7925b6631896d00be2bc2631c96d15e2001c5e286910d3d314e1f7810f06f125be1f1840c92db001c1a2896c839f073c559496d998228e40118c6315fe001c6dd836705fa25bc4b68347062a0e3c6de836318a60f84581840906ea2dd46b84dbd998228e40798d2b811a264a660c00718c62bfc6dd83471a5600245a8861d0d1e3302695c36705fa0c541c7836307c234aa6ddc36712de25b42248b03068e0ebc0048c529983001c1d78b0306ea0d141be4c63873a0d9c6ac836705fa25bc4b68c62988b0d9466040e781ce3112668ccd10615198e01a8bac8b5b008c1ce8d8284cb099404e4555857a155412c86630b5936e62458367090d36de2a985769b6b03d407c8a5a9b6710bc3364db18a5a08426d7c23f082518c605982370c62242233ac2dd0cea15d26d6c60d05b9083e293820e9b5703d454b45138ba608ce28982329b5317146d3c54f0b5d36962a185771b471a2436e4b9f8a1a2e7a6cdc5810bed35761f28d5d1b3535d62c984248c67090c3194ced848e148410744e989d216442694043978a010a5e4c59b09a51c4e389801c897f09342ee8bc883e7048c25f899e809314742a54047808e27b40f9804919d9351e30e8d4699db011c4f68cb113162c7408e8123132a2a22655c68f0c3a323a64fc11d188d012602389ed00922af40d681f397a6290a08cc1c50231011e58a8345008e07cc5214b8d865e0edc47c4b578b32142a58cc0291ae92aae01d801c8c87032432149838762125c1164981838a01f2143c34506fd024e16c8286808f02340498049157a06240238b1500820cec64f483d80761b9c194811d074e10d2023c049157a06240208331032e011c58a81f31486023441e8b1d1b0a33ac58680271b461a7a41ec049157a062404684491636254c2c58115001220f40418123151203dc0e28ae483e7012455e8b15031236846478b0d0c3a00ec347808906fe0dd40958b1c832704ac5ab40478662012455e8047162a0e0c347861d191e023452140478662012455e8189162a0e0c3488bc5008e00b4049c6d1161901260248b15032600ec0f98093010907ce597804883db026c5c6419386722c320c8cb19081501266d280950322111c58a804907061a3c30e806903521b5c09f81f283232c540c9819107061a3c348861d178a019c0f680c9008a00b458686e7024603d454441ed81e6056c67682ed151203ec5724191962a064c0c8898f163a0dd4226837f16421a3c17a861d1556056a0c9cb1513da32c458e8981089a064c5908b1b05ea034c0ad81ed111603cc31d8ae50c42342a4c0cb1513da32c458e837506f61a3c31b81ed99622c740178081023a048c6558a888323025458a80c903222c746758d85004e2c3402286971a81064604a8b1500920dd4226837f16421a3c17a861d00d206a40f94151806a23e2024cb1503de26044c18049032227b2024c1ed03de06143688b0d06e60cec0168da706fe1a3434886850caa2f146c484910092111c6d48151023a04ac0918b1d15120f9c21b85a909c136a63688b0d067603240254049830a056c06480489b4f07bc3688b0d01e61acc6d2cccf1485368e34b80469b430cec34f869716c5064e2248b14832300bc0c9819117b60202143c56f050d222e176888a9b3f090c1064d9d838a044c03a4d9b81fa03625bbcb7700d9366668f8b509b2f022409e80849b2b11241ba8380816b0dfc05a83829b2700ec24a88f896d71a3c34686910cf61a145e28b6b0615364612f81a29b1f0dac4ae8d8d88aa0d8a69ac33f1a2f345c69a407b86de074403d4c39803e0da461c4d8b86820c226c4c02d0645302e0798c0a82b3020c0ac803700720ba262bc40b18ae1aaa6c3c08d1b0b04ac37343af85fe0eba694cbb900cd339e694806c95e70dac673466d817619b2119c2330a8500f601e8af29b070da418a4d8187d20de26bfc0c907b135f60338d7b86e63542597c9ed068a2c520f5c1eb165d35e6011831a9aef1af41eb4d758056)))) (q (q (ReplayFast.packedGroup 6 0x281e0808afc85eb0bd4501844d140d352e2b78aea9a7b078c0d046e982be069a280cdc1061513ce2cd8dd883db2efc2d74127860a025433b83310da234f40178dd50102049c5f780d303da1ba429f84f30a0214e41ed83dd08be0e9269ec0950da219dc675c33f1bcd2fbe19f8bee99ab0d0c19a89f899a31a1468c4203840608140d3437b889a0dea5d5c1251755325e0df81a09893004c0068056987f159c5d44bf188be034c04d888a97cb027c66a4ba988be254a203c359080d2dce080806c8bf714e429d85fa96b72d6c26049838bfa17e42a485b9007a0ca44c188f8960709ec42649738c3a19ec58146c985fe2ed426e895d07da2f92361c39f1751180e3338c02861306243648c8e815702ac4b98309159e06ec5b9897306122b3c055803b0c060cc469e86c313162b3408e8123132a29a25b9c97306122b3c05581bb015625cc1848acf16e62b02184cbf101561b4c30f8b8912e613f41848c19036a00ec61f4bf1815606b40558973061200ec36c8dff023a048c59e899515350c260558309036a13f44b98bf098832a5c4ca8b36987f37fc04489fd023a048c4ca89bc97e3379c301435b86ee0d6a5b9c477066a325a184c973164e0cd41844973867e25ca246c523091926462d78d4b08a125ce05584fd061219dc4e98ded158e29dc1ba8d2715b1254e08b8422910f2cc434ec0271bfd0eb61ba8b048613329c05541f39af601a206ec3e5187d02ae18480ab06620374703808d0da2379a06ec309015613f46f140d99c0207ca055ccd1011a021c0558cd1011a0c2409180d914d22fc40918953152e25144a38127025202344bd8cf116e611f40d7868117ae310454e80851b3a118c17486d10026056c0d38c491185036606c8009110e334206cc0ab19a20c246f2895302562cdc046808500260f9c04f8d9d034e001c12b8b7301ee1a7406e40ab99a202344b9800913220c2466889731c022a6c046800919d62cf41f38dd31672162c22f81150352359c04f80f7041603641d68639019202aa4b9ccd112e60c246688953167207cc6f28a9a99a30c2452a8a2309fa33444d54e09988e301c5db4e07803e190a184c63d061138163498cfc8c5331bc3148c0e9c070e9c08e84349c03002404686348c7b02345f888870076004c0f9808d12f6343431e4c0f87ca0e4c07c84088d97118c365463d9b3a069c132c66704c9111629f853b088918260d98608875b03dc04f815302b6047416980d90c7a18e433486cf051202bc2b3838f08450c2619f8309145234d41b983751442349c5134383889e0e0a184c309075a303c700440b8ae203fc2054e0194b6380401d8ded149938066fb8a5f1bff04ac04443ad8612303c1d64dfd99e20ba40aa4b838cce217a1d6c3ad14be2d961ba8a7796ca0dfa32bc08914ee069a1d6c457074e0eb452683731a32195c5c14bfb834e06840e9828d052a056a184c4fd17f626b46378b890d2233f4184837f135e111c2278373025626cc4d485b7075a11126f9c12315c12fee27e89b117f637cc4d74bfb8256115c1d383ad13520dcc6e3868d0d0a2fec1904dfb963e13026fcc53907b937de22483751bed18262b884c08c0f18243034cd584ae0372668cb7308fa06bc0c4868319a2186466a4df79a4a0dea6facb890d2235526f9c3751a69370e26e8dc3011137c666a816e9bdf082c0b74d37804e34da6f6c373005a2dae5b5869e9bcb04746e9420d84860a84106430987260c22632c67f0416027c63240ab8d9e02aa5e8c6ad17a231e267bc3731a69303e5b9847d035e2e2467b8c0e86af06cc1ab4d3d8686273268ec33f1bc92fbe19a89848223071412f81111a3a34f45f7807c8cbb19743034deb88ba353a1adc06306b537a623e81af0979379e19a834313e1379619a8a469bc70d0c4d54de19a9e10842cc86249a9f10946a784229bbf27e422689f49bbb0d3c3f84ddb85fe0d3c38742af85da0aba197c53d0a7e00ec19740ed824603b26ecc36b09a9375e1c98d209bab025409480809ba731bc34e8c4685eb11242278a0a83ef0dcc1ba89f4818702544c78d0d09ca137406181f70a0a0bd42de4cdf99be0dfa21ec439087a0f626e8c1cd1791373e1b584ce9b9b00b45b54dcb86ea0d6e1f3835a97c3187c5e2861b0d0a0ddc5f08b629b930f941f18a989b8f0ccc1bf4dc5866635026e1c11d0b5210da611c61d18450c261848dc197a20e0a6dfc01701d136a61af84d498471a3c6ca4b4d9a3e019a124c4f50a06122a0facbdb1845030e684808509ba07d40fb808701860b3c1248b4c9b0b14fc062822c9b070dac2cd8117166535e6291848a99071ab41998c829ad32f4467e4d5d81fa3572090c0f50241338e0dd8ce2862301841884d3b837a34ea012c4610049278e0e389e283e702340f94d65856e36a26abc4611ac9072e1b681ca88b7049422d4bb781f22eda607cc0f0615346e0118d829a2f0da46bc4ccb848a355a482c5271209320e5e8830a97930dac5e4443587c610d2605c25f1a3603a25d9cbb3086d2f5629584848d870bfc3614b658d1e11ec6654885910a2d42582ccab06fd2c0e1848c0b00cd1b1617c86c495ff0d041bf4af980462f520ffc1ff03f605ba578c3ed19852b9e0168d6894ff0dcc19d8d88947304941fa810d01d5278e12e81a28d571aac5f48b508c8700bc0488bac839f) (q (ReplayFast.packedGroup 6 0x28ac5648973005a0dcc343832080eb002c56b807514e2043c048812301a632b20a9c061132d01d6568833f19622b6c0058ad70156027c5b88a2b01ea01d408e8cb5132a18e40d48b89061611bc279889e80eb024422f80d316e228ac0a98117039e2ba4685400b95a2002c56d84490af618ac4508a2b00ea0ccc6978ac880eb15ec0058adb114228ac1f1839300ea34822bdc00b15b60e4c4ea8ad106ea11246fa8d8a82230414088400b91d62b4400583410af62752005c8ed088e002c30c89d48017002c04b80d301e603e40a9812514e123b6637867f16ea303c06c8a70801723b4568857b11d6025c00f845901a6002c4778a71024a267a476c8eb012e0cc422c80d3146d01d604b801f01e6041403a81c5039d18ae476862b07c60cc41c98d2108922b4230cc6190c5703e40828a71022304440e74619811a31bc34186190cfe18ac1c98c350192116451bc8ef19de29c2477cc6f0cfe2dd4315867916ba0e4c1f2809f1ba62e3c20680af023a09cc0a98113039d23b61988c8b145515ee199857a91d728ac450cc8b067e2b4244fc1b7039d15ee6628ac88af331bc1c98c6489db01040cb84eb031a2302171cb93034d083e121820e85bf15e4276857a842f0b8c10b82de913b2274475889f086623ba44ec8ed113a10b445048ed885e10c44764a1186de38b24f0c18916c525ae17e8d7886b70bec1ad48e9838e302a365c24d14210fe604b8c088267018c09940318062001a0cecc2f0c35010e0c48c8f16b2187c001804280632abc57283f9146e067457e86cb016a11241f18375006203640468a7d0dce04746238637068e1abc41e43f987f227840ce8afd0d9602d44748a7d12d6345251ac1230db123a61fc89e1033a2bf436580b5155e2b944748a0780ce25ae30e868f12d30d1467e43f9833a2bf436580b508920dd40188aaf15ca0fe46cc8a3687f30da41fc46cb80622abc6dd8ae4833b00c45578ae5033a387c05a419d955e2b941b28031033a28dc3658b5d08be0e746798a7d07ce30c4491c11d0db11b2e0ce8a370c362abc572836508be0e746798a34833b00c45578ae500463112018c923006232a4558403195de0ce45578ae51246307c57e819d146e0da41a6837303aa0dfc347863712d625a404b8e2701a634b442c8a7d00ba05fc01884eb188e0474365492395de27845578ae5033a28dc6de8af715610676577819d12462bf20ceca0715de06745578c1f15c9281e5578ae511d203d453e48e981e623a45034aaf9c32278405585ff004e328a51acc4b14f9259e66280b492cb10bc05a446986760ddc1f38c4b1a52186c2178cd0857325ec68681f481a332a453140b592ca259c15c8c9115c6008405a8331005e32bc04880d0816b0ae46488ae3000e11a430e868f016a35045764469857232a45578469191e28d2576caed07f302441fc4c91800e0cfc2348a35057232a46538aae95f70ccc0f94a7b99561ab24efc33f14ed140619f847b0a0111a65e982b9857238bc4ef8007068a29ec2348afa96030bf464844699bda2c041b58a7b00d206a4719846909a6139471844699bda2c041b580690352259c4b285230b062fd41b184690c4938ce6f68b0106d629ec03481a91bda2c0462e8e31835a2aba53dc2b914f606b404a8aae94f738c4013861d0d1e001c1bf83530112324c08e85bb14f538c630f8bc5000e385c4ef4ded857237b4717c08d14692bee5a88afa9bdb277c0038dcf868a386a15cc9df19ea001c15c836f06ce28d457183411b9e2abc6438e2e9b9f38c40d480c28573001c5808dcf146a37b45718085057200ec576833b03e5373e1b48dcf15c538c60038085007607cc57642b9835206ec15c8a349c5f1b445764e2d839201e41b1800d01ce06926e6c507090d33d60428013002a0d8c67a80868d9b0d0c3664c3d86e60cdc6e6405780420d3402b400b801630f2715c2eb02b538a60468b4a9c4f042c1734e2588de345a6e7cccf01552bce1ce8dcf090612043128af283f302540fc4e2388ce23e22dbc4e109b616dc2754e2188ce3162234c46903412b860928ae09c3f0ebc0048c4488d7164467d4183830611ac24c4a33812e264a508c5ef175d10a60d681b7154d0e2e51980f9142103861e58428817f02fc070838a96d700b41b9834116d5387617e836512b9163e1b5858f19f5257e07d81b100d9072e04c81ca838307044af4e1b8376338c1aa8cde97fb00ec47c4aab97fa0222103c59b12a501ee089807a840b081410382ff155538067008c8e9c3332a40554c0986d2042c6044e17868a2db270ac20b114934a607a8d291861384e36e85429c2307540554e0f839202aa706c3590819382e0dd8e07868a337a700c61f171231c619f8c709bdf0d145e6492b868a24aa49cc02f12712f7e0e88bde9bdb0d0433b4de788de0e3c18c4ae78a56142a220c637176d04b61fa812d088119ee34786910c3a19ec5e280671b1602945734de5988e26826e7c58f1b9d2bc61f58af09afb040c6be4de38376309e61380688c8700841a6864292730bf401089388d6b04744ca463f8c7e1ad26ecc3391af937563c4816b0f2135ee23d81629af30c0c1ae84d31af21342324c62b0c912d5e07a8a78940f040c503490f8cf635ec18545878b0e2d5a485c90f1216128c4604dc1820203d44db4d7b88de37626b3c15d1bdd) (ReplayFast.packedGroup 6 0x11a46d3868b0df9031e29082470425030606380c0911b0a64669487b871e389243bc48b099d21d610588f690e3159c5f6486788f22362432c3cb078a17f216bc8b505ae17142e785d11225218e250882090ab044c4c942bf857e02cc329483b939e040c4d146c585fa0c0c24546b386020bf41ae842507491a9e2b28bf48c5718ac2454687942603e451f467788f22c6a336c0f9141d198e2f884ea8c7f368c6db46399b6a2a82303c0ab157912d630384b508060ffc43846079192234c200887c896b12d44394245848a084a300c37513bd162e0c689a28af70d9c18d419f8516067a2abc54f08620b0c4c8425b8576096a281c4310586369a00ec74f003913b63a3801c82ff13b40bf889689db13b443a849b10ed13b625184a91129137e02e810701fe283a25ac8c5080a234a1c5c1cf016a1134003435b86b60e2c0818b5687170d6c1c54469886619b2232c4650d5200c2232c56f0ada2c6a1e0c3c11216128425688dc88af0bf4204c4c309090f06485891b094a23820bcc179105d0d6e08080f717450bee45f82fb093a12ac25388de85f70bec25084a511b50bee46b84ad122905fe44c849f10f505f600d81a682f312a43c0411f880a100c3fd40cb8196047c44684331125047e218842f111d032e4328863085a219a040c039010102b605681b1037a2b62056ca270366297a031c3c111f20eca030c17f02f9017600384ed08ae2a9c23289930216298c04f806300ba271c03080b516962ab41f180f3129625241ba84490af6346c1c784090d461a9c5ae86850caa1b3c5c78c47107a02b415d811f1552032c17d802d14fe0d6c30081790aae181a232c457154e018405a805d138e287426f8aad000e0dd46298a6307ce03d425a8aa908d2119226fca1d00c202d402e89c70206137c5548377000e112423244df943a018405a83e309690e562248394896b13b4373811d024634a4531445788ae2ab4003805d138e0d046378061016a115c556800700ba271c1a08d6888af115c50e84ed1c1e162a22bc05d00c202d4276845715521b9c08e81230c7d0186276898e80bb32c42818a1d09da137c01780d300ae017455383310696001c0558aa9096a18e4030464f81a60d3402e44df89be193c1a58aa88c9f193c55380ab09be0cc400380b506ea31e45c4869106f6073c23180618a06018450e464f869a137e01784ed09be00845d644df9b3e137c003463f94c60f9c69444df954e140c50e84ed01a60cfc42a84df107518e622f8aac8c5736e418a45038a06190c5534503996202d40038b71155a007c2818df68c33034c01a834b1a59140e27683310666198c55444ed8c32140c2768aad0c8e13b455680070c56365405a462b8c32001c66286ad155118662768aad138e023450e80070c32019c30e868f0c562a9c31c8dbb12d202d231cc08d143a001c4e386190d662aa2315c08d143a001c4e3861900ce187434784ed155a115c1a08aa919fa349c05a4619811a28742768cfe8b6315ac575457b86d20d1c490450381162872278c2fd06da2572276c4ed011a2872276c091138e019400384f1154e02ac27683410642298c6a88c4a89e3307c00389c71c3a287405a84f118a6298c1f384691a52248c55444f1943a0d1405a8375179a03d46298a6289db0dcc1ba8aa9016a0bfc65d80aa89bf029c05186c4896b12d42248cb1016912d60818bcd06e60dd44b38aa888cb0cec5e64061867201846be8aac80c3018460f8aa680c30c7466e833319162ab41b5806101ea298c1f789730d1e371a030c061063a33744cb4457800e271c34f89c7187a001a1d0cb9309bd0e4600383910742386c51643a1800e0e4467b8add0cee28ba1c8c339067e2b720bec17d00390676326864f0c8a2f146f84153831606344e7412d8a0e140c1fd4111838a068203ac37302a5002e0058abf0c8601d2087cc2316a101d64ea8ad1068a256c4ab800b157e043c56b8ad100ea0e742d88e1d15b604445158c5314e203d41c889d5179a11a45648bfd08ce04b43128bf6825b120c2764111821e2b5c03a800b0b5a2afa087c07513aa2b441c8810f02222b2419d812d15b611240ce80d9145506760818bcc825b27540888ac9005a2b4419d80750722043c22c80d9025a28ac1d38103033a019a088c07515a20e44087811115b611641fa8baa8223275456880750722043c0058abf07c611241d08d1b071e25a434786a5022210221d0cad1089227545158395820637ba1c8c37306ea2b246998ada821f043c5388ad100ea27540058abf07222b6c6998ac9072a34ac515439581f21aca1c8cad10892043c53880f900ea27541c88ac9067620fc5e6808d14550e4622480f900ea27546b683a70721043e53880f915a201d44ea810f159234cc6b68adb074e0dd4224839185f20474373808d140e28aa17ccc470c7e10d2087ca7115a2275407c810f011a0be2087cad113aa0cec07c8075021e0be63598a2a821f002c55f8d1b02260e840e782150416215203ac9d500162afc1a38ac919d22b42005c00b15ae02ac1b58075145604544b1407595a201d44ea806100162b5c0878adb015612dc1a082f912b225541908a7101ea0f9c6258a310d8a186c1c8839516ba372c5c784650aae12d4278432186d6064e1f78df300320d8a087c0ab06d62b441a0845f07d2115c0c98bb5074e))) (q (ReplayFast.packedGroup 6 0x8360e781d50e3213ac00782ff17a231f452741cf801e005417e8c5f06ba29141738079022608340e7820b0e1123ce17e82ff11e623f658b8a7b161d23ee17e82ff19aa376a479c2ff1c02320459445798af2073a474c7450f8609d43f148a3942e03e4528488d86ca0e746ac488987de2f8a355c10d024623a21bdc37506f51036355840c90c300241d583288ddf112c62b43d78a720f5a350c8ed06ce0c5a336c1a7034209740e945d58ab2146c2ea859e843310b45df869b1b4e08646a6465383e619b451245a58aba16922f3c51d090912be3d485cf0f4d0f0e2868b9f0a8608645ce43a981660ad432942cb8a1a17342a142538bce1a2a097c52111e604bc430851f014e23f2097c5450a4223cc28f88fd0a3624441e983c3120623fc09788a31b661a8430682cb11f608bc15a827b04a60b72165c51f11fa148447980a902862222097c51f11fa148447980a9025e2222129c25307a62e4448185d11221038e07182cb111902ee05d842f0ba61bbc11c86730dbe12bc1d446cb8a3a1b2a277c39d08450ea61d484ef0a85245615f862d1a2101c603882eb0276245248dc51f0d152456164853b04061652477c44b08922a7246bc0d11431042606881088b2b31ec04443e983e21784038828d0b2a0fa244cc74d014a1fea358c7210e8619f605387488b2b0d7433e44cb8152029439244bf81461d4a15fc53502f60afa0bfc6df046501c60f885e102fe051409d85950abe01c433e417f83e20b242f08b85028a04ec25f84cb0b7a165403884c916662ffc26284d703920d6c0bf44cb83e21784275407180e2132c42f45959726199c4bf83f500320fa61b184cb09d50a6e120829b05ed0de61b3831484cb14fc6fc41f588920f8c1ba81f5086e047404480270646339467e41f58d6238120adc1a7192e09920abc1c709a50556095815481eb0e745d440d182ae03d40688dc103e603cc0ad836b0b3607d40e6890a83eb056c2cd89bd17520e740fa89b882b726f40ad89c2855f11846ba415b82b626d409389b9073a2ea42b381bb08f22d6a0adc89913720de41ce83e91aae270446b89c481a307cc07a810102b6001c0688a69183e2a0c4778a9b0b2a06d423b86230c3e2f5c5c482ae91df056c07a80f303e6040400380d1183e2a0c22f8947128a0dac2cd88ef07322ea41c78151122a2a320a8c34b092a054248ac3351775165653486d31535056e0ad80d181ea07cc08081d517e203420adc5951c02056a157c30d09820e3c61f415b8b2a0abc0f980f5020203cc48a8c1f08c229cc17780d30122056a48bc4d70bed245660f8a8915161b4c30e868f0d5a2a046628a8711af0dd422686cd9a3e1b4a2cac2af03e603d470c8594855f07cc07a8101055e1b3460f8a728d9b040407a81f3055e0dac2cd8d830d9a307c5438375038e33ec545844d111732ac1c046cd81ea07cc08082af0b2b307c53242af9c0201740fac33f122907ce07a810300ca0d6c0ab89bf152e07cc0fa8a85055e29ac2ca8aa106ce30940d6818b08de2d6434fc15d0cf7071c0d0459594d62a14369861d0d1e1ab42d38a8e855f040c0ab80f5195226fa0fac10301ea2a5c0ab89bf067e32a46538a6a83e70d3454281f3195229aa0f9c331194d06fe0fa8cf11c55055e0f981bf01ea0404079800708be055c2cd8953071e0e7454182af11de0d0c5dd42af88be166c4a98095039a0abc665888a82af117c4a389450b2a0254176888b02ae03544bd8bda8b2b2a6c53480ab0da606d45418623073a2f5c5d4856718410e666a78de10732161a2c1c1c717910c9e29f853d064d0eb65788da883e7040c6d581bf837e07cc08180f519d22f6454741f3837e03d408183ad150a07cc547867b0d3d07ce07a8103037e160c1ba81f28b0703d40df8103075a2a141a08a6b122e0dfc0528691178a1b321d6c0f5020606fc53583451b7a2a3c6dd83ad153d07ce6938a9e837f04040df81f31b9e00c20f9c0f3020203d40df893f12820dac0f98a7306f20e741f583ed19860c4c0c683471b4229d20f9c0f3020203d40df8583016a0fa40f94583820206fc2c1805d01ea235c33d8bd914e9160e1a08ca683e70d041b5845f127e25044b984250d1e160c2ca88d717ea32ec05a41bf81ea06fc1ce8ba90b36159c079837907d20d1448d81ad01ea0d1407981bf06f20fa41ce8ba90ace166c48d81f3037629ba48dccdf06ea066c55141f38352316a021c1ad008506fe1a281bf01ea07cc6c1891514ca0eb454349159b06166c22f8953071e2eec48b8375035a29b20f9c1bf01ea02ac5328a89036a07cc66f8a8106ea349c54341bf837e316a489c59b1217139426948f78316212a477c1ad14d116462c881c719f523b66648bbc91d70bf424448e18976134a33fc291034916262be858917e912ee2c2859717e90d6633f8b750d022f5c0828571081a0d6425d415f82be0682464c1c90342068c009801b0112039c464407b811a01ea05ec345196d018e05e806291bf0acc5cf48db835e017246bc37515fd169e04885a691930dbc1b148c58aa6096a45fc1ab006122d62248d9891432ee45c7489f8892233a01fc03f092e23e244cc33f1835225e2728dd0912b138c5fc48939ad630622abc3ff0b86155a447c50d1b491bbe11c89088d1709345d742c388061bbc67c4247816e0332109c4330586) (q (ReplayFast.packedGroup 6 0x146c2ac859c8bb317643a1801d018e1d4a2ecc74d003a1d4c34582fd0602176439087470eaa146c1d2867c8e8f082400e87530d1604bc3a28053039e0c0c17e83010ace1714232875705562d7c28f867c8bb300741e98752803b1a2c097874500a6073c00d800f002a00642e785d30b921d543a687570ea217642ac8ba70a4a149c00e87490e86029c39083d1094e1d1a345c12f0e8a073c00a868b132e1d4c2e985c90e9a1d5c5a78088932f04bc3a2868b00a6073c18183010a72117c3a685cb0eae264610185870ba91a2e0e7836106ba10943aa84270b9e0f1c3a9454786c2147c359407986ba003c03c429f8eaa1d4c2e6874c843f10e45c941eb85fa117c0f9412f825e07ac0f3c1e7128d07ae02984eb025f1c6418182ff053e251c0f2821f0932014c4c888270036151c09781ea8a8f218c2a3881f0a3a1a2a4c8c1e509d51a1e3c287f50956208a0bcc179103d0a7e02981cf06c20d7417e801905fe0bb40a2813b029e03ac4a3829f084a1a1c0f9809709d60d3c6a287f08d0f0d843a8874d0eaa0fa42e1875683e707cc343498f931e264440d85c1103126462e385cd1071263e41a88370b86205a03cc07d028a01e24bfc525074925ce06b8a7282cf37540b381690f6d25ae4b488390b9620624b4c5d10b8a206a4a4c5d10ba620d243bc4cd106a174c40c479386ba0c0c17e8877099d1dfe41b85c510691cfe0a3871a8b4317343ec44cd8b9e174440b44c38e6e173c39342e7810a04ec044412f858a069a029c2e706060bfc02984cd025e168426484c30f261cfc3bf84a9094e25163f78bb10ee91e4e18182ff105220843cb8bb102d21e0a3bfc4cd0b421324101805305ce1cfc25489450a7612ec26b835d05fa003c3bf8793032e10a40288078928b080c0e789450b9215e4270830305fe14f424c84bb043f087c5c3494586060bfc4168bb10f0d15e618182ff0af21f7239fc4c30406073c18182ff103a14f424c84d70976087c112882505ee17243ed45a1825e133402981cf05fa0bfc2d081850e7e135c4a48957128a0d3c4b484a9104617044124969839e003c00a8835106e17142e187e1102e053c62f4957895612b441049498036133426281a08e7f06140e782fd001e005417f8829124220ac25685cd0fde204c1e8834f029e01522d0c12f099a014c0e785a11052248441585cd1026053c38b473386060bfc40e8bb10ef9168618182ff1762135c3c187850b821e1a097c4cd05ce073c1ae830305fe1b542d08bb10932135c5cb821f044a2e445d784d50a3e04bc39982f7053a255c4a487710eee02a439f4949895625243fa87bf12cf20141ea8963814e1ce24abc7fd0f6e02a43a749498956255c1ea89490b861ac44adc80701521f024abc16b0f6125261e783d50f6a1cbc05387fa8e671f8c3b987db0fca12ac2e187d3079e1f62097c6d5039e1ccc097882302d61efa097c1cf0ba2171440d8825079e12ac09747338f0a17143c345a18daa133402987b90b4213245d2879302ce1dfa2d0c6d500a61ee40e7882b0e6620b42e185a08e67014c41584cd06ba1ccc3ee86cb09aa01c438b47338daa1ee40e785d10b43204c1e983c70e66029c3ff44cd839e34fc02982e706060bfc4138bb10932088c10f82250b4205e426687df05ee12ec47e814f0e31014e0298af48a8f151c4174863893e1e02266c82f05a6073c2a088ff103e13344b547158a7615645fa47118fc2126c3ed405385ce255c0cb894900a6178c028871509361c6a2f1c5e310c61fb22f1c49d0bc5014e17389571292152c28f86d5032e014c384871101a6256a388c49d0f62029c06987288e131f9c24e87fc80a7152c28f86d5032e014402987010e12029c388495b8f6e25664ac87fc92af25244ab849f0946129441087ed0daa0f2c3db87fd07aa2566053873092af1df424e849b0eea1e0c1e586d50ee21ddc1ea80a70e45255625184a50fe5254e1ff874c92970bf417f8051069d10a62148a2d0356287a4a4c4c5128f006c0d049458fe61fd42e087f6895f12bc3cf493f927e1e124a0c30305fa21de28e848a8bc7126c3f9454789461e02173c2e709ca34fc1ae830305fa0bfc10e85a1043e151c24c8bf509b2156443b45a186ba2e445d7851d099d087610e84fb175d0b9e2728af505ce080c2728d3f039e0c0c17e82ff104e2ec40bc84dd103e168447e88ff049211642f145a186ba0c0c36385590b410b9e17384e51a7d2486490882a85cf1394173493f8ee6173c3c149219052173c3ee49118fa61fcc2e787f485cf080c173490386c20d741e683d3083d23fe418882f0b9e1f7a47ec8151062173441748fb8f6a172c3e04791835e1e422bccbb10ee50a6614c81a4841b127c3f741cf839e023417f81cf0af2083452b8a4f01222dac4d948f3800a05ba106c579039e0bfc106800b11e6323c0d680910c46187c66a89f90c962f145dd818906121bdc00180a702dd23ce2bc81cf012208340058c87035a2bec50048e1805a328a2bcc2fd039e15e40468a448af30bf4106800b05fe23f2106c095039f0bf42bc8b17041a376c0e78ca9001515e60e7800b195223ea173c35d039a2382106c2fd05fe083466a8b0f067627ba106c00f002a31520e7c2fd05fe23cc0e78d451bb5073e0e7835d05fe083452b8b2916e2389c173833516762a7407981130af1) (ReplayFast.packedGroup 6 0xd8410f80ef025e0bf414b87df00fa07cc097829705461ebc3f081cf0fca170428287e28547073c09782970fbe01f43f087e50b8216743f1407d803a03cc029835d001e01f45cc8076852f073c0978297003a087c02982fd002a0bfc23982a50b921f44419826f0406011c151838509d62acc1c8438586060bf418085870a6214f4412849b10590a8e20b81cf0b92006400e80f306c2087c07782fd054607ca152c1cf08e604bc14b801d043e0e1414982a503c70bf4180897f03c50a4e149801c870b007402985a305270e1420a81e2843f00740978053039e087c14b839708e615741498411082e078a1cbc1cf025e087c14b801d00a61f843f285c10fc61574149841108321eba14bc3970ca1087e09781cf06060c045af8b93043e0a5c43b87e10b421f8a14bc01d01e6014c1b0835d05fa003c00c85250842168c14b807d147207ca10fc30106062d7c00e80f306ba0bf4007821f0cce17642cc829700fa07ca2ecc01d01e6087c333801b192e04bc02981cf09d623fa2eac7c301ae096c33086410211167e1e48726843f0d8400c80ef043e03aa239c77f0b9e172441c42a38402149c38a80f306ba0bf4007807d00ee0a8c239813d0edd167609781cf0402149c38a87e50b8e1f6400c801d01e60d8402982930ab303bc0f54505839e04bc00e82030a0a1f942e387d9082a1062282c5590a762fd4292841981521f5220bc1cf06060bf418085c9082e14941d28415072e14ec2ac82030d85105e20b8418899b00740798361003213340778a391725106602985a3003a03cc1ae82fd001e106402985a3003a03cc1b080191a25133617e80f306ba003c20cc98103e5105e00e80f306c20d74210841701e60d8417e801912b62d3c0758667083211cc3d680a90f8d11ce137897288331d6c0548760882f0c0c180895b0a76080c2c34385839e007409787e1053210544018385014a1cda1c2c52704890a4e293855d0526167a152c01b0546069214cc3970a7615641018bf50a4a149c0f1c80301521ef20b3c30305fa2f5200ec167018e059c2668299003a014c0e781e30b9e17640e78419054a105a0f1c167099a0a6400e8053039e0e140f18419082f149c5cd8396870b006c33f41e3839e133443b873f0039059e00e812f00a6073c17e859d02ce0e1447f804703c620d425c86e90f2d078e0b3859d08de0e1400e8299039e133443b84170a5e04bc47f805306060c042e785c90f7e20e45af81e30e8e0aa20f1c16b02da1e140f18798870b059c2668299003a073c20c8385102a174c4174385839e13340b3801d053210641cb853b0b3a014c18183010406161c23985d30f7a05ac0b683850f2e078e0f1811503a511ce40b847309521dea239c30305fe2ec424d8812872f0e5c40d85c9102d0e5e2e985cb106d0e163bd85d30f05059e2668299003a014c0e783850832146c0b383970baa152c3bd85cb0f0d0e5e29c829906060c0410e858682cf0e1428d801d053210642ce846f099a014c0e783970a0a167c1538166872f14e418183010b0e17540b588fa870b167423783850f7e0e5c3438299003a11cc20b88051206258a239c36106ba2f0420f439785320d841ae83cb079e107a1c2c59d099a0a640e7836106ba0e141cb847312d2107c24f84ab09ae0f2c3f7447380a60bf4023859d097200741e784730f1a19f43874473895616721cbc16b0f750e1626681cf0ba20a6400e83850f76205420b8801014e0f4c39a43858b3a145426681cf0ba20a641fe801d00a60bf4023856910161dc43bd81fb082e0ef43bb87790a6e0e141cb869908e6183a405c053003634f4275459d899a0a6400e8053039e167440585e710461edc2e88811082e0f4c4ac480b85fa122441185cf1041167618182fd0832167424686779022174c410459d86060c0429c85e71022172c4c88824899b014c17e8489025e0c0c17f87db0b3a202c3f184cd0ee62ec460b87110fb9133609787db10161f8c02982fd0b3a011c00e8677054e13340b34677825e202c3f1801d053210643ec8677025e014c0e7852719da167c3f085590b8e1f92405c05305fa1674023812f09721e2c00e80530dd319f44a4467782d61eba266c2a505421f8c25c878a85330074266812f0cee0a643f14677825e014c0e782fd09121f6c33b856b008e1f7a33fc2a10cfd167609787de899b007417e81cf00a61674232894705420a5437481cf0b9e1cfc26646e9839e014c4cb85d106060bfc2f386e9102a207c3dd83bd101605ac3c083cf0fe22ec418f8826932f0bf417f8b0d0ad62c22374c0530bce073c2e882fd008e15ac374867710221df402982fd001e00545cc83d3031a01544f446e983c6094437481948b3b167400e829980a6168c153801b053116762ce801d00361d1c0d04949802a021233ec01b0cf91d1e0e7812f11fe014c00d871d0cfb01bc0f481d3052a069a2ecc9491032051c38e459d803a16742ec867d054233b233ec7bf0e8e152c02985e71046147c33e830305fe0f545d887f5093a20aa3a3c7bf00a6179c411816b0f091a2e28f83a48cfb1ce405388048bcf0c0c17e85e68bb30074029830305fa19f42f385d88cfb006c33f8cec8bb31674411879902da1efa2cec01d00a6006c2d1851b0b3a157415381a4803b04bc02981cf0e8a1a2c00e87530bb217442e587550eae))))) (q (q (q (ReplayFast.packedGroup 6 0xf543e940798f5e1c9c03c80a70fa901e64a087db0a3e0f2c2a587d309561dca02ac07700aa05241e3814d0daa01e43928743014a1eca03cc12f0e92029c390405580ee014c1b0830105fe0154113822105920b1c162813505ca206c3e8876f088614841d987c1101e09cc4b2405580aa01dc12682f700f201f402a81c709d5028e17e83010d1501f600d8245034901e602a8077049a0bdc1b0835d003601f40d2828f084a006c0cf835d09a601e4029883300ee00641568b930bce151c51c87950ea2207c08f84b90c7101f602a8077049a0bdc14e829b0a8e01f43a8405582fa073c02981e710660bb400e836105fa006c007801500320bfc3338b9315c204940d08c9501d607940f0814300aa3774051856f0ada281419b8b2c814700c4003856b06660d044f94077839e01dc2e680530092028c3f287d901ae11645c940d7839e01dc2e6804901461f6406b813d0e19035e02480a3039e01dc2e687d901ae051c38640d780320d8407880490eba1f0c2a981cf0b9a1f643a288e904b6035c32f86610c82042420287d50b3e0aec0fe805300921f940e788ff052e086a051c1cf00ee173402983610036003c00a8019027203cc09f898f11fa1c4c038813b02961e3c3b280eb0e5e0a1405187cb03fa0aec462865f0436135c409817b0f4904fe0e785cd027203cc1b08019027e053c0a680eb0e0a1c7c380820d01461c2a106c71903fa154c13a82bb04b6197c10d84d70e2e05ec3834139827205240a787028273006c007801500321d340a2871281df131424440a3848a199a03bc0530092006c3f08837059201dc12080a30536067c17b40a380921f840e7820d045223f203bc0490fc201dc09c820d0ea61ef402487e1039e23f40a680a280ef01243f087bd045201dc07787368273051438d4077902e01243f08053106e0b241b0835d001e0064125814b0272050c17b876b01d61d4c2128077080609143e780d711ad091600d828d034103be38d8145097d014e02481cf0b52014c4c780ef0b821f84114c14f0e35028e0518736841b07c438d41f3814a1d520f1c805014a1ce209ac36104520b1435340ef80a601243f181cf0b52263c0a7871c80a703bc02983d507961ce436a8805014e1efa029c94101de014c3fa40ef9282080c07785a9039e170c09a881103c60f4c4a087b7078e256209ac1cf0b8604d41ea83cf07961cbc36a87fb014e1ed209ac1cf0b8603bc09a81f3041a246c3fd420d878e0c0c17f84ab0eee2ec424e87fe83e71fac1e387e6826b073c2e1801d060e04d43f541e38a720d842908bf50aca0a2c6764135803a0c1c1e986d50e52029c3d840ef8b52012400e81cf03e60f1c3ea8941079e1f6c18387d2809300740e782d3009216a42e281f308e60f3c1e389410fea20141838822809301240778835039e0b4c09a891103c612b449f41e3906a073c488830305fe2ec42508920826b01240778835039e0b4c47f883909ae2484251893f12961c72077c94100921b543df80530fea0f2c4b34053904600741988307100a147c2a586868093014c09a801d055603bc1e3804903c60f3c4a0838483c700741e7894103c61fc43ba87ed09ae08320f1c1e309ae0914183877d094a2072122c7090ffd012600e8049079e0e1412284f50a950e163fb8825060e201a077c1cf0ba200741c281cf01de25ac1c8894110210e463bd84d7093e204a1c2c0490daa152c40887b50a3e1fec18387eb07aa029c39742ab802a0222152c2fd05fe3512151c767060e1d8214cc30305fe251209ac1cf0b9e00543a9813501110a5e26b892102f612ba09ac1cf026a21da122c2cf18c50876183881083c7207c183880080a7014c36a81cf0b9e0b4c00e887703c607ac40180a5098609142958821060e0f4448841eb85fa0c0429683a483c7073c22f887680a703cc0e785d103c6014c09783d30f6a02a43fd41e38b9e0b4c43b87bd014602a426183c9100504be26587b301461caa03ec80101521eea029c3c70a8d00760e7812f003a01f402981e303d607cc10e83c712b508760e781eb043a00740f185c50f7e0a5c0518738852f01f40e7805303d604bc1e981f2843b007403e81e3025e1ebc05180a90e4e0f343ea41f392d61f943f185c30fb107ae03e85390036146c1018bf50aba069a029c07d0daa04bc0f981eb0f5e1f8c03e801d01e6014c0e7830305fa0c0410f846505562d7c28f841883e701f428d821d0e2907ae03e801d01e6014c1b0835d05fa07ac1e68427052e07cc0238b1b080a200214bc01d03c601f40f583cd0f7e0a4e054880483d707ac00e80f300fa078c10f805305fa07cc02387bb01461cd210fc36106ba10941e3842683e7007414082fd099a1aa20f5c01d03c61ce405187be83c71b5403e40ef9062174440a407d803a04bc0e7821f052e03bc47f807d10ee006407983610ab103be14b801d043e07ac3e781f3003203cc1b080ef039e0bf414c8b4f0ed6035c4a187150526149c0f141eb852e07cc0f584170402149c38a41eb852e073c00c801d01e60d8410f80ef025e23fc43b807d03d50a5e0f98019003a03cc1b0821f01de04bc02981cf06060bf43f0829711fe1f8c474804709ae15a42b585cd12421f642ea875d059e10e42de84f5090a1c4214bc12f0fc207cc10187150a461f6c254849b0af107ce00c801d01e6) (q (ReplayFast.packedGroup 6 0x5da0f0c0e3040609ac126813f034a135c0f082df096e23aa108c4a10f7107861ff823d102d0696071880309ae12843ff4063827e038c101826b049a018c10881e100f209bc40182390a1a150c36d86e50cb618340d281eb0ac209b2137c0e3052e144411c85430db61b74372865b0d1218340d28b5503d61534136c2911186242415141eb8f8e0c1c3e641e18a760c0c180852d16be142c0f5854d07fa078411c888e83c307ac1fe88210a2a15dc0f086ea8423018c071820304d609340e785d706c20d742128211052e07ac401421181c6018c0fe41db8e920c1c3a74063827e038c101826b049a073c2eb853b06c20d7426b82010a9a16d42b081db084a018c11c850d047a05dc36e868916aa15dc20181eb0e91018e40b87530f9e100c158826f10522524180801505fe018c406831f165604dc217876a83b7038c101826b049a14ec10085610a5604fc0f4826d04f2084431982a10f06076c3cb42798f9e0ac4137c73704360b7433781e18cb60782136c53b040215340718203049a08e428685430dba1a242ba84b702cd04fe071820304d609340e785d7027e20d2135c26b01c507a607181e904d71f8426b84a10fb90996285825b8a5207f2129c0e303fb12b40fe424d90ee1c5412c85230cee0c1c3fd85d3100507a607181e9102e135c11ec4a11025085e291871483d3080c0f488770ba61c542928523053507a60e785d703d208e410d822f106a1cdc3de823b0f9e154c13882170ce21a245aa8ccb100508ee29d8303060215845af82010a5a0a6a0f4c1cf0bae07a410b8b4705c209a415982b10f521d643ce82810ac2230c3a041e983d2038a0fec4d703cd07a633986df02ee135c414894905fe129419a833f0f0607bc5604177839e175c165813f8942135c4154135840604fa071c7f1040604d40bb801b01c604fe2ed825b0091038e0bb81350fe2006c3e987eb0fe6174c11c81cf0bae1fd405d80e305961b94306813f0ebe2424134827b1b621ec209fc177026a1fc400d80bb026e2522071c7f30fea1f4c11c87eb0ba61f9c1ff84130dc61aec3f5830105fe11442158d7681770f7c3e987eb0fe6174c0e785d70fea0c0c18080bb04f609c43d887c50a5a2d7a05dc7eb0fe61f4c2e981cf0bae1fd446f87a08037080c3e987eb06060bf43fb85cb056e073c09f87f30bee08e400d80bb0e520f7c29282dd0ce6099436f8589043a143c24287ec81771fac3fb894901c61f9c1dd87e9017604dc3af40e38472172c20986e50c1a243200dc7eb0fee04fc3f982390b96080c1b0830105fe07a40fe87e708261b6c34d801b120a1ec413587c501c6110c3af86bd08d21fa200dc26906c20d7400d800f002a0064276842104f209f413787b10f1a1f1429384c90b4907f6134801b001e005400c82531b6213b413c87b083d30c0c00d800f0602005400c83df0a4a0994285855d0f8a09bc0f4413f8b96073c2f287f5027e09a413d8ced0f6104fe2e581cf0bca1fd409f86ff0c1a1be4344854f16aa1f9c67c8237079a1ca209fcd65027e10ac216875f018a1fa209ac177129207f409a814b04061c54292851b07bd04d60fe81770fd61fdc3f885eb039e171c09a87f283fb1fd409281fd0bc21fc20fec17703fa1dd40f6c24d0fea049411d87f70fd61fa421687f50a9e04942df87f3047a0b2c3d086db058207b2126c7f50fee153c09285bf0fd608ec3f9823d05961e8436d82c1177e16bc09f842b018a1d7a11dc5ef09b907f63fa87f7024a06143f885ef05321fcc09285bf03fa1bec36f82330bc618cc3d841fd8a9e04942df82ac82ef05dc3f841e9849a13b20bbc2af0eea05dc3f9823d03d216fc2f885e90bbe1f4c3fa87f7056e14342a186e50c1a32e43f682ab053907a61578177024a1fd414287f30eea12a43f641778eea25241018303060214e42f683d3077a049439487e90fea08ec05b85370a361c5428587f70a9a15743e281fd057a0aec3e9826d03d21e843c681770cba2d4a136c1250fea14e410183030602146c285855d0f8a13ac26484bb0f1a076c136805c8577053c4a442af855e1fcc2f68c17024a1fd2157c1850532150415781250fea0a142f142af8b7e17c42f485df0fa61fd43fb82390a1a153c2a186db177e0ab668787a085570a143fa81250be21f4c0ec87a0853b0b6c13f827b0f1a1ec42628166850b148c142429b90060a5e3f9830710410a3e3f087110fb612a42bc428b90061ffc24d87fc850b0c0c22b42758fae10b43f2427386b61d2212dc51b0e290966292871484a71494126c2fd060210741d2424b8a461022122c821094620720bec17d0f090806181830104022b9a120c78b04f61e22050c0310356028211fc5390a7617d203ec73500fa1eea114c82f104e126c40f422781562c52110c52b0d89031618082ff018a0eca10ec23f0a85086e11f82370fc1086628c850d0f79083609285bf0fb21f541ff817b0d6e11420f3c5e30e661fbc253882883c31f843e781a58aa60ac413882588093012409287e280a704940298838833f10bc407417d8ee209ec3b9417b8b8608620a6c117055d05260e684e8827f170c28141358a36094a092c56700a904262fd898281e30cf45f040d78356239a052c30305fe2ec203ec0a7100101e610e87fa80ab01dc36a804900ee015403c89410fb600741e687d5060e) (ReplayFast.packedGroup 6 0x16ac3f288390f0e1eac1ff81d915a502c637e86bb07261142054c769105620b43ff8557102501f60278019026a1244270407182622522031c12f0189015605180190092013c2f6813500ee16fc04d83d5077e0f2c39c872f0e761cc4396872b0a2e0ffc0bd854f0dd611dc2b9404f80ee252417e82ff00c604bc1a7804f01d6006403b828f00c604bc03e8019014601242fb84d700aa018c03b8071076e0a2a038c0190436018c17e82ff069e01044a4804f0152028c02485f700e201dc05940718146006402485bf00e20f0c371826904e20a0430582471a221f243a587630ac2230a054c077014602a202ac06312920bf417f834f009e006405180490bee0e3c02a83d9008201dc2df811f043602c43718daf016705f43c140b18d76182c0518019009216fc18082ff019a02c4059839307661d942158450823f018c4a482fd05fe0d3c027807701d71cdc39884a90e4502a63c280eb106901f6051801908c6012203bc0a30032012418182fd1282122c03185290a5601dc2fe83d100f901de17e848901460064271804880e3028c00c80490b7e143410e854304721c9a00cc0a9024a00644a481f109c602aa00cc949028a006403b80a300e203140ca83cb003102a600c80a3015220d41e580c58146026a054c0a300321504031812f0f0a02a406280eb8952208a062c2fd0602310a054c01901461504031812f0f0a0c0c17e839f0952122c411407780320f1c1e2806280ab0f6421e80c480a7014c402875508022062029c11f12a61d2200cc0770146006417782ed024a13ac4184019929205141b08019027603ac051835d029e107c029805500c604e41ad829f039e17843a84055929205142ee8ced00aa02a203bc053014625241b0807707d21e4c1ae80a300a60d844a4807707d2133c0a28019027603ac0a5814f083e018c47e81cf05de0bcc66d813906b61ac209cc94905fa0bfc0b540a9900a1d5405487be80ef25240a2814b06ba053c26984d50bc21b2c0e7807703c60a7a029c0a300a604e42f884dc8273028c04d80a306c20d7420f82fd05fe0d3c02982d312920d8400c809705de051409d80eb06b609cc09c873d0eae155c3aa419586060bfc1148bb102f105f612284a9093e20a20b5c097069d028e051813f92920bf417f8091069d04be4a58948818f0bf417f834e814b0c0c17e848c81470bfc07180630a36028c5f787148147038c17f8ceb00c6003c00a80d300b6305c05284d88137018c0638949014603cc09f804902d6025c17f80e31a3a019c311864b00c614e42a2830306022fbc285854d001e00540a0805b04a202940c28131013601042df8941032a05d40be81db025e069429a882b0f721da413d863083b70ad41598758834b04bc11b81a50eda1d9c3ad851508ee09ec33a412f8e621ce4392812f08ee11fc1178674834b08dc31880b3036e03340ff83a90c5905f639387af0f3e1f743ae81fb04622452097c73904f61c92051c063018e05ac069806301c6087c0518941025e076a09fc0e305fa0bfc09f82ef1a8a25240a28063029e151c1b08019027603ac1ae842501c6025c4a0835b03b504fe4a48145029e018c09286d50eaa018c3df85470525029e05387e3027e1eba053c0a70f7e09dc3cc40a784fe0902031c30305fa05f4053824b014e018c0be835d034a131467d40799292118c2fb814b028a01e20d2c8eb02f9067e3bb87d503b21e8a053c0e3014e20ba031c06302fa014c29186c482fb038c0bbc30305fe255c2f181e70e662ec4253878282db05b440d819f0edd05b60b68765085a1d8a0b6c431086620220b5c2a501c5018e03180e3014e018c41740a786060bfc25684a1014e1e0209fc20905060902053cbb1104d01e61ef807186c20692031c94900c601c44a340638406038c03185df0092096410b81fd0535018e135813f00c609ec13880790f7a08ec3e7407981c604fc135806304f607a4101824d039e175c18182ff00f21e6c0ec817d1762084203cc0e303fa14ec17e82490401018e09f80e3040609ac12681cf0bae07a4031821900f205b411c80a70e9a1ed40b5811f02ee384c1b086890aea11f440881a58a521aca0bbc11f040614ec18183010a9a09920b5c23301521b74344816a814f038c101826b049a07a409f806300f205b411c8361039e175c053840307fe1d2412d86b2814f05dc36e86890432073c2eb82030a760c0c17e83010aee0b7c2a68551096e142c053838f091214ba0b6c203049a086440b87530f7a100c117816d05ba0acc3d3416d8ce21a24054816b8aee0b7c2a880a680f304fc031821901c6080c135824d0a762524181830105fe01e40d287bd03f608bc0f087cf0ac22d7c294882103d60b74337816d02d61e5c3c182951762230c3d3882902821dac15f873683d709ac4a482b502621daa0f0c2b10aa6078441081eb08fa15d20f5c22f1b5a1bca0f0c20306060bf418085290492142a0d2c13f00c60864071820304d6093411c854300f204fc031821901c6080c135824d0a760c0c17e83010dba1a2412985290a1615342bb83fd0749029e1868b8b1bd101e609f80630432038c101826b049a073c2eb83030602069418380a70a5e01e414b88f116be0ffc0bb863f03d5029e1358063034a038c101824d1292078437886df047a029c11981410e6d08f63da87bd0472))) (q (ReplayFast.packedGroup 6 0x54037809901d6333c25b80ab1c522992075cccf002a38a40754099802a0db408a81c1002a38a400a806f01320454101815919ee25340468d0d12f6117c0df4159802a0db40468cf4813300547148015063a04545b8834f01d602640ac80f7107d05660e58961006103ae037860712da0052054c44d001501be00a8e29002a2dc418e834f03aa065c04681ec80a703dc420401582b2190c0ac8af700de0564029807919d200540f589ce80a7056457b8159004601bc0298aa103f629e453580230392313c0cb81530151014e0ac802306d201bc04f80eb140a2b5403c803101ee014a075c1f502b1014e0c48053035603aa0accbd300de07c467489e880df333c037414b84ae068a088c46312f63434678815880df01bc0f88bd303e607a2037c1f10d5a1a3c34a8bc30c8a2f9c03781fd03fe0444356868f0c4e19141b4801f0316044c34a860517ce025c42a81ef0062077c0ee84790296047a088ca89035e11e4058818b02e2044453941ff8d5a1a3c31b8c47023a262a0fecdbd0d5a1a545f3868f0c8a2f0c0fe89c3035e11e40c580b102e226dc088c15d022107f6356868f0c6e3822037c1f118fe07d40374113820a06ac10588f30356082c61b406f832e36f44dc86ad01f20c741a78691178a062c029884510de01bc45381ab0226275a0fdc11317bd03ae10580eb0c2507d6011808d18f907ce1b4808d00f233d20f8c37314ed07be0d788be83db062c42241eb8d5a33a4347869513ba2f0c3228be7016107a667489c883cf12246a441e38ae2101c1ab41e1824a26c20edc1c709e5067e0cf89ec839f357c37b41a5993e02220cfcca9157906160ba8184832b120c09c41859a7e2da40a741818356082c2b7828882fb13940be417f8386163a0bec1cd0b0a134a060c5b30bf1003e00780c080c3003c030417b801e28420bcc00f1a0905de0078d8e82eb003c2ad4173801e25720b6c00f07e505ae0078b6682cf003c5ee414f801e0d8a0a5c8df096504fe0e38c4f0273003c0e3859106c6278c0d181a104c205840c1850b09c20fc402a4135801e00bc1b1808901ce069c0c184db09c2138c167843b00a904be2cd812f03522bea097c90f0d1e3712092c00f1975047e35684791bf504366f58d530afe1b0c21040ef866618a2076c1b3016311e40c580b081d7189c3228c3681c702140098c9719e9033668481831929031e24885a903e903162718af281770b640ef40b78d2e33f2059c107131102c6260817304f6077a054c21503563852053c57d18e902961ef807d07b9028e086825f01d9026e0c08ba080fb14a46084079811a215203bc33f070501c60558aba80c7003c65d8b9280b7090c66d4055801e3632029c33b13c10136068806c8093245c2fe401d84be04346df81a680372dbc0d0400f827e003a00cc2ef0bf900560dc88da801f012400c801d002a013400785ef0bda006a007c04906060bfc0078bb1030a079c142800f030a0c0c17f8bb103ce013400c80790039013600a8049001e25240f78019003a17842ed85df017601340cb401580920c0c17f800f176206140298019003a252417e83011a8a0ce402680150bc2176c2ef85d703ce0f7c077852904422d7c05382a915b9005600782ff06062ec4270400f801e006400e8049002a05dc27188ea802b012400c801d0b7e1dd43f9895509521fbc3f684d70f421fdc27182c1014a059c3fa87b11a0e05fc37d400f8092006400e85ef026a17b400d82fd001e005417f807080a7012400c801d12920d841ae82fd001e005417f806300ee135c02a85e50bde17b400d8d4500b60f346598b110282014a02ac06305fa0bfc007801500aa01c66a280d300b50156024807709ae018c03884b705fa006402a8ab70eea1fcc3d084a903b21fb43e980a50cc607b203bc071096e0bf4031807709120bea03bc049003201dc00e40638092018c17e8019003a0c0c17f8185176203bc0f380778bde04d4270407180320bf402480710039018e17e801900920074031807189c6011a031c2fd0032015455b84b705fa122423c879080ab006402484e7003901460de806c809f14fc1eb40498fe20bf417f8d450122252200cc9490146006402480510135012606380c4803301dc027805501c600641e781788033028c00c8049009e08fc03b830305fe17f42fc854500c6126411185b317e9018e40f8863104d015605183310135013e051804f00aa0f2c04d405580c6006402781350a72080c03b80a3009216fc2a28bf50a9a01c403e8055100e1ff43bb88050faa1d2428a82350161015600c805500e201f40518049009e080c29c809b0a8a2fd42a68135077e16fc0f9851701521f5c407874b046e02c614082c2815301f40388203009e14e405180190092026c17e82ff0a8a2fd42a6834f00820efc02a85ed026a16fc05487e504ea0832054c237048e18b4317817b0d121d5c1408b5480fb028c00c8049009e17b4038889900a901c60518019009e04d4024809b0bda0efc2df807100fa02c440d88191012084c3b2407d81460064024830305fe013c09a85ed00aa0d8404d83bf087e01c403e80a909ce12640ba816d00c616fc40387770faa1fe40cf87a30a6608d405b8951091d02c605180190092013c09a85ed06c20d7420f809b077e10fc10185390a8a2fd403884e702da153403185bf0162) (q (ReplayFast.packedGroup 6 0x24e0838092813b195408e81e9086d01be00a806f013a0374565409b802a0592037c06f0386030a03ac4e509ba34fc1b3814f1a1223b40f8809b03f21152037c09d002a12dc0378b510c3e2f1403a816580be273203ac165063a01d20b2c4b700de027400a8193033a001c08380670c3e2f140b28ca900be279a0cec09d096e01bc0c981cd0185064e00a8ab702cb0cd4645411f834213440ae8cbe80eb24e403a409d832606740b284b700de005419e811f013a27ea0cec19d032707bc08f8165096e01bc00a831d0326027464289fa813b0d9c0a7831d002a075409c819709ba157c26d81830342069c0e382cd013a001c072810710f1047e0b28021069a047c1bc839b06ce053c49c8d3f09ba157c66483f707f5064e0d48193034101d6010836700e905960b284b700de0cf42718203002a0c740ce81ad03f624a44fd81dd000e04fe09f81c7185907ee08f846f098a062c6338b58833b0c7427e8d4482cb12dc03781ef03f600540ea813909c606b40b2800703ba27ec59d820b033a02ea0eec015190a07745004165838e005418e8203035a07f40b24147880a0ffc4348147115107f6642892883f7190c0f7c4b700de075400a831d09fa0d3c0cb813903de001c0d88c8503eb329c4f341ef835a071c45341dd8316041405d82d90cca06020e8c47b031a3362047c3f7029d01be047806f002a333c52a406f811e005452a8b39159e089c011836917a627fc0c78c0d0c26189c322806f002a01e4113419583160172047c08f01bb0c74066408f81ba023a09cc18d0316273206ec8c9063a07440fa408f811e0372074c01101d1037600a8a2314a203741b38bbd031604e40ca89ab00be184c30b86270c8a2f9c0e3800701ae044c2378009001a07746498656832b04e41b3831d038e04d209cc0151446062c5de836714a224d449b8139000e04141058195032e21a4452811b042a0fdc4ed41958042313c10a8091109904e600a8367126a24dc18e819509aa165c09c419586ce24d449b819483bb350c05d8a5681bb00545288a23063a28f468e8c6f0d02192c5b0847b01ae057433d800681b7063c2c5408f8352005406d808f1a06030c52a408f8352036c00a831d1952030c24480dd011e0d3c6a28b1508f6215a06ec9b111c2290a06dc0db01ba00540ee8acf03ba06a400a8b39181a07bc0d18d910c26095c2208a9a83bb06a418e81dd03ea005451141dd8352005418e81f5035224dc49a81ab000e05960d0800d027d037606d8015063a06a40b280dd03b905960d48a5506d205944ff40dd835207d44d58937126a00840d5813f000d036e00a80db01b907ae5ca830a81b701040168015063a0d3c6a281eb0082065c0c680da83eb0dbc0a782031192356c0d081391b22004c0c184f909ea0fec044843b09c103760d4831d03ba03740fa89ff1c322c520fac1a906de05940cb89e7069e3514494892713f606ac0c5847b0726001c45e88b90a5204e206ec1a9147a26ac528847b005e06ac0448007023a364406e8a1683e3089465241eb944628f4528839318c1077656789cd14460dbc0b2419f88ba07aa05cc56d017105160688bcc81ef15fc65940c786d6138c63940b187ca102a00acce9002901d66ad813f0269005627e801500ea031c4d780b117a2269c1b380f70d5a1a3c31b816b1c122682063c0f701620ce40a28d0909ca031c26e414589fa0ce407b8cfd0d1a1a141b98145064612440cf84db016213f400a807501ee13146668190833f0ce407b8cfd0d1a1a141b984fd002a01d45e889a7134602c422481970316051419183670322002418b831b078a0f2c466849b11a1064634786370321051607b8339004e33f43478637002a01d40c840f7816201d400a84fd135a080c18e816100ea13f400a89ad01620dac0a783ef134212dc0f089af123a080c4d1819717a2062c4d3839d08be081c4d280f7018a26cc22682d9108e21cc0a288b0827f0d9c09f411f86ce3002058c075002a02c408f89b0830b163462c411f802a01d45e88643148502c60cf80b100ea00544d18075002a33dc3218a1e81631ab434a860517ce1a3c3228bc308f20ce40c581af016212cc0ee811f11be077a0b0c36b09ca070c65081a11216163c291818302c2061203acce900e906160d18185074107ae2c984ee80eb067c03a412d812a2df468486d712f604b40a7419f863a056e04a815a825b1264091812c825f191c67e407580ea0c1409780151a8e07aa03ac37306722c1470d860709fa01d44e441938306136a097c12f06ca37640c980d0825f33840db81a9025e0ce470d837314ee07540cf8ca906d6244c4eb412f8672386c1018373025e307c1b2839d0d5a337c34781a9035a06dc30e891f13a60174033859b01e60eb421341ed97421382097c3391c36080c18e845f19c206b40db860700ba0dac0978207129a0e7c09c41eb991e019c0f58643107507ae6478b511571056e36b85ff1a1a25ec091801302b505a60688b4c80eb2bec03a8c83035206dc237816900ba368427989cf01fa1aac4da412f866604ba0f4c5a909b9035630184dc819f035406786f4839715c4706831083930f9c0e0c121180e26520dfc11d024626544df41918112324c08e8de482b3041c6a540eb83a6214200ac339002902661f184490322365200ac0d9002901be0898030802b) (ReplayFast.packedGroup 6 0x5860b38a448153180404dc00300ee0dac101832f029e04941f683eb013604b4520409b81360caa001c345000601dc1b5802d02c20dd40be80a9029e080c66f816b0352057c4a78ab50b360eb20b0c00300ee05841b5802d029e0c8409283e115222b1464786b90c36009c5ae8c890111058600180770153080c0b0400380ee029c27e819700060d140544149838e032205ec32f07021b4436c84470179032667a8089027a02f60988d4e81530dd41b5814f07c206340b58cdf0352057c2c78bc900160a1c22686950d1a181432a81c2800701dc1b5814f07d60fb40928203065e029c0c680a9017a0d1400140bd835206b40af8abb198613ca001c077014e06340348bc71936188c30f846f0006192c3028bc502de02f406481db041201dc27e8203032e0cbc01d836b00c633d40448491092e04ec5ed8255096104b6661888c8153018c2488162814f04940bf409d89ca34fc1b5803b1a12021424a86d902f21b1c64686c90a3a134c0f2845d0091023e1a08d251aa901de10184fd013a01dc0c980a7125a023c19f89e902ca280c05489cf035a06fc36c40a9866204b2047c4fd013a01dc0c980a71a4e280c1ba80a913d2023c58289ce811f0d9c04781b702922772047ca0306ce0dd4101808f179d02a6638868317d2323c5ec89ce814f01dc0bb817d06ea05ac0c683450326027427e81f1032e2ae410183471b2635b41d883ab014e02a40d241f197b202720e6c37517660df20bec34516c905de03b8193013a00b45ec817d031a0d144cc899d15a6323c0d6841b03e20c2435c862306a2000c014802b0c96181411b82b316b205bc58c865908e21b6c3608513092612c2047c08f05e905260a48176832701dc0878077013a13f40c98bd9032e07320f6cd2713a107365ec81cd0da21b6469381310246274417a89c10316138c07e8878839b349c4e8818b0da21b6409e8131024621cc07e89c08327027403b84fd03da113c5ec8197031a0d1436c8d27023a048c0c981f9150e073455241f981fa0f94099419388f6329c0c98a3083db063403b809d09fa2f640cb81f10076349c6348c931b2e21cc0c9c0fd14d901de0c98375013a00ec27e8077135a0d140c681ed089a29742ff84e3032e277c4608347147d07b627e8077135a06341a2809d17b2065c28081a5147d064e03b8a5902fb349c04e407782fa027427e8345031a2f640cb8077089206940be834500ee33f434686550d2a18140c983e308920dd427e809d17b2065c0c6803b1b86138c52281c389c600ec36886d91b2e05cc08e813b098e10dc45881918b8a234a03bc4fd013a05f45ec8197031a0d1403b81910386113c6938a61039b0d1c27188c08387027427e817d17b2065c03b8191031a0d140d2c3470076365c45d41919a4e290203bc18d068a31445c4869100ee349c5308d7b09c62bd20bec09d09fa05f469389ae82fb027401d84fd03223652047c149011d04b6096808f86ce139469f84dd0386068c650808f0ccd05961d7834700121a82096c36709ca34fc0e6817d18ba330c240848307362184315409d813a059401684fd13e604b456181a51656323c30f8bc513e61a7470b41a586ea05ae1a28b04825b3424248832b16120d9c0964165813a00b4066816503da027427e80cd034a00b41a2818d02d6113c0fc81ad160a326c1a98027192637fc0448a91023a03f409941f9958a2254005416b82d607c664781ef9796266a0b5c345005a2ad4562836702d6299c6b78d1483db027427e80cd034a07a61ba8394834b00b44e58c8f0c3a1a3c30f8b89124a080c6388d9513ca07a44fa836713f223b41c1833118d637fa04ec02d149213f44d4809d03da292c5108189068a065c0d28a3b069e1404460844f09c6293a0d2c02d13520d1404e8a2103122924499820306ce23b40b58a1501f207bc2718a4f089e0e0c0e7868f004e18dc0d241ef899e134445b887883db00b41ba81ed13be28ea0f6c36707c611241ba84fd005a26a45108189016e0d144cd8197004e1a5434686050caa370c2718a4f02e710ac04280891b2e0474094813b086e015445884e10b9205ca04ec02d149202745be8a4a813b0f8c224837509ca02dc1a2802719fa022404e868c83d3323c30e868f1b2a22544fa40b79c2e0d1405b41dd866233f20b1c47b067e058a0cecc23191d05fe0bf817683270cfc6fb40d78c46192c06b418197ce02ea0b3c02502cd029e193803f09c6118c17480a7021105de27281c303462e4c26e4173892212c20b2c33f08f6329c51881031585057e0db81ad00b901661a482d500b200fc127413581a6348a06ec33d135502be10580d70c9202ba061c4dd010a199c5f94075820a0b642b78aeb0cd60602016c0dd005901be27284dd06d6053c03a80c7099e015420782cf0af60024044404d810a071c666402d80de00b400a804d12da288a026c02d009a25b41b58015135605cc529833d181a0ddc30886851b12026e248806389c2136c271806302ee0b3c601404d863a0dac09a81c70b22076c4f1815f02ee07b2016c4fd002a01344e6802d0136328c55b409b80de0054026809b0c26187422f839d18a6081c0688d0b000d01360d68c4d035a01bc00a804d13ce249c494845f018a0e746298a01040e04e46e0800700da2dfc05d404d835a01bc1b58c0d0c26053c30e83ef0099)))) (q (q (ReplayFast.packedGroup 6 0x62c0d7800517a603da02dcb37159a2cf407380f9016a15c40c5847911c6246402d8874800b001456640f9967a2cdc5668079000b294c23c818b035e1b4c5ac861b000a05745ae81a704ae097c3708a9881ef065c0e288aa81cf02ac58940db832e04e447240d5802a272a066c0151569026608280988193041c04c40c7832e04e442540938362024a05cc1b3017103161f680f6817b2f640ad40bb8686224a054c0030b6d029e0688a4901f2285204ec53b0abe142c1c6838907b5003e00783b2813700fc03ec327007a331c1164063830e001a026c84f1606214a016c88310f20764440400398da000a00dc1051bad000e00184fd005a006c4f88a47009a2b0403e8b2306d606b4016818d0642053c54683ed00c6060c0d081a7038e099c00380d512be138c3118181165101f6001801b09fa01340cb802d148e27c456081ad00d2187c5c48c51160e261c4c2813f005a291c4f88ac1035a01a430f8b8918a22c1c1b386cf0c46192c5f3818d000e041c05d8b2909c601bc0048112809b033400dc00300fa013400d8a3d126e24d4054407d809a026c026888901a2006c001804d00fa225c55b81ad09fa065c09c806d0c462f9c325809d08de1a7c0b8409d8076000c44b8ab70b36031c58b81df022e365c43e85d110e501f6026807d01370dac0a783eb07da0cbc101812c80fb000c00381b7009a222400d84fd13ce25d4541818d013a2adc4af862317ce02ec0b38b16809b13f45ec8197000604e4026801b147a01f451a809b114636ec2718a5700762944529844b014e31a443940a78076365a04dc3670b22349c04d407d8006001c1b38a51007628d450b80ff011233d40018007144604ec098886d10f20b642718a56809b01f41b384fd17b2065c0018139017a01344fd8a35137a03f401d806f09c6280436886d91a4e04f409880a713f902f601d81a9035a057c2358acb001602146c880891a4e29a409e8131159a03f4053c44b10e50136001804d146a349c36c811d1881026e36c84dd00ab04a402a404d946a01f41b3814f07c213f45ec8197000604e4034861b16ba013404d80a709c60d4436886d91a4e0474094813d0262015405e8c3111de2a7445488d50992064205eca99167e03f443985cb10fd029e1b381c7023d026e034862116ea0d9c0a783e1007629a407e80a709c6002c04d8acd08962bac6738085038e051a053c0fd00d218845ba836701362b342c8800b15d6159c0ab409b84060cbc0b2404d86ce053c01d8003000e041c026809b06a21b6463480e710d621a413884c910f9026e0018007020e00ec037404d8006001c034862116ea0cbc101804d09c6002c0ac8165159901360018a69000e041c1b3814f07c200ec6938089023a04cc198804c80fb2f64001801b1622006c00184fd156e06b4034862317ce065c09c803b146a2a0c07e807d150603f401d8ab7035a071c634886880fb000c55b800701762c5c271806f98d221e2026c36700d218845ba8dc901fa35740028b5908de133c43883128037000c27e807d00de029c0cb89ab014e288c0c68305013606a40d5858f000e295c5e481db0b3600ec031804d0112135c00d813b027a058204dc9ab06860742037c4fd00de000c03e809b139a06b409c847b1252249c1b5830503ea2d64198815d0076364c0d086c70291026e493809c80df01f4444847b068601ba03ec00309fa01f44d58a5108f631440c683430cf22d7401d80891a4e04740918cd903d6372450b81a90002052c06f407d89fa000c03e8adf13f501f65ec800308f631443418be9191e22145654077831e212a037c0d11461000e27e802d000601bc4d4892500ee080c04d89cb191e187c30e8b890d1e049463881f713ca0e040628dde80df13f4001806f123a01dc101807d09fa01bc00180770136065c4d1818b019226bc05e89a71112268448e836b040600ec0a783ed07d6330c06389b3089a0f9c1ba837b0d2a1a34302865502e5032625b81e0817b049430089ae80fb0cfc05489a680df01bc198832700ee080c1b58d930d8e053c1f680db06ea032403e84f31ae602f203ec3311ada0c9c101807d175103260378331064e01dc101836b1b261b1c01d80c881b713f4037833100ee000c101833f064e0dac0a78d93024a0fb41f5862513d6330c1d183128137029c03b406f80ee2224001836b040613f4197814f013a04941f083ed07d601bc04d837504062c144e48cc3018e002c2268144813701dc27e8003111204941b5814f07c22d94037c9c10db204746944003813600b4001807701b628ec0c6834512660dac10184fd029e04941f083ed07d6292c0378cc306ea28840cb80c7149e0dec22686950d1a073c3028655004e05ca06dc18d068a314423d8b890d220494525837b149e163c0d48cd881370d1404d40a99602223204dc0a900ee000c10184fd013a036c04d807706d6053c1f583ed04060274197803b0352058c66183ad0d8e103c24a8d39001a11b20b1c1a90b1e13f40cb8429148a018c02680890b3613cc5e484d71b2e006c09d81618a3a0b5a04dc077065e080c1b5814f07da0fac09684fd00ee000c04d80a9040602741b5814f01b6065c1f0803b06ea05840b18a4506f6113434a868d0c0a19540e18dc282c7166c27188c117520bbc432416182c62f9c34a837b02c1058e5168a1f0176) (q (ReplayFast.packedGroup 6 0x80c04c8ac1068e010a04cc9cd067a06ec04c409f8062190c04ec0ab156d022e23b8884807b00c400580050156027401e808b00ba027c06181b9002a288410180a48187080c0dd80c9014b0d94230839d068e223402780c503a621445fe84671852030c0a080a4819306ec00a83751c0e272a04fc375143e382c4e4409d807a307c50f81bb012203aa045c03d01162ada04cc9cd00d2187c5e2813908f232645b6408b98a6027201ec08b00ba00f404c8a24807b00541ba805d037600f455c8ac31c0e169c4e7408b956e288c0dd805d1596041c036861b16ba0f8c2b88643139a0184560803b19261b646448a6880c3188c5eb80f10981014e19e8d18807b15c40644031800a00f404580ab00c22c8406e809f000a00f404580ab00c2037406c8a89022a00c4046805281bb2c541ba8a4309fa2cbc58240c388ba043204fc36d004a053204ecb8309b9022e01e800500c202ac58d8b2101162c5423189ed08920d1442d808d025e290a045cb15002a2c341a58b1b08920dd41f183810d1a195441e808b1b32290a040c55501bd01de04680d9018602140048d9c801f0f7c1ee8387001d018601e812d023e00f606e8c1f013a00f4030807701ba00541fc8a93013e025c42a8031146603cc04040dd80ee0184002803d01ba38a400a8b3506ea005452689f7050e0d143478cdf0c3a06c4033803101e6067a06ec147013b01dc0308005007a0dd400a8b2d116a293203bc077013a025c02c409d80ee018401e834700de28341a2808d10b101de03b8c1f00ee0e74446834708be03dc5fe8467185232f41ef8141084501de2d3807680e300d41948151075601c203bc03d000a0dd404e83810d1a19541a380af00c2001401e837500ed027601e8061000a0dd4224807794b605ac502406180ee018404e4077813a38a403b40db823203b44ec40a7822a2be40d48331061e0dfc58f80dc80ef00f400a8005013a036c0cb807900ee11246ca868f0d4a2f0c32280bf032a27640d780a7016d01de00a89f3011a01da06ecd17182a108a06dc1130139035e04686d0817f182443d81e2813b190c04e40a788f235c204ec03d000a029c04e80be818f11e466b40bf802a293c49e893b068e02fc52e8c45073a223422f8009001a00fc33688f919e230a41ef40bf802a293c1ba84491b2a1a3432a80ae813b00f40538015000a0dd404e816b13f102760da80a7007a00141ba809d11160bd462989c507ce248c2dd409d86ea0272057cd6d1c061b62053c03d000a02bc0cb8463017e00541ba80a706620dfc347861d191e065c524818b113d02be002803d032e02bc05fc39d1aae074c0d7818b115502be1a38463017e06d40cb810f02a622ac0e982ef015d02fe0cb818b1182233c2248345135902be0cb810f02a6230449580438bf6010a04cc5710131029e1ba8015014e00541ba844912020d146cc89a8814f27cc524809d836a381a030c08b00c102061a68c3916920e3c23780ae807b07cc01e406f80460da41a38b491a3614a4040403d807a01bc59c809d007a2d040378b39014e2c9c52a81ad181a185430980f30c3a314c0cf8a9b12be001a053ca55073a314c4468d57153611bc00380d712bd01be52a806f0c862c9c0d68c8513fd01be2d389ff0312065c01d8a5500de03f451a8a9a813b307c4ff4081865e081404040718b020422021c1091ada364c1d58580807b029c3218139032e00141a380430b5a2d2468d8c3b09fe142423380bf0782118c2a483b9013a232c196842f085a00f444d82cf01b5010e3218139032e06bc45581d300860e7462981171aae21e40688a568087190c053804314ae039c0ae8070808704e40cb8347035e22ac0e9826908c60bbc04e88b300860524463803b17fa03840828906808706bc52889fb08a60c9423c86bf0566010c306823705b9029e0f980a6817f2cec03c80070b4615c447140a78c8604e40cb81af1156074c053839d1aae02fa053c643035e029c05fca571402309c59440a78c86065c09c81af1156074c231809d014e291c52880dd02920494460830f118d029e3218197027206bc45581d308c60274002813f119610bc44d80bf018e01fc09180a700dd02fe23182ef0bf6330449389fb024a052446380bf061e119c07c88c0829310041ff8879054e238a09fc197024a030426d83b304562e82059c10716ee02ca00cc4610b260062060c4f91b9902fe1cd8c5905de1604060409d832e04e44674081807635b45fe80e1076a0eec233809d014901861a68c391326008c017898d00ae093c03080bf0101049623c8d6081f30c7c46e407185c61372002c0f900e2001407c8ad90c8607cc4e883451c36289a07cc12501f2049409f811f8316047a092c13f000a04945048345031e00545988197068e2302092c125027e051e04680f6828b16ec5484125800a04fc0cb818b024a0d1c01d88c117fa0d14505892f08c611e446c846705ce32f40844125802a27d41a28124827f190c07c8643025b122423c809110b9049600a8e1b1495047e244819710cd044e1a38b491a362ff4082c467187503e60558b1c81ef065c47b40f583de1b4a073c1b50316340204ec175076a17cc04e814e800b001407340b58b2603d2002c00506ca2cfc02dc025029d001602d8b37159a2cf400280b509ee062c23c88d9041e082c47a4005959a) (ReplayFast.packedGroup 6 0x75425b803b1b7635b45fe8d9305ea0ec41d585bf000a080c26b82e9010a1b6409b8bdb0a9201dc2fb83df0a4a015a015c0f3020636044f940298066006401286cd004700a40008025002a26a401589f30046111c70e81f70069008e01280330032000401881f707021a545f3868f0c8a2f0c00a802b13e6008c06d40318002005401584f113e500ae0008015005601e400a8001004a00cc00c84b713b201ac018402b88922fac4fa4029800201c40148099135900a66dd8071000226bc1ba8025006600642248d950d1e1a345e18655007607540cb81af08f2062c26085671b2e02bc63488cd061e12d2000c0250066006400a809d00ba000451d8d45036a063c7038c9b06ea009c6ff8b0a80030094019801900f61b4c30f8bc50c362d743118bd7036a01740c7834506a2381c07a8325152a012c11b835306aa0dd40cd82b3000200a401584bd0ba21b646938a3508ea04744bc897d150e04cc06f86591a620a043798db680f7027402e8033068a00640128d270102290202ec05d0066006400a8025031e0d1403d81b51c0e326c1a98375004e022408e812b1926051203dc3450066006402e809d002a009403d8081149501ee02e812b08b202740198019002a24c44998345004a075425b807b06fe023c601806b052a097414680cf02a901761a280330032063c04e8025096e0d1c01f8d931ada0eac1d88bfd065e07540cb805d0406007c23182e90db222b445781291b0a075c03b81d3114d027604e80330032035c01281d51a8a0d3c0c784b7032e079a04ec34501ae00cc00c8025096e01ec03c8d62811f02a40c181a081030dd41bf807b8d222f143478645031e06bc063407180e2009202ec1d505e100c6012803300320e0434786a5178602fa012c0250062000c0474031806600540128003161a0174714803080bb000c0198019002a009452681ad00d2187c5e28e071c2e0dd44434031806600540128003161a07cc0018033003200540128a4d165a06b4034861f178a06744438e16804b035c0128003136200cc00c8c8f0c3a1a3c4f68031140a0d946938a0906ea0e04226805b141900c60198025000627b46dd8d9514110096012805d022600c2012c02500bb00c404c807b0006296c01d80330032063c1a281d5032e017452f8375089233f41f180b70d1e1a3400086370caa02246e18a3518d2365c08e801f143621cc21b85bf01fe020203dc031000600cc00c8d27146a01ec04cc0330032075404f407b868a06b40348cdf0c3e0dd45e28099168501766dd8031800600cc00c8047068a00ec04484dd1a4e28d408e85a9163a00c454483e7039900c60ea8047163a113401840338006384405e803300310096046807b02f61b9a00cc0bd00ba272400c89cf06ca005401289ca80bb02f402e8003157a02740cb848908f206340468848813b02f402e8a1f0006373c55e405d80ba38a405e80030032017400a8113158501c625b811280bb02f404e809f000601c400a805c80e301c404fc365004b00ec0a78089004a007c364409d817a006451280031b9e2b5204bc01513c9023e00a89f680df06f45b9404f822e117c0278e230731006605e80191392025c06a8203123e023c0374097803202f404b89a3002a272c0f68375089205a204bc015146a272a037c015139603644da89d1011a01ba00cc0bd003203340f980151442000c02ecdcf158d006605e801900ba025c6c38aba812f023406c806f14c9017600c80bd143e043c6938aba803302f41a3803f1b2635b45fe8dbb0db2035c101832f17b6048c08e83ab07620e9c001809f00ba0064368813d026201dc002844f112101de00f84d70a92366a037c37500ed017602e809d0d1e1abc04b8a2715b202b40378286813f0ff4329409d89be017430e86a500ce289c5078a29089202c204cc00315460d140c68e171a6e07e204bc375089210d2049c1bd0165023e1a38d1b16920da4619816d1c4101de22486e7023a311c17c863b074e1a4c0ee8d6c80df15c40cd40598ac6053a02bc5a510bd00f608381b100da188c3108bd716ea00f2021c5710c4618845eb8b751c1a0d5a01ec1070c12379c0e54033800602aa00fc00309d5006e12b809280330bac172822c801711dc1c98359185500160198031000a002c00c8acf0036181c0118015188a2b1a00dcacf15aa006c00f801500de2b1a00fc9d3159e11241ba808f1579006e00f8acf15aa2af400d8619158d006e22483e30666006c0778a6e8037025c08581350036017200cc0330062002c01e8acf04060054563860700320284052403d800a00c40198acf15aa043c5144035873a16b40538d16806701dc01a401f812e016400f846301a6193c1a68057189200cc63b800e806b027401a800501320dd401e80310016006404f8a25089202d450f834708c60bbc1018042816b02ec4d140199aae006401d80e0813f00c401a80050132043c6e789ce813b02640188071006a001404c803d0062002c04e80b5002a272c0f48ac2806b001404c803d0062002c04f85a7006a02ac50f409f800a00c4005803d013200d4038c015144100d60388c1f0032355c04e803501c101c604f820301860d24177846300e1030e00a8375116a2b0a04fc203013a0bbc231834b00e317ec038409d802a0dd469a8ab4813300c401e800b013e027423182ef1446))) (q (q (ReplayFast.packedGroup 6 0x82005c5bf003e1372003c1ad004500065bc8023003600740008c6d13260714003804300ea002a000c001003621042df801e8003004400d800100ce048c12f80e90c690076001801b0b7e010c008808b013e02d44c980b7003a001c0d480b100222e040e4802a803b004413481010166168c421401b8022006c00e811b0246021a00ec2951701006e03981c519e900465bd80030116006c021809d01ea008c0088025036a072401e801d00f5006e1b28043002216fc00f80548023000c01180110036016c06680c50086314c0da80ad039201c2014c02902521b6202dc01106ca016a00dce290023000c045801b1be60044649401b8036008c001806306da025403d8025008606d404e8995184e047436c80a080c7016c04c4061836a0d4202ac4dd00aa00865c98c028037000c04580e706ca00841ce801b06290146168859480830104031401b869a006a027c4fd00350086010801a8097024400d402f805e006a019c20300950076091801c8047008c001808a804701f4021806d006601bc714802300c2314c0e4804e8067010c0368033009e014401181c900c3008c00181bb010101460f9807c8067010c03680030102024c09180d90046040c51a8033003a001c07580510ae20182051c03b1719025e03e84fd1982006a04ac08b014900f605e803c812702f40774005817a0012047c0bd17f5022e05e80aa810302f4061401f817a007a03ec0bd017d01be05e80ba80db02f4040404f817a013a035c0bd03a500ce05e803280c702f40cb4023817a008a02ec1a9034100a61a3849700fa33c4078401b8036117c00d8063000602ac053836500d6035401480c9036a010c054806d19e6072402e406d80c6000c00d80ab00d9018e00d8095000601ac06a806306ca038a036c39d014d01ae083801b18da075471480ab014d01a6187818480872fac001804280cf034406e404396fa04ac22c84450112300c10180130072068433681d3051a0a5467881548017002c06340318062009201ec0bf0da6188c33484b700ca001c42f8257017201ac0764031807a02740188d27017e06b4034861f178a010a01ec03d00ce01ec1f38031017e02940da806f0b75019e033806b8246040400e800680cf00c405f803d014a1b4c3108b750246019c6f980110111019e0528065011e025c04f83710b620264025c463024602246018aab006e00e413180e51bf900f601e807b0d56001c0808031017e01ec3558007036201b430f8bc5008628d403d4043806202fc27e80a7181a028201ec031017e13f405383e7007a019c311864b0086001c0d8804b04ae06246b381a6809700c401e88a100cd010e018803d00ce186c5ae81c717ca068a01ec0fd01f6027c0038d57003e160a018c031037603d2018c6d716fa0474091809d132a01ea015c25f00ed006e018801b014e000c05580c9199e022c06a401b8036000c064401b80560254049802b0062006c014808d01aa040c5a880f70c361a142318123096e035c06d808918061b6400e8009004e00dc01c8263009601ac00386f519e200f4021854906620e3c64e83d8812700ac018801b0152017404a80290126023406a409387c606d40e0406f980e0482015c01b015200c405180d507c603e40038093089600ac037861b0206035c06d80ff00ba048c08840f98062006c05180d5020602a41f180f900ba03fc30d8b4481ff2d746188c07171d03e612f8b80814703fc1b4826919e9006e0188beb16fa006c02e83e501aa000c0648029036a04ac07c8c028037035400180c9005206d401883f508b600ac60e86230cd2028c00d885e820f333c014400b80160272082c103081903fe42a800681f3095c09040f7815200c401583e3020615ac37740f58006029200dc01b000d03c62a483de816715b42b880b281df13f401440ed81f601ea075c1bd000d0306060831a81cf13f405340638192049c05340018002018a06fc0011b91037600088a281b7000449340d7800224a2003c001000d035600089aa81a7000450b40cd8002295a064c00113fd031e0008b3c818b00045a040c380022b3a05fc001156d02ee0008aca816f000452840b580022ce2059c001167502c60008b36815f000452940ad80022cfa054c00113f9029e00089e6814b000458a40a180022c1a04fc001162102760008b128133000458b4097800225d2047c00112ed02060008acc80f70004541407980022a6a03bc001152d01c60008a9c80bb00044de405780022a32027c00114d101360008b24809700044f8403f8002291a01ac001164500ce0008ac0806300044fd402b80022802014c001139900960008a3c804700045114019800224da00ac5670091000627e80330002005404b803300020054012801901ae269c0da8d2713d600ec64986d90d6a26e200ac01506aa008c6718024802b00cc00c8023002a00940008031005627cc1ce802918a626ec70e8ddf1aae276469d862317ae2f9c32580ec805700cc00c8025004606d40008015006200d422489f5005601b430d8b5d089e27e422d89bb025630145db40359b32008a018c0330032008c01281b500ca075425b834700620d94622839d111a387c00488f90d9a12546148447197a121c1ef84ef09f614ac02781430282074c024804d071500c60148447068e0c9c01f80330032008c01280650002) (ReplayFast.packedGroup 4 0x176c00783dd00d20f62007c137019d002e0088043015e02dc1f1801900761b646cb8c93023a04a403380d3188e2d741a3809b0d462ff42a4802910e20122004c203003234344bd80850026118c678808e800f00440018007001202d400586d9006a378c017804b0105002e008804301620474091899500ed0026000804f05a6010c0018005003e002c1018009018e378c026803b002a324c06f40098002013c08180430006001400f846305a6002c101806507c6005400485390a92176c15c84e10306007401b803900fe1264028805d0a0e0ecc44e80cb052a01aa004c00105a6010c0018005003e002c101804f07c600540108b510c3e2f1423185f7003a14ec2dc80090026009c01c8cf11826003a010c00116a218845ba81030086000c002801f0ace17942eb896f071e1384000804f16a2187c5e280430006001400f8463003a0024013803700722e8424c83190a0e0cc41d98d7f008900765a8861b16ba000c0448c93023a311c03c8de300ad0056231803b065e0d1c5fe8029071e038400a810480170044001808b00ca010c04a809f013a00c404b83e3071e028408284630076038400a80a28003000402580410015006e00880f30332019a005c001001604ec00880010016008c2df808d0262048c033801f0059002e2df800b0086)) (q (ReplayFast.packedGroup 2 0x63c00481a30342005c009800d18d20b9c005801b10d9002e0088d5b06be00cc02c897101820fea004c0070046063c0d4806b03be0bbc32686ed0011001e00382d300060026000804301160014101801f0c7a006405780250012012c005803f067a0ddc02f861108c61a146c4805309220e9c27085b90b66) (ReplayFast.packedGroup 1 0x4300060004002804f0012001c0458023008e18f4030802480130004003863d009e001400f80230082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24147 : (runProg 6 (evenMask 217) (s24147,get4 s24147 0) p24147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h71 h74 h80 h82 h85 h104 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s24147 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4608 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6862 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2342,Z3321⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u87 87),(R (R Z5111 u56 56) u87 87),(R (R u71 (R Z347 u69 69) 71) u87 87),(R (R u71 (R Z347 u69 69) 71) u87 87)⟩,⟨Z1516,Z7353,Z1516,Z1516⟩,Z2573,Z3639⟩,⟨⟨(R u10 Z688 10),(R Z5770 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7724,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2937 121),(R Z3976 u8 8)⟩,⟨⟨(R u91 Z971 91),Z6558,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3188,(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1383 91),Z6973,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2377,Z3376⟩,⟨⟨(R Z455 u74 74),Z5221,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1543,Z7385,Z1543,Z1543⟩,(R u52 Z2655 52),Z3724⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z5986,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1787,Z7767,Z1787,Z1787⟩,(R u121 Z2976 121),Z4052⟩,⟨⟨(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),Z6715,(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117)⟩,(R u108 Z2157 108),Z3207,(R Z4384 u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z4764 u8 8) u56 56),Z141,Z141⟩,⟨(R u91 Z1421 91),Z6996,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2430 u103 103),Z3456⟩,⟨⟨(R u91 Z554 91),(R Z5378 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1571 27),(R Z7652 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2779 u38 38) u56 56),Z3792⟩,⟨⟨(R u80 Z814 80),Z6252,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1831,(R Z7816 u104 104),Z1831,Z1831⟩,Z3052,(R Z4136 u87 87)⟩,⟨⟨(R u85 Z1124 85),Z6774,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2258 108),Z3265,Z4468⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5020,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1482 85),Z7030,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u80 Z2477 80),Z3595⟩,⟨⟨Z645,(R Z5412 u56 56),Z645,Z645⟩,⟨(R Z1631 u16 16),Z7691,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u119 (R (R (R Z2858 u87 87) u103 103) u117 117) 119),Z3861⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6502 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1898 101),(R u121 Z3144 121),Z4220⟩,⟨⟨Z1238,Z6836,Z1238,Z1238⟩,Z2276,Z3299,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4624,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1307,Z6875,Z1307,Z1307⟩,(R Z2351 u38 38),Z3331⟩,⟨⟨(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),Z5156,(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103)⟩,⟨Z1526,Z7359,Z1526,Z1526⟩,(R (R Z2590 u82 82) u116 116),Z3645⟩,⟨⟨(R Z695 u16 16),Z5776,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1734 u2 2) u38 38),Z7735,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,(R u121 Z2943 121),(R Z4000 u8 8)⟩,⟨⟨(R u18 Z1001 18),Z6578,(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u121 Z2096 121),Z3195,Z4320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4700,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1389 91),Z6979,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2381,Z3415⟩,⟨⟨(R u10 Z478 10),Z5320,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1548,Z7634,Z1548,Z1548⟩,(R u52 Z2662 52),Z3746⟩,⟨⟨(R u80 (R u71 Z758 71) 80),(R Z6000 u104 104),(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R Z1813 u103 103),(R Z7775 u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2980 121),Z4084⟩,⟨⟨Z1095,Z6722,Z1095,Z1095⟩,(R Z2193 u44 44),Z3211,(R Z4416 u87 87)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4793 u8 8),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u91 Z1425 91),Z7003,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2437,Z3493⟩,⟨⟨Z565,Z5388,Z565,Z565⟩,⟨(R u91 Z1586 91),Z7659,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2794,Z3811⟩,⟨⟨(R u80 Z819 80),Z6449,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1848,(R u108 Z3097 108),Z4156⟩,⟨⟨(R u85 Z1131 85),Z6819,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2262 108),Z3271,Z4484⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z5073,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1500,(R Z7335 u104 104),Z1500,Z1500⟩,(R u121 Z2523 121),Z3603⟩,⟨⟨(R Z665 u69 69),Z5417,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u80 Z1642 80),(R Z7697 u104 104),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2900,Z3868⟩,⟨⟨(R u18 Z896 18),Z6522,(R u18 Z896 18),(R u18 Z896 18)⟩,(R u101 Z1938 101),Z3160,Z4236⟩,⟨⟨Z1243,Z6842,Z1243,Z1243⟩,(R u101 Z2304 101),Z3304,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1356 u74 74),Z6921,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2362,Z3351⟩,⟨⟨(R u80 (R u71 Z384 71) 80),(R Z5174 u56 56),(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,⟨Z1532,Z7365,Z1532,Z1532⟩,Z2594,Z3691⟩,⟨⟨Z705,Z5788,Z705,Z705⟩,⟨Z1756,(R Z7742 u104 104),Z1756,Z1756⟩,(R u57 Z2949 57),(R Z4016 u8 8)⟩,⟨⟨Z1021,(R Z6617 u104 104),Z1021,Z1021⟩,(R u10 Z2126 10),Z3199,Z4348⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4716 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1397 27),(R Z6984 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2392,Z3434⟩,⟨⟨Z512,Z5366,Z512,Z512⟩,⟨(R u27 Z1554 27),Z7640,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R u52 Z2672 52) u56 56),Z3754⟩,⟨⟨(R u80 Z805 80),Z6066,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1818,Z7788,Z1818,Z1818⟩,(R u57 (R u27 Z3003 27) 57),Z4100⟩,⟨⟨Z1109,Z6728,Z1109,Z1109⟩,(R u108 Z2205 108),(R Z3236 u55 55),Z4432⟩⟩,⟨⟨⟨Z186,(R (R Z4809 u8 8) u56 56),Z186,Z186⟩,⟨(R u91 Z1429 91),(R Z7010 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2458 u16 16) u44 44),Z3550⟩,⟨⟨(R u80 Z608 80),Z5400,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1603 u87 87),(R Z7666 u104 104),(R Z1603 u87 87),(R Z1603 u87 87)⟩,(R Z2802 u117 117),Z3823⟩,⟨⟨(R u80 Z824 80),Z6473,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u37 Z1878 37),(R u57 Z3110 57),(R Z4176 u56 56)⟩,⟨⟨Z1141,Z6824,Z1141,Z1141⟩,(R u108 Z2267 108),Z3280,Z4512⟩⟩,⟨⟨⟨Z289,Z5079,Z289,Z289⟩,⟨Z1504,Z7342,Z1504,Z1504⟩,(R u52 (R u18 Z2545 18) 52),Z3615⟩,⟨⟨(R Z670 u69 69),Z5602,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u80 Z1649 80),Z7704,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u57 Z2929 57),Z3876⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z6534,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,(R Z1957 u104 104),Z3178,Z4264⟩,⟨⟨Z1247,(R Z6848 u104 104),Z1247,Z1247⟩,(R u101 Z2313 101),Z3310,(R Z4576 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1372 27),Z6926,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2371,Z3359⟩,⟨⟨(R u80 Z393 80),Z5184,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1536,(R Z7372 u104 104),Z1536,Z1536⟩,(R Z2644 u116 116),Z3707⟩,⟨⟨Z717,(R Z5858 u56 56),Z717,Z717⟩,⟨Z1762,Z7754,Z1762,Z1762⟩,(R u57 Z2953 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R Z1040 u116 116),Z6653,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2144 108),Z3203,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4732,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z1401 27),Z6991,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2418,Z3445⟩,⟨⟨(R u27 Z524 27),Z5373,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1564 27),Z7646,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2771,Z3760⟩,⟨⟨(R u80 Z809 80),Z6082,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u52 Z1824 52),(R Z7805 u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 (R u91 Z3029 91) 121),Z4116⟩,⟨⟨(R u18 Z1113 18),Z6769,(R u18 Z1113 18),(R u18 Z1113 18)⟩,(R u108 Z2252 108),(R u119 Z3246 119),Z4452⟩⟩,⟨⟨⟨Z190,(R (R Z4864 u8 8) u56 56),Z190,Z190⟩,⟨(R Z1469 u21 21),Z7022,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u108 (R u80 Z2468 80) 108),Z3579⟩,⟨⟨Z640,(R Z5404 u56 56),Z640,Z640⟩,⟨Z1621,Z7679,Z1621,Z1621⟩,(R u119 (R (R Z2853 u103 103) u117 117) 119),Z3854⟩,⟨⟨(R u80 Z828 80),Z6491,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u37 Z1885 37),(R u121 Z3132 121),(R Z4200 u87 87)⟩,⟨⟨Z1206,Z6830,Z1206,Z1206⟩,(R u108 Z2272 108),Z3293,Z4528⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5084 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1512,Z7347,Z1512,Z1512⟩,(R u52 (R u18 Z2554 18) 52),Z3632⟩,⟨⟨(R u10 Z678 10),Z5662,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7711 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2933 121),Z3882⟩,⟨⟨(R u27 Z951 27),Z6549,(R u27 Z951 27),(R u27 Z951 27)⟩,Z2016,Z3182,Z4284⟩,⟨⟨(R Z1252 u87 87),Z6855,(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u101 Z2322 101),Z3314,Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4612,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6869,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2345,Z3322⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R Z5144 u56 56),(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1518,(R Z7354 u104 104),Z1518,Z1518⟩,Z2584,Z3641⟩,⟨⟨(R u10 Z689 10),Z5773,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7726,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2939 121),(R Z3980 u8 8)⟩,⟨⟨(R u91 Z977 91),Z6560,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3192,Z4304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1384 91),(R Z6974 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2378,Z3378⟩,⟨⟨(R u10 Z471 10),Z5276,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1544,Z7389,Z1544,Z1544⟩,(R u52 Z2656 52),Z3742⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5988,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1788,(R Z7770 u104 104),Z1788,Z1788⟩,(R u121 Z2977 121),Z4060⟩,⟨⟨(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),Z6719,(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117)⟩,Z2160,Z3208,(R Z4388 u87 87)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z4766 u8 8),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z1422 91),Z6998,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2432 u103 103),Z3463⟩,⟨⟨(R u91 Z555 91),Z5379,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1572 27),Z7654,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2790,Z3799⟩,⟨⟨(R u80 Z815 80),Z6254,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u52 Z1834 52),Z7834,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z3075 u44 44),Z4140⟩,⟨⟨(R u85 Z1125 85),Z6776,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 Z2259 108),Z3267,Z4472⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5065,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1487 85),Z7332,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u108 (R u80 Z2480 80) 108),Z3596⟩,⟨⟨Z647,(R Z5413 u56 56),Z647,Z647⟩,⟨(R Z1632 u16 16),Z7692,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u119 Z2887 119),Z3863⟩,⟨⟨(R u18 Z887 18),(R Z6504 u104 104),(R u18 Z887 18),(R u18 Z887 18)⟩,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R u121 Z3150 121),Z4224⟩,⟨⟨Z1240,Z6838,Z1240,Z1240⟩,(R u37 Z2278 37),Z3300,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4636 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 (R u10 Z1324 10) 18),Z6877,(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,(R Z2353 u38 38),Z3337⟩,⟨⟨(R u71 Z380 71),(R Z5161 u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1527,Z7361,Z1527,Z1527⟩,(R (R Z2591 u82 82) u116 116),Z3661⟩,⟨⟨(R u80 Z699 80),(R Z5779 u56 56),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R (R Z1735 u2 2) u38 38),Z7736,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,(R u121 Z2945 121),(R Z4004 u8 8)⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z6580,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,(R u121 Z2100 121),Z3196,Z4328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4704,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1390 91),Z6981,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2382,Z3417⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z5323 u56 56),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1549,(R Z7635 u104 104),Z1549,Z1549⟩,(R u52 Z2663 52),Z3749⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z6006,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R Z1814 u103 103),Z7782,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2981 121),Z4088⟩,⟨⟨(R u18 Z1106 18),(R Z6723 u104 104),(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R u108 Z2198 108),(R Z3232 u55 55),(R Z4420 u87 87)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z4795 u8 8) u56 56),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u91 Z1426 91),Z7004,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2438,Z3495⟩,⟨⟨(R u10 Z579 10),(R Z5393 u56 56),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1591 91),(R Z7661 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2795,Z3813⟩,⟨⟨(R u80 Z820 80),Z6451,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u108 Z1853 108),(R Z3100 u116 116),Z4160⟩,⟨⟨Z1135,Z6820,Z1135,Z1135⟩,(R u108 Z2263 108),Z3274,Z4488⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5076,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1501,Z7337,Z1501,Z1501⟩,(R u121 Z2529 121),Z3604⟩,⟨⟨(R Z666 u69 69),Z5481,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u80 Z1644 80),Z7699,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R Z2911 u104 104) u116 116),Z3873⟩,⟨⟨(R u18 Z898 18),Z6524,(R u18 Z898 18),(R u18 Z898 18)⟩,(R u101 Z1939 101),Z3172,Z4244⟩,⟨⟨Z1244,Z6843,Z1244,Z1244⟩,(R u101 Z2307 101),Z3305,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1357 u74 74) u82 82),Z6922,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2365,Z3352⟩,⟨⟨(R u71 Z385 71),Z5177,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1533,Z7367,Z1533,Z1533⟩,(R Z2620 u55 55),Z3692⟩,⟨⟨(R u80 Z711 80),Z5851,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1759,(R Z7743 u104 104),Z1759,Z1759⟩,(R u57 Z2950 57),(R Z4024 u8 8)⟩,⟨⟨Z1032,(R Z6619 u104 104),Z1032,Z1032⟩,(R u10 Z2135 10),Z3200,Z4352⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4720 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1398 27),Z6986,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2401,Z3437⟩,⟨⟨(R u27 Z518 27),(R Z5369 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1558 27),Z7642,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u52 Z2673 52) u56 56),Z3756⟩,⟨⟨(R u80 Z806 80),Z6068,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1819,Z7790,Z1819,Z1819⟩,(R u57 (R u27 Z3012 27) 57),Z4104⟩,⟨⟨Z1110,Z6730,Z1110,Z1110⟩,Z2222,(R u119 Z3239 119),Z4436⟩⟩,⟨⟨⟨Z187,(R Z4811 u8 8),Z187,Z187⟩,⟨(R u91 Z1430 91),(R Z7011 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2461 u16 16) u44 44),Z3572⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5401,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1606,Z7673,Z1606,Z1606⟩,(R Z2803 u117 117),Z3830⟩,⟨⟨(R u80 Z825 80),Z6474,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u37 Z1879 37),(R u57 Z3112 57),Z4180⟩,⟨⟨(R Z1147 u82 82),Z6826,(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u108 Z2268 108),Z3283,Z4516⟩⟩,⟨⟨⟨Z293,Z5081,Z293,Z293⟩,⟨Z1507,Z7343,Z1507,Z1507⟩,(R u18 Z2548 18),Z3616⟩,⟨⟨Z671,Z5616,Z671,Z671⟩,⟨(R u80 Z1651 80),(R Z7706 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u121 Z2930 121),Z3879⟩,⟨⟨(R u18 (R Z909 u2 2) 18),Z6536,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,(R u37 Z1959 37),Z3179,Z4272⟩,⟨⟨(R Z1248 u87 87),Z6850,(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u101 Z2316 101),Z3311,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1377 27),Z6929,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2372,Z3372⟩,⟨⟨(R u80 Z396 80),(R Z5204 u56 56),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1537,(R Z7374 u104 104),Z1537,Z1537⟩,(R u52 Z2649 52),Z3716⟩,⟨⟨(R Z722 u74 74),(R Z5863 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1763,Z7756,Z1763,Z1763⟩,(R u121 Z2973 121),(R Z4040 u8 8)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z6654,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u108 Z2145 108),Z3204,(R Z4372 u87 87)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4741 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z1402 27),Z6992,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2424,Z3446⟩,⟨⟨(R u27 Z531 27),Z5375,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1565 27),Z7647,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2774 u38 38) u56 56),Z3762⟩,⟨⟨(R u80 Z811 80),Z6098,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1825,(R Z7807 u104 104),Z1825,Z1825⟩,(R u121 (R u91 Z3038 91) 121),Z4120⟩,⟨⟨(R u18 Z1114 18),Z6770,(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R u108 Z2253 108),(R u119 Z3257 119),(R Z4456 u56 56)⟩⟩,⟨⟨⟨Z191,(R (R Z4885 u8 8) u56 56),Z191,Z191⟩,⟨Z1470,Z7024,Z1470,Z1470⟩,(R u80 Z2471 80),Z3589⟩,⟨⟨Z642,Z5405,Z642,Z642⟩,⟨Z1628,Z7681,Z1628,Z1628⟩,(R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119),Z3858⟩,⟨⟨(R u80 Z829 80),Z6492,(R u80 Z829 80),(R u80 Z829 80)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3137 121),Z4204⟩,⟨⟨Z1212,(R Z6831 u104 104),Z1212,Z1212⟩,(R u108 Z2273 108),Z3295,Z4532⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5085,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1513,Z7348,Z1513,Z1513⟩,(R u52 (R u18 Z2557 18) 52),Z3633⟩,⟨⟨Z679,Z5716,Z679,Z679⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7718,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2934 121),Z3883⟩,⟨⟨(R u27 Z954 27),Z6550,(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2032 u38 38) u56 56),Z3184,Z4288⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6857 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2325,Z3315,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6871,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2348,Z3326⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),Z5151,(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103)⟩,⟨Z1520,Z7356,Z1520,Z1520⟩,(R Z2588 u116 116),Z3642⟩,⟨⟨(R u10 Z690 10),Z5774,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1712,Z7731,Z1712,Z1712⟩,(R u121 Z2941 121),(R Z3984 u8 8)⟩,⟨⟨Z989,(R Z6570 u104 104),Z989,Z989⟩,(R u57 Z2067 57),Z3193,Z4308⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4692,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u91 Z1387 91),Z6976,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2379,Z3380⟩,⟨⟨(R u10 Z472 10),Z5314,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1545,Z7391,Z1545,Z1545⟩,(R u52 Z2657 52),Z3743⟩,⟨⟨(R u80 Z754 80),Z5996,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1799,(R Z7771 u104 104),Z1799,Z1799⟩,(R u121 Z2978 121),Z4072⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6720,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R Z2168 u74 74),Z3209,(R Z4396 u87 87)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R Z4789 u8 8),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u91 Z1423 91),Z7000,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2433 u103 103),Z3489⟩,⟨⟨(R u91 Z557 91),Z5383,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1580 91),Z7655,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2792,Z3806⟩,⟨⟨(R u80 Z817 80),(R Z6262 u104 104),(R u80 Z817 80),(R u80 Z817 80)⟩,(R u52 Z1837 52),(R u108 Z3090 108),Z4148⟩,⟨⟨(R u85 Z1129 85),Z6778,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u108 Z2260 108),Z3268,Z4476⟩⟩,⟨⟨⟨Z247,Z5066,Z247,Z247⟩,⟨(R u85 Z1488 85),Z7333,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u57 Z2493 57),Z3599⟩,⟨⟨Z654,(R Z5414 u56 56),Z654,Z654⟩,⟨(R u80 Z1635 80),Z7694,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u119 Z2889 119),Z3864⟩,⟨⟨(R u18 Z888 18),Z6514,(R u18 Z888 18),(R u18 Z888 18)⟩,(R u101 Z1936 101),(R Z3155 u117 117),Z4228⟩,⟨⟨Z1241,Z6839,Z1241,Z1241⟩,(R u37 Z2285 37),Z3301,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4640,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1354 u74 74) u82 82),Z6882,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R Z2354 u38 38),Z3339⟩,⟨⟨(R u80 (R u71 Z381 71) 80),Z5165,(R u80 (R u71 Z381 71) 80),(R u80 (R u71 Z381 71) 80)⟩,⟨Z1528,(R Z7362 u104 104),Z1528,Z1528⟩,(R Z2592 u82 82),Z3689⟩,⟨⟨(R u80 Z700 80),Z5780,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R (R Z1737 u2 2) u38 38),Z7738,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u57 Z2947 57),(R Z4008 u8 8)⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z6598,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,(R u121 Z2102 121),Z3197,Z4332⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1393 91),Z6982,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2388,Z3432⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z5330 u87 87),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1551,Z7637,Z1551,Z1551⟩,(R u52 Z2667 52),Z3750⟩,⟨⟨(R u71 Z765 71),Z6008,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1815,Z7784,Z1815,Z1815⟩,(R u121 Z2982 121),Z4092⟩,⟨⟨(R u18 Z1107 18),Z6725,(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u108 Z2201 108),(R Z3233 u55 55),Z4424⟩⟩,⟨⟨⟨Z184,(R Z4800 u8 8),Z184,Z184⟩,⟨(R u91 Z1427 91),Z7006,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2443,Z3546⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5397,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1592 91),(R Z7662 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2797,Z3814⟩,⟨⟨(R u80 Z822 80),Z6456,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u108 Z1859 108),Z3105,Z4164⟩,⟨⟨Z1136,(R Z6821 u104 104),Z1136,Z1136⟩,(R u108 Z2265 108),Z3276,Z4492⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z5077,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1502,Z7338,Z1502,Z1502⟩,(R Z2537 u117 117),Z3613⟩,⟨⟨(R Z668 u69 69),Z5487,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u80 Z1646 80),Z7700,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u57 Z2915 57),Z3874⟩,⟨⟨(R u18 Z901 18),Z6530,(R u18 Z901 18),(R u18 Z901 18)⟩,(R u101 Z1940 101),Z3173,Z4248⟩,⟨⟨Z1245,Z6845,Z1245,Z1245⟩,(R u101 Z2310 101),Z3307,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4660 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1358 u74 74) u82 82),Z6923,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,Z2367,Z3353⟩,⟨⟨(R u80 (R u71 Z387 71) 80),Z5178,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,⟨Z1534,Z7369,Z1534,Z1534⟩,(R u119 Z2632 119),Z3694⟩,⟨⟨(R u80 Z712 80),Z5854,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1760,(R Z7745 u104 104),Z1760,Z1760⟩,(R u57 Z2951 57),(R Z4028 u8 8)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6625 u104 104),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u10 Z2137 10),Z3201,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1399 27),Z6987,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2404,Z3441⟩,⟨⟨(R u27 Z520 27),Z5370,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1559 27),Z7643,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2722 u21 21) u55 55),Z3757⟩,⟨⟨(R u80 Z807 80),(R Z6070 u104 104),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u52 Z1821 52),Z7795,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4108 u56 56)⟩,⟨⟨Z1111,Z6767,Z1111,Z1111⟩,(R u108 Z2250 108),Z3240,Z4444⟩⟩,⟨⟨⟨Z188,(R Z4828 u8 8),Z188,Z188⟩,⟨Z1446,(R Z7013 u104 104),Z1446,Z1446⟩,Z2464,Z3574⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5402,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1608,Z7675,Z1608,Z1608⟩,(R Z2804 u117 117),Z3833⟩,⟨⟨(R u80 Z826 80),Z6489,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u37 Z1880 37),(R u57 Z3118 57),Z4184⟩,⟨⟨Z1201,Z6828,Z1201,Z1201⟩,(R u108 Z2269 108),Z3291,Z4520⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5082,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1510,Z7344,Z1510,Z1510⟩,(R u52 Z2552 52),Z3619⟩,⟨⟨(R u10 Z676 10),(R Z5639 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u80 Z1652 80),(R Z7707 u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u121 Z2931 121),Z3880⟩,⟨⟨Z936,(R Z6538 u104 104),Z936,Z936⟩,(R u37 Z1960 37),Z3180,Z4276⟩,⟨⟨(R Z1250 u87 87),Z6851,(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u101 Z2317 101),Z3312,Z4584⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4676,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1378 91),Z6971,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2374,Z3373⟩,⟨⟨Z406,Z5214,Z406,Z406⟩,⟨Z1540,(R Z7376 u104 104),Z1540,Z1540⟩,(R u52 Z2650 52),Z3719⟩,⟨⟨Z724,Z5956,Z724,Z724⟩,⟨Z1765,Z7760,Z1765,Z1765⟩,(R u121 Z2974 121),(R Z4044 u8 8)⟩,⟨⟨(R u85 Z1073 85),Z6655,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u108 Z2154 108),Z3205,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4752 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1403 27),(R Z6993 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2427,Z3447⟩,⟨⟨(R u91 Z548 91),Z5376,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1566 27),Z7649,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2776 u38 38) u56 56),Z3763⟩,⟨⟨(R u80 Z812 80),Z6100,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u52 Z1828 52),(R Z7809 u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 (R u91 Z3040 91) 121),Z4124⟩,⟨⟨Z1115,(R Z6771 u104 104),Z1115,Z1115⟩,(R u108 Z2255 108),Z3260,Z4460⟩⟩,⟨⟨⟨Z192,(R (R Z4890 u8 8) u56 56),Z192,Z192⟩,⟨(R u85 Z1475 85),Z7026,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u108 Z2473 108),Z3591⟩,⟨⟨Z643,(R Z5408 u56 56),Z643,Z643⟩,⟨(R Z1629 u16 16),Z7688,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119),Z3859⟩,⟨⟨Z830,Z6498,Z830,Z830⟩,(R u101 Z1890 101),(R u121 Z3138 121),Z4212⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z6833,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u108 Z2274 108),Z3297,Z4536⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5086,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1514,Z7350,Z1514,Z1514⟩,(R u18 Z2560 18),Z3635⟩,⟨⟨Z680,Z5760,Z680,Z680⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7720,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2935 121),Z3885⟩,⟨⟨(R u91 Z964 91),Z6551,(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z2033 u8 8) u38 38),Z3186,Z4292⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6858 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2329,Z3316,Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4620,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6873,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2350 u38 38),Z3327⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R Z5153 u56 56),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103)⟩,⟨Z1524,Z7357,Z1524,Z1524⟩,(R (R Z2589 u82 82) u116 116),Z3644⟩,⟨⟨Z691,(R Z5775 u56 56),Z691,Z691⟩,⟨Z1726,(R Z7733 u104 104),Z1726,Z1726⟩,(R u121 Z2942 121),(R (R Z3996 u8 8) u87 87)⟩,⟨⟨Z995,(R Z6572 u104 104),Z995,Z995⟩,(R u121 Z2093 121),Z3194,Z4312⟩⟩,⟨⟨⟨Z88,(R Z4696 u56 56),Z88,Z88⟩,⟨(R u91 Z1388 91),Z6977,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2380,Z3413⟩,⟨⟨(R u10 Z475 10),Z5317,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1546,Z7633,Z1546,Z1546⟩,(R u52 Z2661 52),Z3745⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R Z5998 u104 104),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R Z1812 u103 103),(R Z7773 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u121 Z2979 121),Z4080⟩,⟨⟨(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),Z6721,(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117)⟩,Z2170,Z3210,(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4792 u8 8),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z1424 91),(R Z7001 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2435,Z3491⟩,⟨⟨(R u91 Z558 91),(R Z5386 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1585 91),Z7657,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2793,Z3810⟩,⟨⟨(R u80 Z818 80),(R Z6264 u104 104),(R u80 Z818 80),(R u80 Z818 80)⟩,(R u108 Z1846 108),(R u108 Z3094 108),Z4152⟩,⟨⟨(R u85 Z1130 85),Z6818,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u108 Z2261 108),Z3270,Z4480⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z5072,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1496,Z7334,Z1496,Z1496⟩,(R u121 Z2516 121),Z3602⟩,⟨⟨Z660,Z5415,Z660,Z660⟩,⟨(R u80 Z1640 80),Z7696,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u119 Z2894 119),Z3866⟩,⟨⟨(R u18 Z894 18),Z6516,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u101 Z1937 101),Z3158,Z4232⟩,⟨⟨Z1242,(R Z6840 u104 104),Z1242,Z1242⟩,(R u37 Z2291 37),Z3303,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4648,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1355 u82 82),Z6920,(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2361,Z3341⟩,⟨⟨(R u71 Z382 71),Z5171,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1529,Z7364,Z1529,Z1529⟩,(R (R Z2593 u82 82) u116 116),Z3690⟩,⟨⟨(R u80 Z701 80),(R Z5783 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1752,Z7740,Z1752,Z1752⟩,(R u57 Z2948 57),(R Z4012 u8 8)⟩,⟨⟨(R u52 Z1008 52),Z6600,(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z2117,Z3198,Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4712 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z1395 27),Z6983,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2389,Z3433⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z5363,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1552,Z7638,Z1552,Z1552⟩,(R (R u52 Z2670 52) u56 56),Z3752⟩,⟨⟨(R u80 Z804 80),Z6010,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1817 u103 103),Z7786,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2998,Z4096⟩,⟨⟨(R u18 Z1108 18),Z6726,(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R u108 Z2203 108),Z3234,Z4428⟩⟩,⟨⟨⟨Z185,(R Z4802 u8 8),Z185,Z185⟩,⟨(R u91 Z1428 91),Z7008,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2449,Z3547⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z5399 u56 56),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1598 91),(R Z7664 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2800 u117 117),Z3816⟩,⟨⟨(R u80 Z823 80),Z6460,(R u80 Z823 80),(R u80 Z823 80)⟩,(R (R Z1867 u104 104) u116 116),(R u57 Z3106 57),Z4168⟩,⟨⟨Z1137,Z6823,Z1137,Z1137⟩,(R u108 Z2266 108),Z3277,Z4504⟩⟩,⟨⟨⟨Z287,Z5078,Z287,Z287⟩,⟨Z1503,Z7340,Z1503,Z1503⟩,Z2541,Z3614⟩,⟨⟨(R Z669 u69 69),Z5493,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u80 Z1648 80),Z7702,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u57 Z2917 57),Z3875⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z6532,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,(R u101 Z1941 101),Z3174,Z4252⟩,⟨⟨Z1246,Z6847,Z1246,Z1246⟩,(R u101 Z2311 101),Z3308,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4664,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1363 27),(R Z6924 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2368,Z3357⟩,⟨⟨(R u80 Z390 80),Z5180,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1535,(R Z7371 u104 104),Z1535,Z1535⟩,(R u119 Z2639 119),Z3696⟩,⟨⟨(R u80 Z713 80),(R Z5857 u56 56),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1761,(R Z7747 u104 104),Z1761,Z1761⟩,(R u57 Z2952 57),(R Z4032 u8 8)⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R Z6627 u104 104),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R Z2138 u44 44),Z3202,Z4360⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4728,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z1400 27),Z6989,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2406,Z3443⟩,⟨⟨(R u27 Z522 27),Z5372,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1560 27),(R Z7644 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2753,Z3758⟩,⟨⟨(R u80 Z808 80),(R Z6072 u104 104),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1822,(R Z7803 u104 104),Z1822,Z1822⟩,(R u57 (R u27 Z3015 27) 57),Z4112⟩,⟨⟨(R u18 Z1112 18),Z6768,(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u108 Z2251 108),(R u119 Z3245 119),Z4448⟩⟩,⟨⟨⟨Z189,(R Z4862 u8 8),Z189,Z189⟩,⟨Z1447,(R Z7015 u104 104),Z1447,Z1447⟩,(R u80 Z2465 80),Z3575⟩,⟨⟨Z621,Z5403,Z621,Z621⟩,⟨Z1617,Z7677,Z1617,Z1617⟩,(R u119 Z2837 119),Z3839⟩,⟨⟨(R u80 Z827 80),Z6490,(R u80 Z827 80),(R u80 Z827 80)⟩,(R u37 Z1881 37),(R u57 Z3123 57),Z4188⟩,⟨⟨Z1203,Z6829,Z1203,Z1203⟩,(R u108 Z2270 108),Z3292,Z4524⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5083,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1511,(R Z7345 u104 104),Z1511,Z1511⟩,(R u52 Z2553 52),Z3620⟩,⟨⟨(R u10 Z677 10),(R Z5648 u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1654,(R Z7709 u104 104),Z1654,Z1654⟩,(R u121 Z2932 121),Z3881⟩,⟨⟨(R u27 Z941 27),(R Z6540 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1969 37),Z3181,Z4280⟩,⟨⟨(R Z1251 u87 87),Z6853,(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u101 Z2320 101),Z3313,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4680 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1380 91),Z6972,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2376,Z3375⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5215,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1541,Z7383,Z1541,Z1541⟩,(R u52 Z2651 52),Z3722⟩,⟨⟨Z737,Z5984,Z737,Z737⟩,⟨Z1773,Z7762,Z1773,Z1773⟩,(R u121 Z2975 121),(R Z4048 u8 8)⟩,⟨⟨(R (R u85 (R Z1089 u69 69) 85) u87 87),Z6678,(R (R u85 (R Z1089 u69 69) 85) u87 87),(R (R u85 (R Z1089 u69 69) 85) u87 87)⟩,(R u108 Z2155 108),Z3206,(R Z4380 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4758 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1404 27),Z6995,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2429 u103 103),Z3449⟩,⟨⟨(R u91 Z550 91),Z5377,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1570 27),Z7651,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2777 u38 38) u56 56),Z3764⟩,⟨⟨(R u80 Z813 80),Z6250,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u52 Z1830 52),(R Z7811 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 (R u91 Z3041 91) 121),Z4128⟩,⟨⟨(R u85 Z1123 85),Z6773,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u108 Z2257 108),Z3264,Z4464⟩⟩,⟨⟨⟨Z193,(R (R Z4899 u8 8) u56 56),Z193,Z193⟩,⟨(R u85 Z1481 85),Z7028,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u108 (R u80 Z2474 80) 108),Z3593⟩,⟨⟨Z644,Z5409,Z644,Z644⟩,⟨(R Z1630 u16 16),(R Z7689 u104 104),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u119 (R (R Z2857 u87 87) u103 103) 119),Z3860⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6500,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1891 101),(R u121 Z3143 121),Z4216⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z6834,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u108 Z2275 108),Z3298,(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5087,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1515,Z7352,Z1515,Z1515⟩,(R u18 Z2561 18),Z3637⟩,⟨⟨Z681,Z5767,Z681,Z681⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7722,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2936 121),Z3886⟩,⟨⟨(R u91 Z970 91),Z6552,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3187,Z4296⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6860 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2341,Z3317,Z4604⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24147 ok24147)
