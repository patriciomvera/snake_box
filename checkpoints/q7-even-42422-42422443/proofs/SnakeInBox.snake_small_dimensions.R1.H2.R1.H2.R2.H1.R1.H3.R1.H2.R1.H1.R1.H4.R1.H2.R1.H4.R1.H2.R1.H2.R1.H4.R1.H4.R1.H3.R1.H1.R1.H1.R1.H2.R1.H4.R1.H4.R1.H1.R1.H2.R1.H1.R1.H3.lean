import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s19872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050654123114616) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 130854501072956) (lf 1466419) (lf 1466419)) (lf 6241869907) (lf 1157564759124410560)) (node (node (lf 7600842271574514024582) (lf 7084387492795500675124) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 138001528627387) (lf 1941733) (lf 3440961)) (node (node (lf 10404369013426366930962) (lf 15972810803) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11806492703664705601592) (lf 8657969263) (lf 1080947482781679640)) (node (node (lf 1335331) (lf 8781587004781436207116) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 68727732019293) (lf 1080962875944468532))) (node (node (node (lf 1335443) (lf 954873082634993692) (lf 1335443) (lf 1335443)) (node (lf 12416622741) (lf 140752253354076) (lf 12416622741) (lf 12416622741)) (lf 53332555767837) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 1135023667752697940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860077) (lf 8121016361) (lf 3244369)) (node (node (lf 51131384569877) (lf 5682263782215928414216) (lf 51131384569877) (lf 51131384569877)) (lf 1867976) (lf 2056437) (lf 1134992876326379548)) (node (node (lf 6912598055) (lf 7674737325460087685134) (lf 6912598055) (lf 6912598055)) (lf 16174948553) (lf 139104127525053) (lf 1026926277485690944))) (node (node (node (lf 11208351879) (lf 9372080982320913285148) (lf 11208351879) (lf 11208351879)) (node (lf 1466519) (lf 9445732873716808532038) (lf 1466519) (lf 1466519)) (lf 53332690034719) (lf 3227925)) (node (node (lf 954862087250813074) (lf 16577036300) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115557138589) (lf 13429788193594314407980) (lf 3318163)) (node (node (lf 103914386137229) (lf 140746616209416) (lf 103914386137229) (lf 103914386137229)) (lf 13490512009) (lf 16712114405) (lf 963862688562855976)) (node (node (lf 7181033517) (lf 120956211920916) (lf 7181033517) (lf 7181033517)) (lf 1810645) (lf 9445881521099734106334) (lf 963886877818667092))) (node (node (node (lf 1269899) (lf 9297996777246626889772) (lf 1269899) (lf 1269899)) (lf 12953526453) (lf 53332690051153) (lf 3195179)) (node (node (lf 10268893321) (lf 12617441340) (lf 10268893321) (lf 10268893321)) (lf 8523341883) (lf 140203907735787) (lf 3416479)) (node (node (lf 12819095695) (lf 8781343810401557757964) (lf 12819095695) (lf 12819095695)) (lf 1695883) (lf 2039929) (lf 1135001673426501676)) (node (node (lf 15906349229) (lf 120956614574106) (lf 15906349229) (lf 15906349229)) (lf 14430036119) (lf 70926889590881) (lf 131948912312387)))) (node (node (node (node (lf 155655) (lf 1080973871933161496) (lf 155655) (lf 155655)) (node (lf 417811) (lf 122059079008326) (lf 417811) (lf 417811)) (lf 14832853203) (lf 3162371)) (node (node (lf 14026924169) (lf 1135006070466150452) (lf 14026924169) (lf 14026924169)) (lf 9224227824150620029082) (lf 131407143526599) (lf 3211591)) (node (node (lf 8043618172539944263818) (lf 17181335680) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12953575613) (lf 7584194641) (lf 1143997877564981272)) (node (node (lf 12148121769) (lf 81373390077966) (lf 12148121769) (lf 12148121769)) (lf 14966972615) (lf 68727329366109) (lf 864793392365174842))) (node (node (node (lf 1409392645) (lf 1135017067730141212) (lf 1409392645) (lf 1409392645)) (node (lf 516153) (lf 130857722298476) (lf 516153) (lf 516153)) (lf 12839366271999406669852) (lf 3244301)) (node (node (lf 29139004497941) (lf 139651399532640) (lf 29139004497941) (lf 29139004497941)) (lf 35738221912093) (lf 7449976939) (lf 3391829)) (node (node (lf 12684861595) (lf 8191020976244990836744) (lf 12684861595) (lf 12684861595)) (lf 12027736550504854511682) (lf 2023603) (lf 837756401438113822)) (node (node (lf 15503515811) (lf 8707800029585975410702) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 9445872513899808129212) (lf 1116998270033264704))) (node (node (node (lf 7305658333200028598407) (lf 9297933719155262193694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368215) (lf 8707863116264642429008) (lf 1368215) (lf 1368215)) (lf 52232909938719) (lf 3490073)) (node (node (lf 2080579607) (lf 1062947927880466446) (lf 2080579607) (lf 2080579607)) (lf 139101174472861) (lf 132507057823917) (lf 3539297)) (node (node (lf 1302559) (lf 78074720927756) (lf 1302559) (lf 1302559)) (lf 1712329) (lf 16980549845) (lf 1080956278874701864)) (node (node (lf 7181131823) (lf 140747421515796) (lf 7181131823) (lf 7181131823)) (lf 1745045) (lf 9408965512754617893054) (lf 1117009265149542484))) (node (node (node (lf 147337511018500) (lf 9371810775139363586092) (lf 147337511018500) (lf 147337511018500)) (lf 12953526441) (lf 1585337444088922204) (lf 3391797)) (node (node (lf 1253525) (lf 13959299123) (lf 1253525) (lf 1253525)) (lf 12953575599) (lf 140203907735727) (lf 85771235647516)) (node (node (lf 122608365592719) (lf 120955675049996) (lf 122608365592719) (lf 122608365592719)) (lf 128657491869834) (lf 1153058410315284664) (lf 954858787842981934)) (node (node (lf 1433647) (lf 140747824168986) (lf 1433647) (lf 1433647)) (lf 14430150809) (lf 70926889394241) (lf 139647305891936)))) (node (node (node (node (lf 548883) (lf 6641602571436743295004) (lf 548883) (lf 548883)) (node (lf 1466515) (lf 120960238452816) (lf 1466515) (lf 1466515)) (lf 16846151899) (lf 3326211)) (node (node (lf 1712265) (lf 1080969471202164800) (lf 1712265) (lf 1712265)) (lf 35738222026805) (lf 1108016365720846502) (lf 3162443)) (node (node (lf 15944730714125) (lf 936857586157355078) (lf 15944730714125) (lf 15944730714125)) (lf 17248559289) (lf 132507192107217) (lf 783712106397941788)) (node (node (lf 98967590600866) (lf 103363622961166) (lf 98967590600866) (lf 98967590600866)) (lf 14966972559) (lf 141304224768189) (lf 102263910301754))) (node (node (node (lf 1543626759) (lf 1144000075715575836) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123072213014) (lf 8707854098070271393852) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139103053717661) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 1144046255204073568) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723570810909) (lf 15906726115) (lf 3490135)) (node (node (lf 103914386186381) (lf 8117261021547782684680) (lf 103914386186381) (lf 103914386186381)) (lf 127008023060679) (lf 1859763) (lf 1134993976845107230)) (node (node (lf 1384489) (lf 6936669407425293664276) (lf 1384489) (lf 1384489)) (lf 981902380739747986) (lf 70927023726687) (lf 117661167083606))) (node (node (node (lf 1188972293469052934) (lf 6862999537914772619308) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362543157) (lf 9445804952201567518828) (lf 4362543157) (lf 4362543157)) (lf 105785658228184424395685918) (lf 3244315)) (node (node (lf 14429708439) (lf 12013748250) (lf 14429708439) (lf 14429708439)) (lf 7084401006900703232156) (lf 1080994218402152620) (lf 3285391)) (node (node (lf 52231030431759) (lf 6936642381429482881036) (lf 52231030431759) (lf 52231030431759)) (lf 745551) (lf 991351) (lf 810742500255236140)) (node (node (lf 1342130966965370924) (lf 8191345242015231868948) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 16443416725) (lf 70927023841345) (lf 1035945571368353878))) (node (node (node (lf 94568470126730) (lf 9298239971626505338924) (lf 94568470126730) (lf 94568470126730)) (lf 16711622825) (lf 15772459235) (lf 3408183)) (node (node (lf 1515673) (lf 14765416540) (lf 1515673) (lf 1515673)) (lf 12819325087) (lf 8855513644349823500462) (lf 702645114081869848)) (node (node (lf 1302681) (lf 140746884644876) (lf 1302681) (lf 1302681)) (lf 7449747535) (lf 16980599019) (lf 1135002772938129454)) (node (node (lf 131403384938639) (lf 8191291202118238208026) (lf 131403384938639) (lf 131403384938639)) (lf 14295834777) (lf 70926084087873) (lf 1117019160754192486)))) (node (node (node (node (lf 1204359) (lf 6862999529118679597084) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 140751448047696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 82814444134824463330082835) (lf 9150666030031676768320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33539064504365) (lf 7584145509) (lf 3293515)) (node (node (lf 51129237069837) (lf 8117197971152999383048) (lf 51129237069837) (lf 51129237069837)) (lf 811075) (lf 132507124990160) (lf 963856091493089308)) (node (node (lf 125356406571176) (lf 122055320911886) (lf 125356406571176) (lf 125356406571176)) (lf 184724396580942) (lf 141304224653533) (lf 109964048818240))) (node (node (node (lf 10134560903) (lf 9298239962830412316700) (lf 10134560903) (lf 10134560903)) (node (lf 1515671) (lf 8781587036667273412678) (lf 1515671) (lf 1515671)) (lf 1135028616763703452) (lf 3293455)) (node (node (lf 117110136283283) (lf 9372063014101892137072) (lf 117110136283283) (lf 117110136283283)) (lf 139101174472891) (lf 1941613) (lf 3293533)) (node (node (lf 14832345237) (lf 120955406614536) (lf 14832345237) (lf 14832345237)) (lf 1035941177416278150) (lf 8389566517) (lf 837761898996252712)) (node (node (lf 12416524425) (lf 8781343814799604269076) (lf 12416524425) (lf 12416524425)) (lf 1745107) (lf 141304358887615) (lf 131954818023491))) (node (node (node (lf 13490266249) (lf 9297969755648862617644) (lf 13490266249) (lf 13490266249)) (lf 4362543129) (lf 1144036915530088606) (lf 3359007)) (node (node (lf 1261038683667218452) (lf 936847139119169562) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 4362592303) (lf 110621361578709332567834702) (lf 3252619)) (node (node (lf 12819095707) (lf 84671790792716) (lf 12819095707) (lf 12819095707)) (lf 876635) (lf 2040055) (lf 94567328907308)) (node (node (lf 7315365933) (lf 9445795896623801139220) (lf 7315365933) (lf 7315365933)) (lf 14967038163) (lf 70927023743073) (lf 1144031962425442390))) (node (node (node (lf 1216014782356905990) (lf 1035937877135769646) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 4094124059) (lf 1876069) (lf 3277117)) (node (node (lf 50031738724379) (lf 15838576691) (lf 50031738724379) (lf 50031738724379)) (lf 17114325151) (lf 1974385) (lf 109961364463640)) (node (node (lf 12953297049) (lf 7674737324360576057356) (lf 12953297049) (lf 12953297049)) (lf 5302181903) (lf 17114816731) (lf 963869285632622644)) (node (node (lf 130853629116558) (lf 114361826410556) (lf 130853629116558) (lf 130853629116558)) (lf 136353804779672) (lf 141304358969585) (lf 1135039055815114819))))) (node (node (node (node (node (lf 155653) (lf 1144052853146370172) (lf 155653) (lf 155653)) (node (lf 434227) (lf 140750105870396) (lf 434227) (lf 434227)) (lf 6241869851) (lf 1157564759124345024)) (node (node (lf 1171597) (lf 9297996781644673400884) (lf 1171597) (lf 1171597)) (lf 138001394393243) (lf 2007269) (lf 3522881)) (node (node (lf 120409073901723) (lf 15973376110) (lf 120409073901723) (lf 120409073901723)) (lf 1441222253865320508) (lf 7584211025) (lf 1080947480969371672)) (node (node (lf 1368227) (lf 9445669791436188024844) (lf 1368227) (lf 1368227)) (lf 14966989007) (lf 70926889492573) (lf 1116991672963498036))) (node (node (node (lf 89070240874630) (lf 109961632546844) (lf 89070240874630) (lf 89070240874630)) (node (lf 12685058197) (lf 129757271130206) (lf 12685058197) (lf 12685058197)) (lf 68725987057693) (lf 3326217)) (node (node (lf 1220629) (lf 126457259802720) (lf 1220629) (lf 1220629)) (lf 35738221977645) (lf 7584129065) (lf 3260753)) (node (node (lf 51131384569869) (lf 81372987424776) (lf 51131384569869) (lf 51131384569869)) (lf 15302557896) (lf 2007267) (lf 756691608145297438)) (node (node (lf 11745435815) (lf 8191246159524894654478) (lf 11745435815) (lf 11745435815)) (lf 131955422773448) (lf 9445872513900345131228) (lf 1035933476740448320))) (node (node (node (lf 13355835527) (lf 6641602572536254922782) (lf 13355835527) (lf 13355835527)) (node (lf 1564839) (lf 8191345275000580702288) (lf 1564839) (lf 1564839)) (lf 69825498701911) (lf 3375385)) (node (node (lf 954862087519248530) (lf 936847138179645452) (lf 954862087519248530) (lf 954862087519248530)) (lf 139101174472885) (lf 13429788191944845590572) (lf 3375457)) (node (node (lf 121506572181645) (lf 7305757404690416893960) (lf 121506572181645) (lf 121506572181645)) (lf 14027399367) (lf 16712114389) (lf 92368305651752)) (node (node (lf 3959791651) (lf 122055723565076) (lf 3959791651) (lf 3959791651)) (lf 16443482325) (lf 9445881521099734106302) (lf 116557561462868))) (node (node (node (lf 1155085) (lf 7822284272944942678060) (lf 1155085) (lf 1155085)) (lf 12416622761) (lf 70925010329693) (lf 3309867)) (node (node (lf 1253527) (lf 16577429564) (lf 1253527) (lf 1253527)) (lf 4228243487) (lf 140203907735783) (lf 3359103)) (node (node (lf 14966579343) (lf 103363488743436) (lf 14966579343) (lf 14966579343)) (lf 1925339) (lf 17249018101) (lf 1144008872681259052)) (node (node (lf 15906218125) (lf 122056126218266) (lf 15906218125) (lf 15906218125)) (lf 9076798001593970114710) (lf 70926889590849) (lf 136348770959456)))) (node (node (node (node (lf 286727) (lf 8412471988117571960860) (lf 286727) (lf 286727)) (node (lf 1482931) (lf 129755660517446) (lf 1482931) (lf 1482931)) (lf 16846135515) (lf 3195139)) (node (node (lf 1712271) (lf 9298023806540972556346) (lf 1712271) (lf 1712271)) (lf 1126003273486450842) (lf 131407143526567) (lf 3227975)) (node (node (lf 8043618171440365453450) (lf 17180917879) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 17248559295) (lf 70926084186193) (lf 711654512359882780)) (node (node (lf 15369347241) (lf 8707529813608332689422) (lf 15369347241) (lf 15369347241)) (lf 16040714439) (lf 68726792364093) (lf 109963646165050))) (node (node (node (lf 1105927) (lf 1080949679992864796) (lf 1105927) (lf 1105927)) (node (lf 466967) (lf 140753327095916) (lf 466967) (lf 466967)) (lf 12839492374438441861148) (lf 3260685)) (node (node (lf 46731190542357) (lf 1080990367828803686) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311917) (lf 893035) (lf 3359063)) (node (node (lf 14832345243) (lf 8781316786604770230280) (lf 14832345243) (lf 14832345243)) (lf 12027664488512300269574) (lf 2056419) (lf 109961767116830)) (node (node (lf 15503581351) (lf 8707854072781503954958) (lf 15503581351) (lf 15503581351)) (lf 14698586323) (lf 9335178535360133824700) (lf 1135012668542779456))) (node (node (node (lf 1122313) (lf 1080973872335814686) (lf 1122313) (lf 1122313)) (node (lf 2023591) (lf 8781650092559614853200) (lf 2023591) (lf 2023591)) (lf 105785658228184424664186958) (lf 3522841)) (node (node (lf 5838675991) (lf 12013699092) (lf 5838675991) (lf 5838675991)) (lf 139100905971885) (lf 139104396091565) (lf 3178861)) (node (node (lf 17044242358287) (lf 7674485122781442850828) (lf 17044242358287) (lf 17044242358287)) (lf 14027399305) (lf 16980549813) (lf 1116985075893731368)) (node (node (lf 7181131811) (lf 8117414150532183326740) (lf 7181131811) (lf 7181131811)) (lf 16443416725) (lf 2105473) (lf 1135023663659057236))) (node (node (node (lf 147337511141389) (lf 1080973873275338796) (lf 147337511141389) (lf 147337511141389)) (lf 12953526425) (lf 1585337444088922192) (lf 3424565)) (node (node (lf 10268876937) (lf 13960110160) (lf 10268876937) (lf 10268876937)) (lf 12953575583) (lf 140203773452463) (lf 86870747275294)) (node (node (lf 8191210140077751713934) (lf 122055186694156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1695823) (lf 8523849851) (lf 963865987097739310)) (node (node (lf 3154436111) (lf 8117414153830718210074) (lf 3154436111) (lf 3154436111)) (lf 16711868617) (lf 70926621089889) (lf 139646433230915)))) (node (node (node (node (lf 548899) (lf 6862963500321660567580) (lf 548899) (lf 548899)) (node (lf 1482805) (lf 122059750096976) (lf 1482805) (lf 1482805)) (lf 14967070875) (lf 3416479)) (node (node (lf 114358739894408) (lf 1116998268757999680) (lf 114358739894408) (lf 114358739894408)) (lf 35738222026797) (lf 1108012517094375590) (lf 3195211)) (node (node (lf 33537051025429) (lf 990906279244038224) (lf 33537051025429) (lf 33537051025429)) (lf 1153027620231151800) (lf 141303419363537) (lf 837755301926486044)) (node (node (lf 125355869667490) (lf 108861181181966) (lf 125355869667490) (lf 125355869667490)) (lf 16040714383) (lf 139105067180253) (lf 1116994971498381370))) (node (node (node (lf 2617368583) (lf 8486529180390187106332) (lf 2617368583) (lf 2617368583)) (node (lf 1515699) (lf 8117504250012521594950) (lf 1515699) (lf 1515699)) (lf 138553297944788) (lf 3211535)) (node (node (lf 83418980840616371454885892) (lf 1135043453861691488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 95509714816837451367415836) (lf 16846266603) (lf 3178845)) (node (node (lf 121506572230797) (lf 103363220307976) (lf 121506572230797) (lf 121506572230797)) (lf 127007083520135) (lf 9224480056518695862450) (lf 774711504212951080)) (node (node (lf 2751782921) (lf 7674539170375017906196) (lf 2751782921) (lf 2751782921)) (lf 1744981) (lf 115457138711704186634616894) (lf 13422911584))) (node (node (node (lf 1188972293469052932) (lf 7084360466799689891884) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 3825639465) (lf 140202699579551) (lf 3277083)) (node (node (lf 1253401) (lf 16577151002) (lf 1253401) (lf 1253401)) (lf 9298023808194401697948) (lf 1135037413930598572) (lf 3309935)) (node (node (lf 10551960982613777399830) (lf 7674512144379207122956) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 876623) (lf 1040503) (lf 837764098019508268)) (node (node (lf 1342130966965354530) (lf 8707854076080038838292) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1761367) (lf 70927023808625) (lf 1080981567642140758))) (node (node (node (lf 1171471) (lf 9372026947921477763116) (lf 1171471) (lf 1171471)) (lf 16711622809) (lf 15772475619) (lf 3424567)) (node (node (lf 1269787) (lf 16577691740) (lf 1269787) (lf 1269787)) (lf 17114325179) (lf 9372026984762365821102) (lf 756688309610414104)) (node (node (lf 12953313433) (lf 7305757406889440149516) (lf 12953313433) (lf 12953313433)) (lf 5436465167) (lf 16980599003) (lf 1144009972192886830)) (node (node (lf 131404458745999) (lf 8707800036183045177370) (lf 131404458745999) (lf 131404458745999)) (lf 117661972889752) (lf 141304359002361) (lf 1135033559263707238)))) (node (node (node (node (lf 1335431) (lf 7084360458003596869660) (lf 1335431) (lf 1335431)) (node (lf 11363716797751741530132) (lf 122060555403356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1810525) (lf 3383707)) (node (node (lf 10134659219) (lf 9372026958916594040896) (lf 10134659219) (lf 10134659219)) (lf 33539064504349) (lf 8121016421) (lf 3342667)) (node (node (lf 51131384569883) (lf 78074452492296) (lf 51131384569883) (lf 51131384569883)) (lf 15369674953) (lf 140753663541456) (lf 85771235885084)) (node (node (lf 1368103) (lf 129751902421006) (lf 1368103) (lf 1368103)) (lf 184725470322766) (lf 141304224653501) (lf 954868683447631936))) (node (node (node (lf 11208302727) (lf 9372026939125384740892) (lf 11208302727) (lf 11208302727)) (node (lf 2023609) (lf 9445669823322025230406) (lf 2023609) (lf 2023609)) (lf 138553297895580) (lf 3326223)) (node (node (lf 117110136348821) (lf 12013600776) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021045) (lf 62129722712109) (lf 3342685)) (node (node (lf 12684861581) (lf 122054918258696) (lf 12684861581) (lf 12684861581)) (lf 1035945575865442438) (lf 7852564533) (lf 864783496760524840)) (node (node (lf 101166412513416) (lf 103364025614356) (lf 101166412513416) (lf 101166412513416)) (lf 14832804051) (lf 141304358756543) (lf 136352864755832))) (node (node (node (lf 900812294652502150) (lf 9371756731943835041836) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825541145) (lf 1144036915530023070) (lf 3440927)) (node (node (lf 10330428896601853558792) (lf 1112511164086730778) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362592287) (lf 110620845065368920025317422) (lf 3449251)) (node (node (lf 14966579355) (lf 6936669403027247153164) (lf 14966579355) (lf 14966579355)) (lf 1486246157188972610) (lf 2089207) (lf 1035922481624170540)) (node (node (lf 7315234829) (lf 103364428267546) (lf 7315234829) (lf 7315234829)) (lf 14430134471) (lf 70927023743041) (lf 125353654517856))) (node (node (node (lf 1216014783430647814) (lf 1117002670428586030) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4228341787) (lf 15906676963) (lf 3350935)) (node (node (lf 50031738740763) (lf 15839158380) (lf 50031738740763) (lf 50031738740763)) (lf 9371810785588751483038) (lf 7584211053) (lf 963853892469833752)) (node (node (lf 1581213) (lf 9445624755439914237964) (lf 1581213) (lf 1581213)) (lf 7449862223) (lf 17114816699) (lf 98965375418420)) (node (node (lf 130854635823246) (lf 120958896275516) (lf 130854635823246) (lf 130854635823246)) (lf 136353670561944) (lf 141304224751857) (lf 1144046256076603504))))) (node (node (node (node (node (lf 286725) (lf 9297933715856727310360) (lf 286725) (lf 286725)) (node (lf 483379) (lf 114362497499206) (lf 483379) (lf 483379)) (lf 6376087579) (lf 1157564758855909568)) (node (node (lf 14026924173) (lf 864790090944610356) (lf 14026924173) (lf 14026924173)) (lf 855787295844221082) (lf 1892455) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 15972884590) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1441222253865320504) (lf 70926084202577) (lf 1116976279800709144)) (node (node (lf 1859747) (lf 8191345237617185357836) (lf 1859747) (lf 1859747)) (lf 16040730831) (lf 70926889492541) (lf 1135006071473012788))) (node (node (node (lf 872488965) (lf 1035937875927810076) (lf 872488965) (lf 872488965)) (node (lf 134702859460757) (lf 130856782774366) (lf 134702859460757) (lf 134702859460757)) (lf 68725718556701) (lf 3178765)) (node (node (lf 15944596496403) (lf 131954818023520) (lf 15944596496403) (lf 15944596496403)) (lf 35738221977629) (lf 8120999977) (lf 3293521)) (node (node (lf 10537361557) (lf 6936642379230459625480) (lf 10537361557) (lf 10537361557)) (lf 1867988) (lf 2007219) (lf 774706006654812190)) (node (node (lf 15503532199) (lf 8707754993589701623822) (lf 15503532199) (lf 15503532199)) (lf 5839167571) (lf 9445872513900345131196) (lf 1080969473014235200))) (node (node (node (lf 13355901063) (lf 7084324430306089467934) (lf 13355901063) (lf 13355901063)) (node (lf 1564823) (lf 8707854109065387671632) (lf 1564823) (lf 1564823)) (lf 53332690001951) (lf 3408153)) (node (node (lf 954862087519273109) (lf 12013649934) (lf 954862087519273109) (lf 954862087519273109)) (lf 106115557073053) (lf 13429788193594314358828) (lf 3440993)) (node (node (lf 121508719730829) (lf 8117414143935113560072) (lf 121508719730829) (lf 121508719730829)) (lf 114912455614601) (lf 16712114357) (lf 1026913083346157608)) (node (node (lf 7181017123) (lf 129752305074196) (lf 7181017123) (lf 7181017123)) (lf 14832803989) (lf 9445881521099733975230) (lf 1035944471856726100))) (node (node (node (lf 1206988891270258692) (lf 864785692898099244) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 12416622745) (lf 70925010329681) (lf 3326251)) (node (node (lf 10268876937) (lf 13289021510) (lf 10268876937) (lf 10268876937)) (lf 8523341855) (lf 132507192058031) (lf 3383707)) (node (node (lf 14966841503) (lf 108861046964236) (lf 14966841503) (lf 14966841503)) (lf 1794187) (lf 16712114361) (lf 864786795295408174)) (node (node (lf 130304812884109) (lf 129752707727386) (lf 130304812884109) (lf 130304812884109)) (lf 14430150857) (lf 70926889525345) (lf 138547794247776)))) (node (node (node (node (lf 548871) (lf 8486258964412544385052) (lf 548871) (lf 548871)) (node (lf 1532083) (lf 130855172161606) (lf 1532083) (lf 1532083)) (lf 14832853147) (lf 3227907)) (node (node (lf 1155209) (lf 109964048465984) (lf 1155209) (lf 1155209)) (lf 1126004372998078618) (lf 131407143297191) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 17181892736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12953559225) (lf 8657969233) (lf 756690508633669660)) (node (node (lf 15369412777) (lf 84671925010446) (lf 15369412777) (lf 15369412777)) (lf 13893165199) (lf 141304224768237) (lf 954865384912748602))) (node (node (node (lf 1006706695) (lf 1116978477548699676) (lf 1006706695) (lf 1006706695)) (node (lf 417815) (lf 140753461313646) (lf 417815) (lf 417815)) (lf 12839492372788973043740) (lf 3293453)) (node (node (lf 46732801155093) (lf 1117024657037197408) (lf 46732801155093) (lf 46732801155093)) (lf 33538661785629) (lf 909419) (lf 3408215)) (node (node (lf 86322065875085) (lf 84671522357256) (lf 86322065875085) (lf 86322065875085)) (lf 12027736546106338197510) (lf 2056403) (lf 86870747512862)) (node (node (lf 15503515783) (lf 8781713106670514438158) (lf 15503515783) (lf 15503515783)) (lf 14698602707) (lf 9445872510601273245884) (lf 1144019867797536832))) (node (node (node (lf 1188963496369373188) (lf 109962437853224) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9076653869361316282518) (lf 9445795929609149972560) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 105784551419033653416149022) (lf 3162395)) (node (node (lf 5838725143) (lf 9933086740) (lf 5838725143) (lf 5838725143)) (lf 139100905971869) (lf 139104127590573) (lf 3195245)) (node (node (lf 34636696870927) (lf 5682263784414951669772) (lf 34636696870927) (lf 34636696870927)) (lf 1646729) (lf 16443547861) (lf 1134999474403246120)) (node (node (lf 1342104577880981538) (lf 8707709960891962720276) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 16443482325) (lf 70927023841401) (lf 1144030862913814612))) (node (node (node (lf 1206988891270258692) (lf 9298113870836938735660) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 16711688377) (lf 6913040483) (lf 3506485)) (node (node (lf 12416393353) (lf 13959618640) (lf 12416393353) (lf 12416393353)) (lf 17114341567) (lf 9372026984762366017742) (lf 102263910064186)) (node (node (lf 1302685) (lf 129751768203276) (lf 1302685) (lf 1302685)) (lf 5436465223) (lf 8389615675) (lf 95666840535086)) (node (node (lf 4228243471) (lf 8191201130125690634266) (lf 4228243471) (lf 4228243471)) (lf 14430052505) (lf 70926621089857) (lf 1117018061242564708)))) (node (node (node (node (lf 9518817198302440767492) (lf 7084324429206577840156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11363464596172608782356) (lf 129756331606096) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14698569883) (lf 3449251)) (node (node (lf 1204243) (lf 1135012667535917120) (lf 1204243) (lf 1204243)) (lf 35738222026781) (lf 1108016365720617126) (lf 3244363)) (node (node (lf 51129237069845) (lf 1071971072536854608) (lf 51129237069845) (lf 51129237069845)) (lf 581699) (lf 141303419347153) (lf 864776899690758172)) (node (node (lf 125356406538402) (lf 114358739402766) (lf 125356406538402) (lf 125356406538402)) (lf 1712209) (lf 141304224719069) (lf 1135009370007896122))) (node (node (node (lf 4764852231) (lf 9150611967044938924060) (lf 4764852231) (lf 4764852231)) (node (lf 1564857) (lf 8191291226307494019142) (lf 1564857) (lf 1564857)) (lf 121510666338460) (lf 3244303)) (node (node (lf 99516071190675) (lf 1144050653250650208) (lf 99516071190675) (lf 99516071190675)) (lf 106115557187765) (lf 16040943843) (lf 3195229)) (node (node (lf 10537312397) (lf 108860778528776) (lf 10537312397) (lf 10537312397)) (lf 1035945575865450695) (lf 2007157) (lf 783718703467708456)) (node (node (lf 3825541129) (lf 8117261028144852451348) (lf 3825541129) (lf 3825541129)) (lf 12544308438262509879316) (lf 141304358985951) (lf 126457260105830))) (node (node (node (lf 11342520455) (lf 7822230229749414133804) (lf 11342520455) (lf 11342520455)) (lf 3825639449) (lf 1144036915530088654) (lf 3293467)) (node (node (lf 13745439023113) (lf 846775146571595802) (lf 13745439023113) (lf 13745439023113)) (lf 9298023808194401632412) (lf 1135039063399366828) (lf 3391859)) (node (node (lf 10551960982613777367054) (lf 8117234002149041668108) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 745539) (lf 974951) (lf 864785695783780396)) (node (node (lf 1417261) (lf 8781641052375011262484) (lf 1417261) (lf 1417261)) (lf 12618104422856248672278) (lf 70927023808609) (lf 1117010364661170262))) (node (node (node (lf 43433863667727) (lf 8855301942174068244526) (lf 43433863667727) (lf 43433863667727)) (lf 9150449853405299277976) (lf 15504007331) (lf 3506487)) (node (node (lf 32437673631771) (lf 14899634270) (lf 32437673631771) (lf 32437673631771)) (lf 12819226783) (lf 9372026984762097385646) (lf 837753102903230488)) (node (node (lf 1581215) (lf 8117414146134136815628) (lf 1581215) (lf 1581215)) (lf 6375989319) (lf 16980598971) (lf 864790093830291508)) (node (node (lf 104465350049934) (lf 8191345245313766752282) (lf 104465350049934) (lf 104465350049934)) (lf 136353804877976) (lf 141304359002353) (lf 1117024658312331376)))) (node (node (node (node (lf 1204363) (lf 7084387479601361141788) (lf 1204363) (lf 1204363)) (node (lf 12685090997) (lf 129757136912476) (lf 12685090997) (lf 12685090997)) (lf 53332555816989) (lf 3178761)) (node (node (lf 10403094675) (lf 9372062987713613070400) (lf 10403094675) (lf 10403094675)) (lf 68723570860085) (lf 6913040425) (lf 3178833)) (node (node (lf 33537050976269) (lf 6936615357632695353352) (lf 33537050976269) (lf 33537050976269)) (lf 15302557896) (lf 140753663525072) (lf 1080949679992627228)) (node (node (lf 3154452519) (lf 130851414065166) (lf 3154452519) (lf 3154452519)) (lf 1513271053890756686) (lf 141304224522429) (lf 963875882702389312))) (node (node (node (lf 13355786375) (lf 9298275991627431346204) (lf 13355786375) (lf 13355786375)) (node (lf 1564851) (lf 8707854103567829532742) (lf 1564851) (lf 1564851)) (lf 1826911) (lf 3391763)) (node (node (lf 810733705035423890) (lf 16577003528) (lf 810733705035423890) (lf 810733705035423890)) (lf 139100906021021) (lf 13429788193594314408036) (lf 3162463)) (node (node (lf 14832345229) (lf 129751499767816) (lf 14832345229) (lf 14832345229)) (lf 14027399367) (lf 7852433461) (lf 109962438205480)) (node (node (lf 3154485283) (lf 108861583835156) (lf 3154485283) (lf 3154485283)) (lf 121510330785941) (lf 140204578824415) (lf 138551888011388))) (node (node (node (lf 1155211) (lf 7084387488397454164012) (lf 1155211) (lf 1155211)) (lf 8120639529) (lf 1144036915261587614) (lf 3490079)) (node (node (lf 1261038683667218440) (lf 12616958003) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 4228341807) (lf 110621361578709332567638062) (lf 3187075)) (node (node (lf 10671546511) (lf 7674539165976971395084) (lf 10671546511) (lf 10671546511)) (lf 1794255) (lf 2023655) (lf 1080958477897957420)) (node (node (lf 59927477723149) (lf 108861986488346) (lf 59927477723149) (lf 59927477723149)) (lf 14967038151) (lf 70927023611969) (lf 126453166162016))) (node (node (node (lf 1216014783430770703) (lf 1080959575597514798) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 94905178124558541550665754) (lf 1876195) (lf 3375425)) (node (node (lf 10404368998033204142098) (lf 15838666860) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1581121) (lf 70926084202605) (lf 83572212629528)) (node (node (lf 1581209) (lf 8117504218126684389388) (lf 1581209) (lf 1581209)) (lf 6375989263) (lf 16846119099) (lf 1026919680415924276)) (node (node (lf 1071961176664227982) (lf 122058407919676) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1794139) (lf 141304224686273) (lf 1144046255204073539))))) (node (node (node (node (node (lf 548869) (lf 8855220865286147522584) (lf 548869) (lf 548869)) (node (lf 417827) (lf 120959567364166) (lf 417827) (lf 417827)) (lf 14967087323) (lf 1157563659344281792)) (node (node (lf 1171593) (lf 9298023803242437673012) (lf 1171593) (lf 1171593)) (lf 1126004373065261234) (lf 7449927751) (lf 3162439)) (node (node (lf 8043492070650799079562) (lf 17180917811) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1441222253865304120) (lf 8657969261) (lf 1134990678310223896)) (node (node (lf 12148088995) (lf 8781641047976964751372) (lf 12148088995) (lf 12148088995)) (lf 14027448463) (lf 70926889361469) (lf 1144013270727770164))) (node (node (node (lf 1409359877) (lf 1080973872201596956) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759956) (lf 140752387571806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12839492374438441861204) (lf 3195149)) (node (node (lf 46730922074131) (lf 138551887888480) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311925) (lf 1925227) (lf 3342673)) (node (node (lf 10537361549) (lf 8117233999950018412552) (lf 10537361549) (lf 10537361549)) (lf 1630279) (lf 2056439) (lf 783713205909569566)) (node (node (lf 11745419427) (lf 8191291195521168441358) (lf 11745419427) (lf 11745419427)) (lf 6107619411) (lf 9445872513900345000124) (lf 1080969471201927232))) (node (node (node (lf 13356032135) (lf 8855211861385427648542) (lf 13356032135) (lf 13356032135)) (node (lf 2023615) (lf 8781641085360360095824) (lf 2023615) (lf 2023615)) (lf 69825498701855) (lf 3424537)) (node (node (lf 1237015) (lf 16577052686) (lf 1237015) (lf 1237015)) (lf 139101174472877) (lf 139104396091621) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 8117504215927661133832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13490512009) (lf 16980549861) (lf 1035920282600914984)) (node (node (lf 7181033507) (lf 130851816718356) (lf 7181033507) (lf 7181033507)) (lf 2007253) (lf 9445881518900173848766) (lf 1080980468130512980))) (node (node (node (lf 147336437276676) (lf 9298023798844391161900) (lf 147336437276676) (lf 147336437276676)) (lf 16711622837) (lf 70925010313297) (lf 3375413)) (node (node (lf 12416393365) (lf 16577511494) (lf 12416393365) (lf 12416393365)) (lf 12953575611) (lf 140203907735759) (lf 83572212391960)) (node (node (lf 122606218076303) (lf 114358605185036) (lf 122606218076303) (lf 122606218076303)) (lf 1925259) (lf 17249018041) (lf 109962840858670)) (node (node (lf 129754989961356) (lf 130852219371546) (lf 129754989961356) (lf 129754989961356)) (lf 16711868629) (lf 70926889525313) (lf 138546787385411)))) (node (node (node (node (lf 286739) (lf 9150341751067296202780) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 140750776959046) (lf 1466531) (lf 1466531)) (lf 14967070931) (lf 3318163)) (node (node (lf 1712269) (lf 1080973874617516096) (lf 1712269) (lf 1712269)) (lf 1548349) (lf 1108016365720846534) (lf 3342663)) (node (node (lf 1286173) (lf 1112511166368432188) (lf 1286173) (lf 1286173)) (lf 17248559293) (lf 141303419363565) (lf 774704907143184412)) (node (node (lf 15369412781) (lf 8707556835206096961550) (lf 15369412781) (lf 15369412781)) (lf 16040845519) (lf 141304224768221) (lf 963872584167505978))) (node (node (node (lf 4764803079) (lf 1134992876326617116) (lf 4764803079) (lf 4764803079)) (node (lf 516119) (lf 8707755018878469062716) (lf 516119) (lf 516119)) (lf 139103053766869) (lf 3326221)) (node (node (lf 46732801187861) (lf 1135039055815114848) (lf 46732801187861) (lf 46732801187861)) (lf 68723570810925) (lf 16040960235) (lf 3424599)) (node (node (lf 103914386186389) (lf 6936669400828223897608) (lf 103914386186389) (lf 103914386186389)) (lf 98531217821735768159698950) (lf 2056371) (lf 1116979578335592478)) (node (node (lf 8486285992611741450374) (lf 84672327663636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430134419) (lf 2089087) (lf 116561655455828))) (node (node (node (lf 1188972292462395396) (lf 900815594528817196) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515577) (lf 8781713149551467921500) (lf 1515577) (lf 1515577)) (lf 105785658228184424664121374) (lf 3195163)) (node (node (lf 14429642899) (lf 16577101844) (lf 14429642899) (lf 14429642899)) (lf 139100905906333) (lf 1135039063399416036) (lf 3309933)) (node (node (lf 52228882915343) (lf 81373255860236) (lf 52228882915343) (lf 52228882915343)) (lf 14027399305) (lf 16443416757) (lf 1144006673658003496)) (node (node (lf 1342130966160048162) (lf 8117504222524730900500) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14832803989) (lf 70927023841377) (lf 117657073090646))) (node (node (node (lf 11611119757) (lf 1135001672419639340) (lf 11611119757) (lf 11611119757)) (lf 12416524441) (lf 15504023779) (lf 3359031)) (node (node (lf 1253513) (lf 16577593424) (lf 1253513) (lf 1253513)) (lf 12819325103) (lf 9372026984762366017710) (lf 105562444947520)) (node (node (lf 12953313437) (lf 130851279847436) (lf 12953313437) (lf 12953313437)) (lf 6376005711) (lf 17114833147) (lf 1116988374428614702)) (node (node (lf 7449468943) (lf 8117504225823265783834) (lf 7449468943) (lf 7449468943)) (lf 16711852233) (lf 70926620958785) (lf 1080990363735162982)))) (node (node (node (node (lf 1138823) (lf 9297933718055750565916) (lf 1138823) (lf 1138823)) (node (lf 11363716799950966136882) (lf 130855843250256) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16846119067) (lf 3514795)) (node (node (lf 1812111379) (lf 1144019866924875840) (lf 1812111379) (lf 1812111379)) (lf 68723839311931) (lf 9076870067985174806694) (lf 3260747)) (node (node (lf 33537051025421) (lf 76974940848136) (lf 33537051025421) (lf 33537051025421)) (lf 680003) (lf 140753663541484) (lf 109961632899100)) (node (node (lf 125356406571170) (lf 120955809267726) (lf 125356406571170) (lf 125356406571170)) (lf 1513271053890756686) (lf 141304224719037) (lf 1144016569262653498))) (node (node (node (lf 9597689991) (lf 9150620974244193681436) (lf 9597689991) (lf 9597689991)) (node (lf 1515687) (lf 8707800060372300988486) (lf 1515687) (lf 1515687)) (lf 138553297944732) (lf 3260687)) (node (node (lf 99516339626131) (lf 1144052852273938528) (lf 99516339626131) (lf 99516339626131)) (lf 106115557187757) (lf 16846282987) (lf 3277149)) (node (node (lf 12684861589) (lf 114358336749576) (lf 12684861589) (lf 12684861589)) (lf 963883583378350214) (lf 8389599349) (lf 810740301231980584)) (node (node (lf 11342766217) (lf 8191048004439824875540) (lf 11342766217) (lf 11342766217)) (lf 14832804051) (lf 141304358887647) (lf 131954818244720))) (node (node (node (lf 13490135177) (lf 810742497369554988) (lf 13490135177) (lf 13490135177)) (lf 4362543145) (lf 1004422578034032798) (lf 3326235)) (node (node (lf 31337759285257) (lf 1112492472388780058) (lf 31337759285257) (lf 31337759285257)) (lf 4362592315) (lf 1957999) (lf 3539315)) (node (node (lf 10671579279) (lf 8781316788803793485836) (lf 10671579279) (lf 10671579279)) (lf 876611) (lf 974935) (lf 954857688331354156)) (node (node (lf 4094009357) (lf 8781713109969049321492) (lf 4094009357) (lf 4094009357)) (lf 12618104419007622332438) (lf 70927023808577) (lf 1135024763170685014))) (node (node (node (lf 1215997190170861574) (lf 1026930677881012270) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1531963) (lf 1053968771944571042) (lf 3522875)) (node (node (lf 50029859676187) (lf 16577708126) (lf 50029859676187) (lf 50029859676187)) (lf 17114325167) (lf 9372022478413690945710) (lf 864774700667502616)) (node (node (lf 1286297) (lf 8707709956493916209164) (lf 1286297) (lf 1286297)) (lf 7449731143) (lf 17114816747) (lf 109963243511860)) (node (node (lf 130854635823270) (lf 108864268189756) (lf 130854635823270) (lf 130854635823270)) (lf 1117010369560772760) (lf 141304359002305) (lf 1135039056821846128)))) (node (node (node (node (lf 1335435) (lf 9297996768450533867548) (lf 1335435) (lf 1335435)) (node (lf 103916265447573) (lf 130856648556636) (lf 103916265447573) (lf 103916265447573)) (lf 68725987057749) (lf 3211529)) (node (node (lf 14161191059) (lf 116561655103572) (lf 14161191059) (lf 14161191059)) (lf 33539064438813) (lf 7584145449) (lf 3211601)) (node (node (lf 51129237020685) (lf 8117206978352254140424) (lf 51129237020685) (lf 51129237020685)) (lf 1736904) (lf 111830139851395718072385586) (lf 1116978478823964700)) (node (node (lf 6912548903) (lf 140747018862606) (lf 6912548903) (lf 6912548903)) (lf 184725470445649) (lf 139104664527037) (lf 105562445185088))) (node (node (node (lf 10134610055) (lf 9372062967922403770396) (lf 10134610055) (lf 10134610055)) (node (lf 1466535) (lf 9445723866517553774662) (lf 1466535) (lf 1466535)) (lf 69825498701915) (lf 3195157)) (node (node (lf 954848893111279762) (lf 12013633548) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115557138605) (lf 13429734148749317144620) (lf 3211615)) (node (node (lf 14832607389) (lf 130851011411976) (lf 14832607389) (lf 14832607389)) (lf 1646791) (lf 16980582645) (lf 954855489308098600)) (node (node (lf 3959808045) (lf 114359142055956) (lf 3959808045) (lf 3959808045)) (lf 14295916693) (lf 140203773386943) (lf 139651399639166))) (node (node (node (lf 1171595) (lf 900822191598682156) (lf 1171595) (lf 1171595)) (lf 8120639513) (lf 9371950412022486253726) (lf 3162411)) (node (node (lf 10268893333) (lf 12617932860) (lf 10268893333) (lf 10268893333)) (lf 4228341791) (lf 110621361578709332299202606) (lf 3219847)) (node (node (lf 14966579351) (lf 8117261023746805940236) (lf 14966579351) (lf 14966579351)) (lf 1925327) (lf 2023639) (lf 1116987274916986924)) (node (node (lf 12684992653) (lf 114359544709146) (lf 12684992653) (lf 12684992653)) (lf 14967038103) (lf 70926889590897) (lf 131950724382816))) (node (node (node (lf 11745222791) (lf 8855473078959908634670) (lf 11745222791) (lf 11745222791)) (lf 105016045559963) (lf 16443613413) (lf 3408193)) (node (node (lf 10404369013426501156891) (lf 16577822828) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1441187619047702584) (lf 62129856946257) (lf 1035911486507892760)) (node (node (lf 105563720745112) (lf 8191291194421656813580) (lf 105563720745112) (lf 105563720745112)) (lf 7449731087) (lf 2072701) (lf 1035926879670681652)) (node (node (lf 1071961176664227982) (lf 129754989428796) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6376104027) (lf 1157564759124410608) (lf 1135043454868357240))))))
set_option maxRecDepth 524288 in
private def p19872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ec11642e18aae0b8411643a580c20a342ba857b0f56173c3d642d787a600741b283b1046a08cc2ab86a901960e943e1853d015a0ed429582d70f2215d455187e50ba21fa216bc53d0aae0b5a1dac061051a1e4416bc2d704590e960658237046a08cc129855707a601842f885dd076a0e9414683d70f8e1f3427186f287af032c2ab853d015a036430b86430b8a186c21e86ab14b50e9606585570a561bec24983a5015a0c9c06c83d7152e190a1dac5dd003a0d941d882530d5a14ac37d853d015a0ed455186b08df71cd42b787cc876b17a412982030a7a02b406c86170c8615bc30d87f30f2a19bc0cf83b48d5b0d842ee801d06ca0ec4129836700c2007c146853308ee1ab422b85c50dfd1ab62f482130d5a1e5439a82d70a7a02b411646ad86ca1ab42d3816d08691ab611785a3099a05b4168422f86ca08ba354c01d06ca0ec41b3801f153e1bf435686a881b705ac1e9801d06ca0fac1f783b104e615941368233018e094c2ac836706c2007c00b86fb06761cdc06d8a9f0dfa1aa62f885dd0e021c242b7853308ee131c2d185a5045f04fc21a40db846e08d411982530406155c03080cb01b61f0c11787350bba03743e686430ade186c146866f0f1a0ed616b823081b7032c101855700c20e9429e80ad01b6190c322861b0c261aac33486a914b608641da828f0522118c54887908e6f155c3cd879f0dee0e9429e80ad0196036c32186450c36184c35586a914b6118c1da46fb87d608dc1098559003e1bec0ca424f849e191237fc7cd0a7a02b430b46fb867e14d2379c237046a170c295849087d709cc1368235046605ac2ab8559018e1be406583ea8a6b11bc249446d89c612521f5c253040601843cc87b30bd217c42ee87bd0f6e1efc2b7828d0b861e2c27182d705221ed40cf823115160bfa127c6e10cd108be0cf819d0f8a1da424a8abd09d61f1c2ed87cc845b094c10181b314de086a0b5c5590dfe15a4236822f045a099c139826d049e05ac1f783eb0f821de43ce86fb0a7a02b43798291043219a4309867f05fd05ae2ac86ff0ad211b429a87b30ab215a413983f304da08e411a816b0ab215a413687990ab215a411a85dd0e6e09cc37c473781921efc2b785c508a61caa0b5c06100be2a7c06487370f561cc42ee816b08a6200a39bc5e90f311cd63e585e90f351c8e3c285e90ee91bfe00f85450cdb15040ca4649803e005c2e185c509d2138c1ef8aac88db11b41f7853587ce1ec2236c53508da1f041f587ae8a6b099c3bc83eb0eed11b600e826704e6030423685550dfe02b4466446d84da08dc11a80c700be19b429a879d0de611b40ce876b03fe139427587d30bb61f6229ac26d07d61e641f580c70cda14d437f80ad0a7a093c11b85590c9214ac24887b30be217a4358856f09c61fda358c5e90bba185c2ba88028cdb14d43584649846a08cc030828d018e14d437f80ad0a7a093c11b805f0e46185c3f487910bb611b43ef819d0eda13940ff4617840617743cb80d90522192410c86170cd91c8e11a823304ce15942ac801f0b8a0f64299846f03291bfe139826d046a156437b86ff0d5b1bf454f85f10bba1c04384856f09c6170a29ac19f0a6a11b435686f3846a08cc030878f051a15ec2ba87d90ba21f5a358c7d107d61ed2356c235046601841f587b30f161774146857b0f7d14d6136879d07d61e62236c53d0406093c16b8291046219bc30d8667042d031e030874b0ab22ae43a48743018e1cec55085dd0a7e1d3c2b4856f046608d4127827304ce17142e1828d0de61cdc21e84e909c61ce410187350e8e0b5c2aa81a108da1d041f384530e7e1c8c05680c901b208c4536864288db155406582310cea185c3588a5b0e7e0fbc39e40c78e862ae43a4855900c2007c00b826d0ad2148429285350a8214fc2a185450e8a1d3439f87370b9e080c3a782ed0b8a170c146843d09d2138c39c8747035e15b42aa846d049a031c1ef8741074a1ab452d4abd8356139424a4abb8c8e1b6c3404ab98e8615642f885e50e761d341368ab78a7e15a23b9c7730ec606fc3cb4ab58ade14ca559c36506c205cc22b4ab181de016a557c7a90be21f8a556c1af04992aae3ff8a930f252aa6229816a954f0fb4552c7e306ca0d843d48a7b0bd2156c3ff856f0b82170c17c8456954708342ad857b0a652a863a6873b0bd21d0a54fc6fd0e0e17a437b4a9d803e064a54dc05d003e079c0ca82bf05961ea42f487fe9533076c25584c0952f1b9435541fb8ade170a0fcc1f9048607ea54ac40d020d16b62d685210b512a4e106857505152a461068284951f15242d54a8d85b20c141188a8b94da19f2544c55d035211d42484a6b94d61a42543c897116217b445a4a8582720f3c21a4a8387ba0cda540c269037629fe121831294fb1b6c3394a7b90021f8c2ee87a894f3069424a475b8eb61284399465f8dba197a53bc62b0d6f1b4435b460f8c1e198a53ac4af06d1198636f866094bf297c3304a7388260da236ac02f009d1ab628f86ad0dc21b52343c6dd0d0d29c625584be94df08c43338a6d8dca19ba535c6dd0c4929a601a807a94cf1894532c6dd0c610386070824c94c71b743264a618c9e297e36f863294bb1b3c360862c845708ac117830094b70e941ea4a598aba06941264a5785e60a3252ac2f30af60a22529c3930101) (ReplayFast.packedGroup 6 0x1d6a117c061045e0ae416387570e1e1d4c3928751015f02bc21080f51369159605585ef0baa17ac15a81b30ac2036c3aa87a50f5a132c2b785a90b460b3c2a483f501a205fa15ac0ab056a0fac2b286138f5a17bc3f4456581560ad42b085650e861e7c2f687df094a19143d987db06360fd22b2c0ab01b615bc2f585ef0f4a110e39d855b094212943d187a105c3138c23784910486170a15ac1b301560b842b2861708860ad430946458ab6128425287b30fba1f6c271846f0662123a30cc0cb01921f3c068872c8c2f18543f485cd0fc918562f085d51005184e2f486130bc21e541e581bf0ee10f2e02f83ca8c27017c3c881bf07961db20d7c01f002e138c27481ae8bd317a43ef85e10fed17a62ef85eb0fc9159605581b305c2075400f82c303210b860ea82e10bd617842ea85e9003e1594176831304c206422b2c1d5003e200c2b285ac8bd30d9c3fd87f70b5a15bc26885470b4d15063ef85d30fd10b8617087910886098418982e904f706fc3b641b381560f041b28433086a06cc117817b00ba150413d87588a83007c063854b04a7151c0ca422f85920b3c12941b3815615841e083f506ca10d40d9817b07d506ce0308365086608bc54984350aa215043a186fd0fd21e4412e80d1040a1cb406482df0bd21e7c14981b28bd30d940bd84348a8317ac2f785410ade05ec3d6454183aa007c2a0817b0f4a159626381928a8316942a5844383aa007c0c843eb8baa175c3cf43d7874214721e5c4e903f10b86030820d05c109ee3cf85ed04f61f7a1dac01f099a065216bc05d0ff609ec3b142658416098411340c784ca031a13dc4cb03cd09962f585d50bde1eb43aa87a50ade132c2d2425785860b2c129c7550bde1d6210ac1bf0ec905be3bd85e10f09036e06387e50bc61e7a063c5e10bde1eaa055c0c701b602ac3c18265042a05dc3f1870502de02b43e4843104a505be3f1816f04a71ffc2f4817b0f5105be3828253040610c43e483f50a7a05bc39780c901b2191430986690435085613280c701b602ac3c1825306ca1c7c21a843704ae1c14054821504f619a4309864501b2032c16b42158f0602a4129820300c22a4c3c9829b0f760f943ea80cb01b2191430986690429095e1328365086a036c12b42ff878a030a160c1bf0edd0ac629585a284cb099406d87e302fa1ea45578a7b0bd21fd43ff856f04ae09b42d1854715362a72136c4c70649099606d80c70156099438f826d07ea05ec3f187a9155e29ec55285e90fea138c3ff87f10ade15242d184c7093a1fb2136c0db018e02ac132871f0e0a1f8c3c1806100ba00740b7872f056205ec3d485e905b61ffc2b7826d028e169c1e580c084db094c101828f05fe19fc3098669042a02b413687c8856305ec53d416f82de0ac2132c7050f06094c08780a904ca09ec33486130c8a036406580c90faa1cbc0ba82b194f6034617c80d084f70a3c12982030429099638f878300c20994158829b1555099638f878300c2017400e8705017a02a44a8819f936204644e540ab81b6018402e80ab0e3e09940cf82c1028d067e13280db01561c7c0cf820b06ca007c09f84330a96089c1308aaf14f61fd42b7827b0b4906ce17f867d0d02186c30a866f0c8e08c40d980dc84cb036c055871f0272036c055871f026e05ec13243b18a96169a132c7e30f5229ec2f487ff0a9615bc2d341738c321a0a055c19f003a043c05580e9017d02ae087819f06ca10d406d819f0f9202ac21087e28157036c3dd819f0f92082c00f801701561c1413283ed01c60ec40b98aa7155e29ec3fa855b05f2138c2748aac87631f543f1836506c2018402e872f08ae11144e889f502222612055c0ab13810b0616082cd0f521ffc2f487e2874b2aec06e42e185ce0a120cfc0db033e0b5e3ea826d87ca1eea068c06100be0344554419f81b609b43fa87e304160d941b0806107a6067c12385270ab60a3422a880114f61e4c2e784430ffe236c1618279121d09b63f1854f041617942ec8aaf0ffe200413082c30ade089c1e285a6833f036c3f1854f0416031c00f819f04c209b440085cf0ffe0b0c11383c50b5a09ee26384cb032509b62ab854f00be0bb412b8705019609ec2e1857b0f2609b40fc876e84db081412d82610416067416e82310cde186c321826d044e028c06c427b85da13a43b7827b057e0ad43af81bf0f2509ee130831284db0afc0df875e833f0f4c3f1820b0f5229ec55285e90ffe067c382825787e21eea0cfc4e90ede0b6427187f1033e15bc1e982570aae018406980cb07f209b406e86430c3619bc52b8231040a1e4a136c05f00ba012c0b5c3a10125036e06d827302d60fbc3bb416b84e6036c0b58559018e1dec13d85410ad209b43ba87230be217743c08787098e15bc2d1822f0b4909ee139877b07a600741b283b10ab20d9c00f877d04f615a4119823504da1dd439185f10bba1e043c3856f0a66170c271847684f71564290853f0e461e142f285cf0f021e1c17685c309c612743bf42738ab21514133856881b7007c109855901b619b42b4422d815a036206dc0c704a6084c0b585570ab20074119823504da159413983eb07de030406d82d70f361e7c37b853d015a032c1d2878905c21eb4116856f0b8a10f452d86ab0c36190c06c422d8f3614f43cf836500c210cc3d5841f136a)) (q (ReplayFast.packedGroup 6 0xe842888a2b03b612ac035862d0d821b3c25f81fb88f20c820d2c3dd141d05f60e4835a82f3299c03c416f872a024a063c0590125030636d866a815302ac05480c1056a05e2060c0a9015609a40638547079603043fa816f07d903060558269018e151c1e580a902de0fb4060416f84d20d9c1b0805f002e156c2b782ed0b8a07ec16b84f1034a14d454183470375031e06382c70586007c0cb40c1900217643f140a9818e007c0b782c7058602a406085168153031c0b782c3058e007c06080c702de0b2415c80ab04d202a41b383610a3a0c2404881bb0336092c0d181a509ee15bc2e2843d074205f40ba878b0e2e1be4395820505be03d42a8825f019209aa0b7c0a901560ad4063805f04c207fc12982bf048a090c17c821502de156c1b2836109c611b4117825787ba115a10ac257042a17bc13d425181de05fa122c0ab056a09842b7855b0152031c1b3836506c2017c02e801f0b861714271825d08ae057c0b7820b04c6152c1668251049a09142d18511036e024a0b7c2b504c2094c2b7827305a2062c0b7425d81560ad4130856f0ab6170c27180a9018e0344139825d02fd09ce09f826f02dd09462b7855b0416152c299818d08ed05be0b785ef0f42126c3d1416f8fb6126c3ee40af876e14ca054c0ab056a017c054826103fe1dbc06380af05960aec13940af81560ad405487a900be09840ff876f05b215bc063828f0f06080c128828d015e034417c8aa50faa05bc271855705a21fc40d0818b0fda14ec10b86670c3619bc11880cb02e21c12146c2cf057a09ce3af81bf057d09be2a384c70b4502be397878304c2156c3f180ab06ca0d84030871f04e605fc13780ef037608fc121828d0b8a0afc22b83e9086a02bc3e440a981560ad406382b9058e0b2416187930ebe0b040be87830e3e007438280bd015205d416242d7834607d2162c8010fc60d941b0806108b61cbc22380f5136d0b0615a805f03fe0b02139c01d05ad09161b283b7086907fe17b84e9034607fa063c0c704e602ac063820b04c6152c1138365048a15bc54285a6857f1e4c3c485ef0f21091606380ab0416098c2a58189044e0184549836506c2098418980e9048a091c17582e908b60b1405d8139057e14b42d342c586c20d9422d877305ba0b142ea82f285bb1e4c2ea8790858b01843af87e30e5e1c7c14f82e0857f0fec1fa83e3068e2a0215bc1390869031e05580c7056b15641388ab684db0bdc27840c78156031c0bc8269056a09b43f185d9057e2002136c0ab018e05e4134826c856b02ac063817904d21fd4136c2bf07d905e60bc87df0fea17bc3d24179955e05e42f5879e82f317b42f787de81b7090c11a81ba818f05e42b780c706ca007c13684350b4e16b42a380da84db031c0bb83fb04da0f5a0bcc0c70156007c13082b702f20fec540834f056a147215bc26100c22a4c1b28435076a0b742d6426184c229ea063c01f0a92031c21885a70b5a149c2b783eb056e0b121f6c5410bd617543fd43eb87da02aa162c01f0fc620042ec82b50fe9031e2a48061152602ac00f80c707d615bc2d284cd056a1fd41628aae899b156c1f643eb81560fac53d84438ab20fb6138856887d702ac13483b5079715642b443b584d20d941b080610fc61e4c3c1871f10020a6c18982eb0e5e116c170c44701ea27b216bc0e90179031e2a480c70b4e16b42b782dc818f02ac2a480c704d20184549805d05ae15bc2c982e10f220c4c0f382e905e709ec3ac42e184d201742ea831303ce0ba43b942d78a92031c2d282d705bb007c15bc2b70bd6175415a87fa856f007c3f485d3056d0b5e05582c584d20afe1768312818f09842b785a5003e031c3cf85ed056f1f7c15ac4c701b7132c0cb40c7803e17ac2f780c70f4a0754060c4c7032d02ae06d80ab018209842b782b50e861e7c2f687df0ab6128425287dd05c21f6a15ac0ab0bde030406d82610bd61e942b7844284d7054c1188a7d0cb509861f58612818305f406041af8242257a06dc0c10156036c2f4861705da156c13580e304ba2acc2e285c70a5e06bc126425d87d20fb418f425385e605ba117c55b0ade170210cc20b058609842a582268403012c04941b38aba14d20b7c06102d708342bd828c818302ac02e801f03660ad406087430dfa1d6412e816b0c32080406d85e905da0f2c3b6819d02de079c18984c904c206520b7c7e50a6e036c2a8828f057e0b1415b816f0e361e4410180a905ba29bc10c42018eb205ac00f856f04021e7c2f687df099616a42d1825704a5080616385ad0b4e152c1da416b8c2e1fa42e983eb02d61f7a060c2b5036602ac2f585e10baa159410080c10c2a1d8c16382d684031d34399874902d70b1c26585ac8183159417680ab0bc20ad42a8806104ba03043b085e90e0e0f2c3b8819d045e05ac10080dd0c86186c337823105ba1e5410682b7050908060308201040608140b78795057e0a120b5c05f00ba012c0b587bc845f032c06487d701a21cc2060c565015617ac15a81b3003e15bc060875d058e16b42d384cd0a960652060c56505da156c2b785c3056a06cc055856109c603041fa85490b4e0b1c3ad40c18aca0bb42ad856f0b86138c15a81b30156017c02e801701a208bc060854907ca168c02d8511012508be176855b0416098432440c1803a030411785ad0996) (q (ReplayFast.packedGroup 6 0x1b7433846098dba1822348c6dd0d79147e36b851e86b71a5c1ad46838d2a0d6a33ac69306b519ce34c835a8ce31a441ad42318cea08c231ec6730461182e3388230813318f404c40158c160052308c6110029183630680148c13182400a468186f229a233fc55d14f104260308108820b0184082410b80c2042a086c0610219172602f8a528103017c04045c18ab61702145c20d0515171e2ad85c88b87156c2e1410780c2041a038c05d00e114a62ad85c68143084405042278416089a249c55d0925125e2ae8496891f157424744918aba124224ac55d09290f8e2af83e285e714a417940ab8b9602aa03bc111012e01dc03640e7849a039c11080bc8cf310341f6466f879a19b624183248c33102c30c42578712095a1b2c05f06c919ae1ae84348cd31b04369466787820c92331c4790cbb12ac0ed82b88ca716c426e464f8782189e1a6831e80771b7c313864c807300e401d464d83b601a201dc03b049919262bf864788f21312322c1db00d919061c7840708ad18fe012863e8c4719ec311463f873618c634f861500cd18be1e0831e8c43162c215461b805e0baa30cc4090a6511b6301846d0c09185e36f864e8c2b1b7c313434f80c20d3a309c20d14a90d960ab83648bd315e412f45c58b1613022d4c5b903e613ca144c20d05e20a222d2c3a90a65165e096809d018515ee363865c8ad311e425f4565885215861f5869e8aa31b3436f869e80a71b7c31f405180a6000402845418a8210ca2a1c3cd077613a22a0c3cd0a7f0eec293453b8db2190229bc097020114d636d86ae850f0834143452f880e10da293c36909d312dc25a853289cf0d3419044e1832a088412644cd8b7e116a263c5b709e511b629f85aa88bb118c21544598da219e2221c67b0c5d10c608b806a87db0f0421a43eb8dbe1ad21ebc40708b50ede20382d8876b15242d24365813a2a521a9c02505750d3e04e8413020d0c4e012806885770d4c15d43058abe156c22a42f3847e14c424841eb822207aa068c11101a10bae012804e85c3076c03542df8da2194a16ec16305b316dc22d42d78b22165c29942d1807a0d0419c42cf83ea13da15dc2bb00d10b2e1e480be858b162c16242c981d20f24163c09d017d0b160ee81230982297403542c3850a1ae2160c30b0622093215fc211041e008a15ec06705772974260416182c6115a0aec15d02c2093215cc02900da0a3652e84be850b1b04367427d88ba0d7422c427b86be0d8c22b427389ce13841b4425f8ab6171212ec34d0645094e13881ba848b18bc255867b040b1a6c1ad41ff80d206fe1cc81a58c5e19ec353419b8db218820bec6df0d9902a62e580a8829b150c221414b840a09f203ac6e50dc50196202814f01f900c61b2806100ba0d8402f897113d2267c018817d029e289c22d8253029a097c03a810f02ee05ec09f81390296280c4e481d704f2025c032862d0c4a1b0436e86630c9a07441ac810080eb053412f803106c20d9403089e900be267c0be814f144e116c129805d12e210dc0cd80f5022e03dc3768a030b4228ac0ed84ab00d218b431786c10cf6198c34d81d100ea0d6a0cdc90d06ca00c41b0806113d2017c4cf817d029e289c22b814d086a0ea4484845b086e15bc2a485330afe097c129805d12e20d9c00f871300ce09e43168a030d8216843678a2b03b612ac261819b08f207e42758476829b0d94018836100c227a402f899f02fa053c51384571442069402e897100c227a408c814d00be267c0be814f144e0c54139417d806201844f4805d12e207fc12e81bf02fa288408c840300ce1c2c31281370dba272432681eb812e03f20bec1bf006205f409f870a837f0914018806113d2242450182790e520bbc142417d80c227a402e897106ca043c0888435079e27220a5c05f133e01844f4814b121601744b8890703d601d40df8279140604dc4e4802904f6019c535817c84f71bbc13d86e6837f1bd413d878882fb03ec0be419b8dd21c443898075039206fc07d835b14d601aa0a6c03100be267c485806113d2241c1b283610e561c5c0a6814b029e05dc0bd8a270df21e6422d8259060a1a0436d86730462066c0f5876705ee07d213dc259151909ce1b2803106c2115c1e9805f133e01744b88379006a0cac34486df0c4e09740334245806207fc02f899f0e4e07bc51686eb069a017c4cf836700ba0d84049894107420cf401684f1141e12141bc824484bb01744b88025069a25020ffc0310e55034604b806700ef03f45318624806301844f4805d12e20074018810f022204644e48a2102e200ce1e280be8063052402f899f1216241c0ba816d02e21bc438a825904ba1b7c319803106fe0dcc5168a1900ee07fc38880d103d61c640658a8c806301e403e803300622a3212fc05d12e20d940148a851391097603089e900ba25c41b286270c9e019c001802901fa2724201825c80ef05c40b6814900be267c1b3801706c207a417a81f50356068c03b8941012228641b9807d0c6218ec36e867b0d3a1a3c1cd84f909da034419d8a0f062a00d4196825f093e1c3212fc06113d201744b88365022204644e4825d950a288203bc05f133e01844f4805d12e20074012802d00ee18cc36f862700ce045c0888a031392088c05e4245865a01e410ac68b0db218d20ffc05d12e20d9c1b084f309f2) (ReplayFast.packedGroup 6 0x1b0428187b18f3a16ca3d7c4670a0a0e5a3d6c57f08651eae0f786330d011ea633886cb09810bc617886ae8f37101c3cd47a58256103421a47a186c610d20a1c14300e11e7e1e883be81e31ddc1cc40e381e2038c12646ef871e1bba358c6610c2a12ac0ed867500d20ff400286b102151e6608c8403085103e633086150956076c33a806b00d203e400281d28f2f04940ad86ae83870f3405740cb81961e540e146eb8dd61a72353c63b0d4d1e5637f83c90ee704d4074877300e11df6338869c838727dc0e189328ef31b0425486828eef188c353460b824e276a04cc0990c15070e06581c30eee009c4dd477793f2237c471861113fe1ce424081e3021e049c09e832513b627ec1d986fb0806134426984f90afe16cc2b0842c8c2312ac30846438b6e09f2308c509005e0db42d9869f0d3a1a840be8687033612fc3bc82168387032c4dd802703aa01c4087802f13f20db418a89bb024e04f404189db13f6264404b8403038606f40e0861081b30db43ca863e81971e5c1e483250eee032c2408976819727e4499877f07920c940658481145d032e01283c9064a0c54017873701961df43cf86290d42019c1cc810f0f4203a433a80bf038a025400a40cb8e6e00bc18a80250792028c31f85b3021e1a7c34e86a10d0e066c195861b009a06d406980cb01b202fc3218095152e00540e2867107fa0e9c1f683d507fe1e623bec36d0ef91e8e37d84d08f2f1e5c4b189f713f224cc39bc36d004a1e3439b879e8f2f1e5c4b1479d8d161a823cbc9f70eee1e7449989f909f20db418a80250f3e1854033877d0f2e1a8433a87a107311e5e30a806703aa129c3cb866709a2273408f8a308f2f1e5c4dd8111023e1e64206840b0812235c46a86d68efb00bc0cd868b0ef91e8608783fd083a0fb44fd479f805e187c344877c8f3b24cc4fc836d062a0094017863f0b661a7c350819b009a1e7433a81c5002a02944dd479d87fa1e5a3cdc39108ad1e662408a308f2f043c1f689fb023e26ea3cac02f00ce1894314868703361df610b849f0c351dde4fc877d07920c9423c87768f2712fc2a885b28f0b05f425f47778a121ddc3c9878512e51e4e3bb85090f0e250c3c8c4ab0f1f009425f8a5d00d11e36012878b8b661e260d280688f0f14243c2c5b30d3e1e0e0be8a708f03100c33a4657812e195a3bec9f90eee1dfc284896307361a7c30a877c8eff0db44fb477d862624943bdc02900d11de624e86d48eef076c4b147758032016a3b9c18f01891dc631d8204869f059c1a7409b81360932368c6d10ce51cae1bb872a8edf104420787608dbf1b7c25f476d806a0de403c46838d161a0a3b5c3e1066d165e2cb818f00e11da61e487588a4f0e2c29347678956073a3b2c03d068e154a178c2f102151d8e24f82168ec311ec23f85328ebf11c425b86f88ebb187434386c08eb70f043acc33f063d1d5e25584c28eab0dec338475383e207cc12647518c3e1854356467789f612a40ed84be8a3f19dc28f4183830609323a7c417082a1d3636b83248e970f2418f47498dae0c823a3c01b03291d1627486e88e87011c126474180f2299c033473f895e1ba603086e88e7b00b4026473b88c6109a39cc1e300e101f61be814f00f9061e030809d017a061c01147378c2a01a239ac4b3096214ca399c57f07fa10b2398c09702220192397c21703d21214278472d8c3214cc25983688e5712b433a472986fa1a5238bc37d0e2d1c9e1bc848703de1c9610b82150d011c8e0ab80808e3f1054299471b82ae1b7238cc14903d51c5e0a780788e2b1204333471386420c7c1b4847b08fe0eac2088532801718b4312860f14ca002a387c3410e1b1204190470b8c4a01b2384c4810649171e2b785c68e0f05b4040470588de1242380c07301251a5e1bf86968d830ddc36046ff87920c9237ec57f0859070e18a86810c66185c00a81c30201195e20282050cae03f237dc4b309621be61dc83c70a65038607680e08def110c03346f588fe134c2a483248de70f2431346f18a92169a377c5b708a91bb604b811501f90a262be82888dd7299403c463785be18dc03c46e9871e29ca373c03d00451b961b182d88dc70f7419a46118c220812370c4ab0ce91b7e33886ca8ccb199410244a38946013a36ec1250d5d0cb627b827d090a0f4c19646db8306008a07fc40301fd0efe1df85328db3047c014806c858f049416346d788fa120c29946d388260b62368c66909b51b3653184030d9a03f2367ca6308060404366c0110ce11b1e20185368d83121c10b46bd842e136c35ac6690d191ac613b81d28d5f027408346ad804a019a355c3cf06491aa6255867080ef101403b469b805a01e234cc38b066d1a5e01681ef00f51a56016807a8d270e3402180808d0b053c032800900f119ee01080bc81f703ec338400b80f6002c0e74077805201da31fc36d0c7d16ce1b6839a8b530e4c2d442d9871e0b6216ec39305b913361c784cc8aa70e2454143d58aae0f52197c5530b650cb618a832e86530c541944217862a0cb2101c203042d086e101821a86570c541954365824a0d921dbc38f076d19de34286768c971a14325463d8db618f2308c67b0c21199633d86648caf19ec32b463b8cf618ea33ac6df0ce9005636f801481331b8404c46598dca1962306c6d90c191a2e36c868a8ce3)))) (q (q (ReplayFast.packedGroup 6 0xdcc3c449cd8716181c30185670b72011419b89cd0671247e1f78606923b247c091891c898312a427f84c095c307bc005c00b00d11dc6091877095bf052412b400f84f2045c007870a9547088c5514add89fe0dc43c44adb861e04a40bf4ad9878a10ea56bc11f08d3160c15e40a7814e0132197c185004501d6197807508d104fe09f843a95ab140c51444cd880e1332569c39102c60202568c2c309892b3e1e981490899088611080c4959b157c2ad827c8da312b43684acb84320652549c13715252b262c5811b08552b1e0ea84c0958b15641fc4ac389520ddc3384ac185da14a255fc3ff0dc116562ca89ca886710cc1f385fe957b061423b4abb87b21bba55cc4a90981029e0538608956f100c3f64ab38cc21d9a557c20b041e0652556c36d06de2822555c5b70c092aa60dc81b70499042e097810a954f121c45542ef8806046c33941f785de07da552c1f30d252a861c68aa082d307cc0b485c89547027409780bc886f0f0c2ca8618878710dc21d83c30c3100de02f8037057d29de53b806c88bf156c2af816308bd2a862ae855f00860cea490c117023a24823c4c78907352a7e2ae833a94df0ddc3e6475587fe12b43aa461b8c52066c312868706ea29bc30d49f188060ffc4f84a9d8422083408540c3813a04bc11180c28e3f105c38f4a9b8d3e257a54bc7d300cd194e1bd865294bb297434e494384460662159c1d705651b3e08d86ce8ee307744a1429b86fa1dc214ac29b0529036601280d88b2f165c192401180260042218c1dd08611f6e1bc87da8da7056c36946c7822a1b1a54ac39102d20bdc040444d87fe1132173c03d068e061a0acc12502b21b6c173817e830f0394092818700b52a4e11180c484db09b42764a9186820c821a5c34b06412a361b688da84ff04a413f815902092a2e1ff87e2950b0e0c1d14a83890e07bc43c4a7d8dc21a7a53dc37d03d21a5205ac0b5004529e61b78461073129be24e88da94db078c2694a6b8086235a534c37109fe0e6a01dc39b00761a7a533c1db0e6d297618a83ff06ea19c23cbc4130f2d296e206812b07d9295e1ff842c902710a41b786b710250a261a0831e8207040c1444a5587ba0fca529c37d00f128c631b86ec945f0ffc3aa49f5895213ec25f44f58a1216ca247c389071e123a277c4f506be13ba36dc09d0209197e02386da874b0f7c22b4301819209641d283008adb26bc08c894e8a73076c4ff42038a72080a019c13f0065052e2b6814a839b0bdc2944179850a2a62080c1790d59003e32f8a6303a207341ac800f020113761bf84dc8ea30b5c30040338b3a10da00ec01d00651cbe012802d0ea2013a133c267044d11661bc872e8567045c13c806d0566116431549ed8aa21302006c00d00f51eee3dd85b2828b05140ef49d18086008a4e6c3e1091a093214fc37d053d272e27487c083bf077c038475d805e1d742d9444f80861a94227866906b21362371c3890dc5137626e807a930b038c1fc477d806a1b02367c279095a1b3a31cc403130915862b0842a872f1df41cb44dd8c7219a426e434587020d144dbc03d067126c6237848e8ebb1ddc02746558b661ddc30d4357805e1d7436a43558c6618543e7401186aa00441ab898504f2195430781d2930b09e408d810092ef088c0c8434f825e0d3a4b9ca7700d5137e3e987ce889f0e34352869d0cd21a44227844b02920f4c040833b03d2121426f495f88c20dbc1ce49438b1612a415e490f8726010c244833892170dc427f839c8fb30de43ec472f806a2994343872f00f519ce25581d904f20d6c33982df0c1e040400787d0920f0cf418e47d98d0e299401a87d900f20f4c3f448db805e085a37bc33d063d1aee21586f70d75235e19f85528e87010c2a9422d84aa08b2022c0450e85219e0148067034a16ca124c249037521761c0838307c5125e1c7849690a7101c1c4845490a3045c34240f1805a0dcc078804c902b03ac1fd48138d460e620dfc1bf00cd2046021838d066d0e7e286839e8d370cfc18e40218042065217fc3790fb10ab61b983988553103436e429f829e1a6a14ec11d00cd0a6e15482ad053e2202148c29d052a20441488814852b0a7414a829b10a50a96105821105fd0a764098851054a217214bc29710ce21641488860852f0a5c42e829d10a50a5e14b82a710a1235609c82fe919b0dcc03d4803827e167421d468594c629941be86849003185434f839a8d870d8c1ae855d0ab613da03ac0750d851ffe1b9839a8ff70d8c28784ce8fef0dcc4c947f586c60d742ae855b09d91fce016804e8fe300b43e1407d80fa019653080648137031405f820b013500e601c805a86630f8c19883fa8a270e1428983a28fdb12a41b8867082f300b40bc445182920f4c22847e98292115a3f2c137061e05fa3f1c11f0f9e29dc21447df87fe0dbc33a47dd87ce0cda3edc035042d1f6601a832a8faf104c0ad84568fab1b1c059829d08591bb620186ec8fa706941ce47d18956074a3e7c029023e019a3e6c02f06551f2e272864b8356124206ec0dd08d6192c36447c9882604223e3c5710ae60da23e2c13d08690c0616d830084e709cc2e147c386e60e6c353807a84bf15bc12f445d87fe11723b8c14f080a1dc403c47c1880e1efe1c783688f7b0dc4281839a8ef30c543bc47bb8d4e1a023dbc02f0f6b) (ReplayFast.packedGroup 6 0xc7c1d98a790d3e0fac21481210262280a306ca1908c225c4247c11f037d0d6e08f860c86070db41b9836f141e267c3a18a2680a727a404a89410c26289c02987430d06283a029c613144e014c4f481150806286420d809512822424018890d133e0d6c5078093063e0c841e383b9060620942438a2d071e13a459a836886070c544848031121a121423786f906061044253848f06d1184e4f48a190c26267c2f8835b141d184e50c89e9022a184a029c9e9022a286404a8053141e0d6c4cf8743144e184e04189710c1b11841b781be86b702544a0802d06e628c40e2c909121a05240a78a2704ae2acc371405393d22a9c4f489411432267c2f88a2706da00bc18a8097022a100c04a8027012601bc0b6831f02760ecc50181c507a60bfc34483eb00a6185c3ea41c5940627a404b8403012a2504013827d0c2618e413c865105be217c30681c506b52a9e50c836d12821a0e0178315012e100c013808312e2086c3128a630397182433881cb0d8d02564a08aa712e2009c1a4833f1432283c18a802f06da2ccc51087b7145a2cd4341838f144e29e434f869d14ca0e4c4cf85f10cca01ec4f48149024e041c59b809516112cde39c861114551a0e013803106d212bc515861103aa07643418070966b00c41ae8363166a1c2439c81e3090204ec26987c70de12cd61fe8a1906da0c545158a7d94fa13d2599caa712e22424018890d078204f421d87c5064a19ac3e384090dad2a9e1a48a19067e283c06c811f0222288452d89e8951b28b42818a0f13622a9a441c64f144122061d9831e8d6b142451544598fb20d8c22c46838276280a2e4c09114310d7e1af836308b5171e5158a2107fe280c35a858b0db218ac35b842d07660c1e1a4831e83e707cc2e443038d062a32131c20b04c6093217bc2f70b8d08a6183822906050a8615782a111010a4e14982ab0546220a3f8c13d0e711f061a0803d00b514e60eb85388e57175c3e045978a121fc2096c12d0b2d14f618a872a85e3027417840ad8a7a02b2266c16509992b6609c8ad888bf0e4422f432d871e0cb2227c37b089d2cc6256868313d52cbe2bb836895c30d2431747058dc6011c23787050df210442934ac3867e03a41e48a549567104418f85950641294e07483c9058d25d601681ef1199256e20387c48dd70dcc01686eb07311c9601a85b7071e13cc27681e9090a1c9244ec3151585207624f8a8c84d70b8c12d819d01aa09aa1d7c1e3075d1dde1cd87770e79206e19f870c9033078c268426d89da09b42f4477d83b62b8235ac1dd1455136e3be86b509f6121c254837709b51f062e685d511291c4e1a4874a8be3053c3768a610ed917ae02384728217105c08540d180520342053c027014d17661c784f709e216dc28e459588de1be22a1c0170e250ade1e782b688eb011c38283208867101c37785b707b216542194295804a1854067416782ce116a12ac5430f81086e08c86ac826304c40ef41a9835211d424940ad84aa02b410d429185220a542ec88190526206a2ecc2a3053220722e9c5d30bb2224c2ed88b48bb317642f8889c8ba717b42f585d3112d25464ba8951022a256a3eec3ef0fb91f4655986328f6312040c943af826a01c2067c11900cd02861d780cf014119960168a5281f71ec454640f98956001400380fb0fa103d61b980f90c6612ac0ed864d00d60014000800700f203d407b86650fa11ac630a837303b619340358007021e1ac207cc6150c9a001c07c4b2d80860e3419c420d827203a410640fd8c2e03f2595c66503a502f6105821101ca02f21e2c13b0e7108361e280c4821b104c10682110219131e1c784c693a308fc11e81f48e17017c107821113a104ae095870a965312bc3e04b2791f62c8e5918b20964b2c4c0494b21847e08cc0dd8b2096471c3402c8b21841e082c2408194963f020c45f4b1b847e08cc1078b1a821b056c0864a8b88c22a2a58ec4a706d12c6e10581bb03212c661ac842c962f1a7c27a4b1580ba1b9a589c05d057d2c460ed8b0f804a14243c4490b8d3a242a586c20f041612040cb41bf805206fa373c20f04221b9a54ec1db11f507960f280708e17103454e449183ae1c2a191c47907660c8a085c09d0506042a239c47309212b760128adc9513110c035467f8cfe26c454481928d1b12a427f879289b313643464aeb89021bfa54dc7df15351eb6337832508f211f425e86190f592b760ed8adc93d700bc36049b588061de601783770ef11cd62c18aea8d5f1cd435746cf92be1b3c34e492f822227aa3e9c55f07e9067e0cf8117024626d226cc66909b10ef6086810702520a1a05fc7d300d1027e1de809f017d2486490892f02222492585c1370b422b62584c1bd00292c1e08c8684856f101c15b4b058b0e117205ec12501792c0e0758aa2883b107433846af8b42134a176c2ed09e5074652f81d0825f04bc3574b018416083c0c84aff87022bf2270caaf003600fc2704afd86860e8a57dc6870c492be6091811713dd1c2e3aa81230e15039e09280e68ce7101408b867295ef056c12b4af586fa19c255cc58315712bce0f4800a95e30d6c577c6b708592bb62d884dc95d712a427e84bc92ef0ffc213467b844619ea073c09d01cd19ee33d897695d313f42548585023a0af255cc4fd15712b9e08e806c95cb15642ad860495c7)) (q (ReplayFast.packedGroup 6 0x83c10585c70a2223ec45f84ab011222ec0dd802500d218b414285690329171e01b84f911d622fc38588e50f1a22ea2b5c0250f11129649c8917023e248a238c9710b0625b2210c42108e1109608a8958884312942128421114d12964508423113d12861b9877685cb0d9c01140758ad6111c172807486571284195883489431284405849b1019128625084a5106515ee2f085cf107d150e0c285328a6f27e4090811b1365045e4988919022e251226ec0cb0246046c4ac400f83ae003a260c5d5108106be416882f0b9a20c20cfc1af0982067c08f892e898306bc4a8447386fe12a43be4471904220a420f882287eb229424f884c835f0fd40d7894d023625520d7c113035d0fd608e819e865720dc24e880e85ff07742c58816856725ac0ee8a228393047c06c41ad8b661e7417f4159896e0da2065c0cb098211c44fd80cb069a056434f86150f9e1d2c4dd415981960d340468963012227e423889fb0de60c7c4dd83b3151627f4065808d12c61bcc4dd809113f21d944fb82b309ea27fa065c47113f624cc0658963035a27e404981590d5a185434f81c914d629e44fe41c98196258c0d689f91266056406c89f682b3032c0d6809312c611c44fd810f0232047c4ed89bb02ae1c6c36d80e9082e056414341ad9266022c4c8847113f6032c4b183490e2626ec08f87cf0c4a18ac53286b7039227dc0d689fd046227fc1958a030a2611ca195c58308b908c61a4870c839311c44fd80cb12c61c4c4dd83491266022c4c888e111ba1f3c3128a650eda1a041718379062a18a40cd868714c6047c01680250e5e1cf4195819d01a6096c06a83d304620fcc2bd83b309ba27f40a98383080614dc0e483f489bb0ffc22287e28197032c190808f13f213744fb8543090227fa2a1c315064211e423889fb0a862804534868d0d3a075455b860b00e1150e27a8321063e017447188df0a8627f41c785c706d2103c20886d68b8f238c46f875e8a870db434f831508e22afc4fd44dd811e27e423889fb01960c8423c831f076613744fe846107fe29e434f83eb02fa10a408780710e1a07544ff850914e113760658321063e153402e88e311be154c1dc870481970d2419f80ca898302344b144bb880e04f41f6448f8afe1302238cae108e111ce34b8a0088e3193c3ad80ca85670c9c3bf864f13f6047c0df886708c2119c27c8503010e27f45018a01132212bc39241ad87020d0c47188df0746023c4b181ad13fe095c15941ad8eca24cc01283dd0fae276c3718553035a238c46f84b908e2214c13e845513f605940b883fd019e04640228a5507f218ac1d985670d6e10b42c18a0288e3138c28b85bb0bf226121faca650ce201e41fe87e881a300d4360850301a10f4602788db093e16ca1b2c1ef09b90d7e3b682ff088a0e62181c5770b810ade28a8afe85670e2446b833f0a86011c23986e2855b0f2440a427f88c61f8a12bc511074508963278a108427017c1c98a7483cb07bc26d41c587a20c920afc38106d103c60a081e480630714018409582be05945544031842628844b8803113921c4c50c803113920254513879713d20464078894101b22b0c507421f895e1efa109c095144e00c415b89c8812b00c44e480950ed2283a0f5c04b072a1c020e5c7ed1215025604a8971038b00c44e483c9064a00c43b989c8812b025450c80310e26272204ac031139202544cf80e9006a0dd418a83c9058e27a40a7829b0eda18cc53286150d3a03c44a0821b0d5a0c4c1cd8a21022e12ec56c8a030b4228aa078c0310de6272204ac08712820dd4078839b0732025435a40f18062272407483c9058e27a434f869d0c2a1a1c35687cd021e045c1e980c514060fd4112821f079502560438941004a00c44e48461144208341b28ad91616084c4f4857f0566280a018c031012a220a068c79d0ffd0256018834d064203444f48095144e056c484890d01e20714238835f0aee1be20e2c0d113d2025451380310eca024450c834d0dd2146c54640f18c4e00c204ac09512e200c40488a19069a220454540d1806217240188087133e0d34201809512e200a418187cf01a218940e28a0f062a00d40784095811a00c2029c73114c20a7a018c031144202543174031883602544a080530116267c01681cb141e023c4b8811f0f9e18945328a63055a00c412b81eb0cca27a42098a2684af0254045899f128205240e289e904ae289c53d80950116267c4a08031091e022c4cf81c513d2105c0a48257144e0d8c047897115fe13e41c08909121a144451585c70c1a1be4244833909ee006413f85e88c1b198c483403187022424018890d06d2123c25b84b50df20c7a247c6971459095e2098256855b0d441fe83ff00f22b7c51341cb80a6022c4cf808f12e21f3c31281cb07fa0ffc51383830fb1072e04a888100a62504045899f005a0c5404789710f9e18941bc8671094e009c53280f113d201e434387e313d60cac51684450dd2289a078ca630806025c0e54053812a25040138a19060618345078315005e014c51383ff08c2123c4b8831f01060ecc4cf80f1055a1a7c34e83eb0cea2994214807b014a071c3044053812a286418180530c1a283c04a89411212243418f83c707721d143db8a2c8c1b025450c830300a61834513841315ed183650c80950606014c1ff84610c1a) (q (ReplayFast.packedGroup 6 0xcb22c7c69d12bd07f655c855103f9153e1a6870c89b7134c3e3854e886f185458b443583de12b426d406580ca1c5a1e1c49d0fb5070e1e184370b1e070c21a477d8d0a1a723bbc4af0a1e1a6a31bc86b00de209a07fc63701fd004600882ee8ee7142c2c289ed0b650ede0178407076e1bbc0a483d300f208543e64245822609122f1c7a3064914d62ce85e2809f1a7435086870336013a219c367086510060ec861087ab054c200865b0a6a0f52310c1230c4116961fd85a507f1165e0f785968ecf14241cd869f02fa090236dc6150d3e1ef22a7c193033206142a7853285ef0274011420989d60bda092c1250db5081e10382090c111d7e0a7837d02321d02132c54f04c91d0e03084170a4d16962a685a48e7712ac25e421786da085c2d9473180521324036472f888200c229fc3490a250cde29f8606866b0e0419e833708ea0cd21d0c3a10a31085e3ce821689e3068c2784725947a121c5274705943a13ec50f46e9935e032c08d89c08dcf0c3c30346c18ab21f4a35ec27913bd1ad60eb80ca8d6328142438a16849307bc4ca42398472092205ec31501790ab61a682ac85430aac15042ed80520bb22a2c38b0a89095e1c28256808f0e2c02346af95ca273234dc3790e491a360148ad689c3010427042ed83ba2ba2174c2e905d9157617481f4815b03240564237846e29fa167ca770855091e2ae82470496156c16746838722017c0acc41102b119c64ae8953022a25f2330c3c10d35189e0ad87c88c271434018460d8b9e06cc276460b88c61aea2f4c31f06420ecc23c8ad10859136e1bb86bc884b136c21289688aeb15d42d5416788260e440b345e3878210ea2f0c80100d509ce59782728657067c19545cf89da06ac27945cd890213421f1c3e310ba116a0a6c3f3029a0fe22e4c55f1589171e0f084d48b8b0784357443988161f1c21c456982c605fa05fc373017d152e45688af0bc6224209fc3c1027d15161a38489136d14fe27186008a6316c41bd84d9890e13644f545258abe157419a44c98992136e088811f13c11326088810f07da0f0420584090056234c3a64497916a22dc2f18896891b186429f421f8ede087a0a0c14103bd11061ff85830e750ed62a5822687631f1c1da439f8d3e1a7433a8a65088201e21cbc40700650d861ff8af4867311841ff8396820f104c083404f805e207402740f988c20ffc409400b89520dcc0ed81ef0016001400080f90ecd0b9623084de84cf0274358424f8eda1a9c27a4245853e053c202809701fb03f43194047808e123419c4241895607642e2423f8d2e08544f5423d848a1932116c467073d01d620f85cf00e902b6056824f045908ce2088454841f0b341d842058a8a099a0fec3710f5d06461a98788817b12b41bb8204810b12a41bf8204809316dc23640378a7a1a22015c049118a2c7c04288eb005622ec01b88e5047e08cc0dd873703aa2c02024c037047e09040158073009202145924037805602144758b27047e08cc28481bb160207542e4808511d62c9c119823f005606ec58081d50a1222ec45f802515c61c2c462402b805602f41688037057e064423c8055155d0646472823d041e082c17281fd03aa064211ec4ab164d07f604288eb164e14243c94037810a23ac5938509017a00dc0158089047e08f41b387ef03ea07f2172c08511d62c9c28480bd006e00ac044823f047a083c10881f500aa0afc17287ef03fb13c42f040bd8a6208fc249808511d62c9c01b8b15117e076c28480bc805714c411f836109921b9c015849703f9132645d808511d62c9c26488e5071a0e2c46285cd0b2d132645d808511d613241c987b7120513261938361093708fc1208049057d07f61b0808511d62c9c04480370dce07f4015838f0b9a240c27f849a80570d8437388e5057e00ac18a808511d62c9c01b88c511ea12ac27a829b0d3e23443ef812b11e107f601b89d0810b022411f82330482024445d8b21037623ec58081fd03aa136c26488bf1626021457f804889b7022c1c28091047e08f40fa84db01122bf226dc0890a6208fc10782410422124c02482e509e1132648184a909f61e3a24dc5e110fd022624d808903aa2c3224dc49b153a022224dc08903aa08fc11988bf160202340dd434b8722058c1eb4345867e2cb2179c31506ee2cc2044c5c7011602220fec479047e08cc1a581bb155d02262648569118a0bcc45d802d0112240c0fe88fb09520dfc27c85cd00f61e1431942f38112173404481fd118a171c48188fb05e60d1426d88e483fb022411f823d03fa171c29282330a2a0bcc1e585cd0742126a2f0c903090e23922e6c90303de2312264c5c701120bcc119823f03760d142e685e0893721e4427887b0992126c43b45e1847e08f40fe8903118a2a0c47245cd8742171e0448b2709721462146c89d0c49022659188fb0b8e0a3404484f90b9308cc11f81bb11d6020c462837307362abc34f84790f05171e0478088851b023404440f994be2332044c5c7011213e407c88eb118a22fc45d83730ad503e62e38b27011213e405ec8eb118a22fc1b9828d11ca13d43c5869f0d3a00a43308a6511961db405e80f911a10a361a086e70642018423c88d109560a3407a45c7812208cc11f81bb0a2213e447d88bf11760c4c3168285095612fc2b4c479155d022627c823f0466) (ReplayFast.packedGroup 6 0xd341e482cb018a09740c687748077015c02780cd0052013c1b685090075033602b84f50d3a299434f850906da0c5432789c1010e2624340876d019a06b20a5c51f0295063e170804e826b0ee418f40578c9e063c0df810f072a153c09a84d70a32013c1b68327090e140c3da80010f12075433f88ab00b2015c33d8538831f153c09a804f031e0344043898b023e26aa0efc123019506fe09a818f809e1ed43de80010c6104d62a78a290a9e013c09a818f023e04640ef41358402153c09a818f8c9e287209ac04f037e27140758539009e0db403585e10c4a185427c818f026903ae07581b4837f013c1b681bf10ce1f3c23084f90c4a04d609a8a228403153c043899a818b0f2407580c483d7133c26984f903aa17820efc12313ca271458180ca834316842e340d38df216f4119404f872a0194027807304020682057c66f064a2af4057404f81a601944a4804f04aa017c1c9802b07820c9423e866f00ca142427a869f02fa230430c8b1d0f59068602780650c9e245a069c04f00ca1c544b6405188c225da027c04f00a201940f5405180a2013c032836d062a25a428484f5049e06b43dd80cd0d3d0146032821712d9013e0d0804f00ca25a412a806506da0c5428484f501f61a7c350819b03be12743ae8051004e034c4a781b50f1d077e0be84b909561e0454d84bd12b225ac3698470836b0f24549404f80ca25b459381a100ca25244b484810dfe01944a782550e120f1c38683e50772120437f83ef00ca009c46081df004e0954032850d009e00c453c81b512d5077e03280fb0eba12140d881df04260e4c02f84af09b614cc0f08417028e0caa0d0c1a105990bbe2018ac8819b0b8c06684ab0dc21e0454d83d484ab019412a896e821304a4141810884ab095404387b7059b019448b429b87761c2212ac06501a2252210bc48109ce245a0f6c4b30ddd077e2588abc838f065c11c8262836b058c32141a180ca021c4a4418f86da18cc344869f06bd054e06c8a5b099105063b086fe81fb03f43b64135871e1162089c58b16320b1206ac6e5098d029e01a8a650d0e01ec196876c80cb01940a081330cf1019603280d5014e049c39c8a1c81ab019409380a7026a023403881d51382044c49c4015814a0052053c08d05de077c07981350276020c093873913fe266c01a87b5138a048449e88fd11f228a4013818f004e00d41b6831507361eec10b875d09421a7435081ed034206d406a8a65033618f403c865b02a603e419c81c7014d08b61ff84610ac2257a0c7c50d009e00c453c86d314450506032866708fa05040c78065028a032c469802b027a01c40ea84ab0ee608b20a0c0650282020c463813d00560fb41e0840908161d320a0c18f028209540138065027a01c40ea861084ab019409e807103aa00d4046802b031e0c5412a893f095229a414d869f127605f41664255811a22f401a805d062a12ac14d8255127508b60e1803082830194046818f097204d41b68449006a1ed4284824f035a05240a783d3028205144e389c3027a017411642cd891e14ba12ac25512b508b64ad838f076e0ec4297418f964e019409e86670cde1ce423e88ff0c320fb20a0c92b0c8224a2032c08d00c9044e013861080930564024406580ca077c0c78939004e04ec20080ca80cb077c4f08b2703be063c50e81df02820f1404b805d072a23cc06587390e121c3424081e3022605b40328a1b0df60f1c1f285e314da09f43bb85f50a35077e166822d03be2794177c36d05bf04ec3c741df8276032c046809706da0c540ef82ef127908b639c810f045a1c241d980f913c6120438488d3005601741e2808d010624b44c687b70df60f1c4f3877714d908b60f1873900560db418a8709094e1a7c1cd822d09f200c40bd85cd15ca1bea0efc02705be18e209dc13b03bd129e20183eb0f02129c25b43d18a122b5216fc02f06da194416f819b0d161a8c1e8449f893e0e6a166c08d026a0b3409a89230f6e271c4d7840306da0c5425f8a7d138912fe09a805d0e72078c24084af021e04ec37a8a6d05921ddc4e144b78e721c24240810f07661bf45364449826a0b36041898885931df453c4221895e05641c784d306d20b342cf840f0a86065a0f2c7b7143d063e09a89c082871edc4e341418106265a032c03500c904d609a81430d56063c10641358106050409a8996828304d41d780830282032c1b687671335071623c8a70826b04d41648aeb044200d402e836d072a0c5403881d50056287447984f5049e1f0c0f284ab035a085c34f81e9143e19d4242817d089212fc50d84790bb2056425a81c4820f041c4f242c9826a1bfc038847903aa1e1c09a83af006a1ed41b68a2905920e6c53c822d09f212da164c36d072a0c5434f869d14ca1a1c34087db03d212141648a230f2e17642aa89e4859300d438b82c913c91e3e3b380ca8443142450e409b8442026a25bca23096e00c23bbc77702b2169a25bc1350d3616dc1b184b703be0b640ba846c8f1b297453c4159871e0562377c41106d1155e0f089428aab129c3c04107813a041c51142158d360d8c377821505b10ca62aa8557065108561e981490f9a08543b643bf871e1fd418241c5864a07141df478b869a0b643c2c411081e1d2221ac03508691e0e1c7806908b218923bfc50b08ce2a5a196c14903d2))))) (q (q (q (ReplayFast.packedGroup 6 0x29b404982130042156c2718579157a14ca010c4af14da024c01d881b03aa07840f981ff04ca2a040bd8175020600840d78105033d07fe0ea81e103fe07ce51d8a3f12f62904501861303e5086e38683ef0e1107ce091836f0bc1040e0f082130afa040c14380db0e8e07ca10bc3470d5d085617481ea81c300f41a38ab080b70e2c01e81f5008e038402d40ed8372087418680ed04e901161c580470a4a0112106c0db047206ec52c81a309ed07fe0c781fe808b01143b5824c8393036c13481c880eb06b4106884510c601d443440ad90b2201443680ad10910836153885b108601d442a42078a96081c45985ed1129081e2f385e50bbe224a0c7c18f1422118c509420184c200c20d7c1af0af6130441e40e780c2027432f80e683ff125c39588b30ba2224a0fac55f153d07ae2e781f509e5034606889f8839308e40e481ba83cb0be417a84f28393296427841c18a922ad20dec1bd12fa04844a941bd824604744e740d195f203444be41b58ba62a1c45685d7112106960d282970542221c14c888a835b06b40da8889054622520dac2af055622120d6c85710de0a9c43241a585fa0a4c14b40f9824203e40d0c3b30eb101460288a78833b05942df827c831f11942338a1a8303049c038415380861c8a0a1c1a5043504e61e9844a825f0484582412582361a1208bc14f08c21baa085c3470d3103fe23083ff0aca257a07dca09151626f207ac36f06e6268a028c69f07d6014206cc5a1027d034608d895c818700a4573403b8e2a00ea05cc15702fd015e0ab8124807700545088aeb00ae00ec0318073016f153c0494057805600ec00a88ef137e015c02e83c50e72049c4ef85f114260e3c10f81e3013102d60a780fe8077005401d8aeb137d026625786f509a2134c2878098807700544ca821307fa00ec05a89f902461f3c31586b709021c241d9842d0afe161c3fd8030816b00544ca88ef005602d40f0804e816b00540438994809f0e4c02f8481095e134c3e3870907721be402784da80af08c402b40a580d21bc4384409f80c20bda04dc18500be13841978195016a02dc05c809a81331f1c2d34057802a259a027c23901b6061423b848b04c6065a01dc0150076265404789488077022c00a808312cd0056027803b14ce2c9c00a8057003b04e407483cf013e0074360866b08721d3202bc09900ae287204ccaeb002b005402780a50132034406c80c3023a13244ff840d006600ec3db850d14a1036602b870481a30c9c01d804f00ae18fc07d84c914b61c92052c05700761c540f2404d8536171200ac0570076013c00a84f9009a02944e980d90e6e143408789d903ae14d44ff404d8e2a01a44e080cb023a036200ac057009e00ec012802f06da195431f839b0f1206c434f86a103aa066c0268015138a02960a98a1c802b0c5438a87b11382060400a4069895e07842e64057862a0db4027803b004a015c0688068813300ec3db89d680d3013c061811f00d2050c01d4069862a0db4027803b004a01a402bc05703b612ac32681ff083a1892034c03b009e015c091806900ca032a034c04f00760db403480a501320e642338a790f9e00ec1b680a501320e6c27c89c3042a00c2034c06901a3013c57580c3024601944ff40c380ae00ea034c0c309f201a2061c03b009e0724027803b138a12bc0d685cc80d32c9c027803b004a0db432a863f0f1206c408f811903aa233c4d789c5131201842408709095e084c1c9841509b5019607481b48077030c27a80c300ca01a401d804f0d3e1a7430a8a650eda05240ce8923055203d2061c06500761c5449e406580ca01a4068803b127d019608584f5021601a401d804f00ca1a7c34e861514ca1a043b681490342030c1708267022d030e0f4802b018603d607a892c8217042c027803b031e1ad409785b309f201a449c8a79037a00a43c1893a831f04bc01d818f127104be0d0810b80761bfc240893c818704bc08580c307561b0c07b41a18d3e185401d804f00ca06f401484a500cd0676014864c81ef1b5c37f406980d2185434f84f5007624f438a803b127200ec49e804f06da01a430a869f01ee18ac35b803b09021c241d9891b0196048c0ce87bd127d067625782130e6607aa07bc0690c2a1a7c27a80690c2a1a7c2d984f90076063c49c80f71279063e2d984f906da0e6401d8467127a078424084d50b3600c207bc481034101a601d804f00ca0db418a80f7031e0b8408781db00d21dec002819d038219bc1e786ab07da0a94074847d0d8218620e0c1170382247208bc92d0232045a0e0c10f0e3602740ab83fd020a09dc2558b2a833b00ec0278921124a048c52d8926831f03dc027818f033a1dec0de803b044608340278939023212ac496878d0f2e24ea0dfc119125906760ed804e831f063c07bc03b127a067401d806501ed06f601d892281ef03dc05187150949067601d804f00ce00a449e80f789021bfc49140a5809e00bc1b681be8133013c18986ad004a00bc1b683150d3e1a743508a650d0e081c0cd86810eda0ca43e682eb009a067406482e304b607040de86750c120e9c07b80a5013106fe31286290c2a1a1c0cd869f11b6127c17541ad83aa1cda066c0e91545015e06c804e807700ec02b810f018b03940624057809e015c0d680cb03ba03320d6c0eb0075033621b806a818b) (ReplayFast.packedGroup 6 0x39e1ff809312ce039c0cc8a0481cf24dc012831506ea08f206fc02f00620324112896701be021c4ca834107fe0c3c477802b032a285c25484fb00ca26fc08f87cf0c4a2c1c57a89df02521c7206fc967140a01a61ba80ef010e265401a8065137e047c2f880290e82277c0a48ada808b0d74019402f80620324034802f008a037c00a875b12c9037e3ad81db002a0dbc587893480d3193c0174045805e032c0228a050332259c4ca806914b6277a022c96701960c541ba8a5b0ce6277a017c02f00560dbc0658015008a23044b4896507fe162c2308509073a08b434f810f09ba04841f5894f084e0ecc16380df01ce1d3c178404586de032c0ed81770a1215ac49c8087132e032c0bb806913c2076c00a8a070a120b9c4e080290ef602fc3168045050a287c4fa8479152100be4b381db01962844091806b0c4a298c1ff858b11de00ac0f68087126e00940178a05067e0e340218b2d10220f840f98a170ed2011c4df82c1032e1c8c349871913bd065e3a98567032d07ce27d8770805f0094314819b0c4a1a1c316828506ea00bc30d86d50ec613120f6c96701962844091858b03b601ac31586b714ae0ecc31682850126097423c875682ef076c1ff846102ed077e00a80cb140e06bc2c5822c83931f840e5405b9552016a034c8510c4a10c2022c0ef068200f41c586990a8a011416883db07c20c442b3833100d21aba0cac03d0d3215141ed819483830cfc45241b5827a01c40ea831b073615440da41bb800e2a6a0dac3250c9210ea022c0ef069a172401e864f0716151434c804507b60c2c2dc81950d5e11b40f3857110e60794223884683532044567869283232b940c841a38b160484116419980be0cfc190831f090604120cbc60704121812034c0690c090416550870b0209065616b86ae83231abc408890f07b60b5a0bbc12312e618820aac59d0dcd04161c6804310222cb43ee83e908de04142d240c99426288c01881950192055400a875b1411055651185090276288c50d89fd002a282419f8769138604840ec86368193142400a8a09032e24ec4b580151412009419f809300e603244fe81db0b160642064c031051e0c3c032888f138608a408f867d104e19640b681771096202406482db02a90656511808d005625ac00a8a09032a065e3ad8a1a832b021c4cc80151412142407081b9032a002c5124195868200f447b85450d3201141ed830b0956085c16282d713f904163e385ff0aee04141b4418387c20b0209fc59d027d05862d58a8f0cd902de2d885cb016d031e0b080c712ad05862648987022a258209cc3030b8215e41b440fb871a010c2d8836f08ca1a7407d844f0d2207a4242869308a20cea05bc8b1158208bc05b820682070d4435d40fb871a010c282846506f616c4352869d089e19a434884850ca60cec1ac813881eb174c0da80f50bde177445c40f5836a174c44d85d5113102e630980b881b7229444685db1151031e4ea8119137102e62808a16816f14a42e082350a420f2a04cc3d9013102961ae826c81370ddc26c409987220582034c55b038101661be839e809f007c2ec403b82460bfa010c0f5146a0df44d0401f8972206c59384af0042007c287803b0bee1204027839309da153c57581a903922b2a027c48109ce016201dc54f009e12bc00f850f0902206425c803b10362c9c010859900d2036c11c85f304e2094c52c81a309dd013e01d881b09722c9c010801f095e143c2408819009e1664034c70915d60ecc30285b701f50166257801f0a1e120440c8092809f153c25c881b164e008400f85f30ab212bc28784811032166c04983930b52173c27681a90926026c1028194803f007c25c8b2700421c24027805f0726084c3e3842f014a132c0438058809f1c5440d8481003e12e45938021009e132c273805989022bac10c8199032e09a405c823901b6060a027c0a500d214ac2b782370926040a00fc4b9164e0084240801f071e013c02e873903c62ca40f6820f03321c3404c80590171013e00f848109722c9c01080b700be1a0c59480a50996139c25c803b10362c9c473804e81330e3c1108098817308ec12581ba803f007c39c813d095e120400f881909f21ce408784b90076206c59380210afe07fa00fc7150e1a1c2425c8b270042007c05c81e10de215cc10980c68173007c24081df0a9e0e4c25c8b27004212bc06d804f04be08ec106401f890212e401d881b164e00842bf84af03e613e426581990f6206a405c801f0e72043c0ff40b98b26168435580af04760ed200fc4b9164e00840f984cb0f62007c38687090902066405b839304261f1c1d5820f08320fc405c41ff940a28241168a0683e7120425c8b27004212bc38481f300be0e4c10987c7085e02920f9c81903bf139c0494021903612bc010838f03e6077c28785b705d218343fd82dd03d5077e2a781f3004212bc0ef86830902134c0f08a8102c62b343848aeb0df209940c2819483e712042738021095e077c02f8b290e1a1c242408aeb0e7e134c1f88a6d03c2051c2b441df895e077c536809283bf00841c784af012601741b482470edd0086010850f095e120426740218902139c01041af92ca077c50340fb940a259407d8a06820b156c2bc8533075a0eac1fb41038aba13ba010c7150e12120425784d3099e0ee41e38aeb0436)) (q (ReplayFast.packedGroup 6 0x166065853900b100f607287c1071600f40fa83410d32011c04680cb01121d941f083c9055a0b0412e80590bf6062c0c6853912d606b42308968814f007c02d8341011a032c01d84f9142228544b3858b03b6048c05389bf0052030c15e862d0c560d6414286b7098a0c8c21640a78196016c04689670246007c50a81db00760d0401e84f9030e029c4ef405b80b600ec03ac54f0a31016e327803b0146007c27c86f300ea1b4c02d808d0196067c00a8a0b140e25944ee81db014f100c053405b8de6032c5088a1500b6277c201808d019600ec27c896703b6029a03ac03b0de613e40468075019600ec27c896714222854509805b03b60ffc0534075802a282c0ef8a0880b702340de405981c206e4044805907c20d3402d838b05a2139427180ef0b92011c160808d0c9e01d40f38289078e0f9c11383370aea0bec0b6829080eb03bc1e482ad018a09742fd816d031a062c03a80ac814f01ac31586b70c5a0a1408980a70c4103ae1b687f6817f015428c40a986e2267202dc03d071607d402d4055861e00f41c581f501120d1c2a2805901c226dc3e583db07c22aa427180548147147400f851a80ab0b5c19b85630a660a0417d816d05a6062416a403b8a9e193c01d80a3142a287423380a9010e266c1b9808d12da172c30984df00aa27142c380eb019502a608580a3811a193c01d80a30a16021c0548765031e01542c18585132e25a406580eb138200a405f405581c2172c06e88af056a015206ec5ad115d02a600a850b12ca281c4c9846706e6137c1ce89bd0d3e03ac30a81af05c1028e05185070075028e01d8a110b06259c05480eb137e028c3e740a98076160c2e585ad13f2076c09188af00d618b431582850d6e029c089405581520d3407785cb036e015415f85c907f20fec1f083c7010a168c2b780f481ab047c2c186d90d1a18ac1ac8aee814705e4316404b87fe09fa01dc08d006200ec25c8b27020a0d34190847b063e03bc2e486f90b6a16342ff860307ce05d413e403b8076041405186f30076041400a804b0eca2592025c0150062021c02580ef0eca26f44c9802906e6193c50387cf0c4a298c06a8a0d09fe1dc40658049061e03744ee40d58eca193c50387cf0c4a298c014808713261b4c4ee86ed0292076c2558af301a9037655b86ed0e060c043d340a78766107c323825c814700543b28a0a810b0c34184824c807702342a7803a8093056c0778ada8007021c4ca879713be100c1bc803501ca04dc0bf814901fa000c3a0403b844a00ec08280ef010e10f402581f9006228544b38a1704920124147830f09f60212024c9f902460122042c87d10ea201c23582590d9203740b9822a8093285c50a89f9009226fc01481f28093076c3b28a05062a021c4ca879713be100c544808480770414043838f077e00ec018802b0b6e2844266843303d500ee08283bf0eca021c09280310b6e00ec1878aab0ac600ac02480a30f9e1894502899506f2029a051c94b0d3625e2024c363157613a201dc10500621b4c09280a30836051c0f389f9083604140248a4d130616b401d4049810e0e3c2db812d06c60b641b3841b02ea0122096c1eb042a079412841258de626fa082c54f001503264ca814f13bd002e0648031001601c450a8177142a287400a81051415027620b8363013a017447f812d0f3e11f4197818506420ccc23b410588c20ffc02e833f0ed20c8418f89c50a9a0ecc082899b0276032c090842903061acc093812513c9060e19f8461104501c60058071142a05de00a813f8eb6282a085ca15002a282a038c0c90062002c50a8a1d08c225b41b7802b002a282c19f8071127a024c021838d02161c8c0d489e5052a1afa085c33f10220f8459688ff03560b040cb83d1038101c600a8a0b006223fc03886f3138901c6077833f08c20ffc1b78029023e2a2c26f86bb07660f442bf83f3008e060c10b401183b2004202cc03d0215002e005803100b20322028ca790d3e05f41f5846107fe10ac028810f076601c419281d50c8d016609f836f00ba02340bb81b50eb60cfc49c8321063e0f1c0828997005a14240c8839b0f7212ac02c41b586de00545038195878218bc19285090369064628481c082ef04fc53c869f02fa04ec0658509048104fe046813b11de00ac09f83c1027a070c23e8324827f24dc0418995005a0df40658a1107fe162c09f833f140a0c543ca89bf004e17c44ef818103aa1aa4365861d095609040aac4a3098504fe0658a110b160ffc041899506420c7c3a58479076626fc090842d0d721acc142812513be06040ea875681bf13fc0e4402f895606ec326400b827e002c06480df005e00c40aa8177067e05544b4846107fe0c3c01580930a1206440ff41559006055402287dd0086024a0bbc13f0016032406f802f00ca0cfc1b78177162224e20bbc031061e00ac04981910a1205da09fc0df0332032406f802f006204fc00a8a0700ca0d6c4de400b8192037c017802b0062002c0f6864f068225a41ff84610a122304187819503ff1f840e5896e83db0324018802f01be002c0ccc01512c9002e327802b010e019400580e6817f076c05f400b86820c3c07785c9032a14240bb89970016287a0bbc36f07fe118426f81c9138d039e00a836f140e26f4230850909bd037e01780310192037c073813f1421) (q (ReplayFast.packedGroup 6 0x23cc015804480a31c54505403b800e265c01d8a1e809b19bc240804c808f1f4403d403d87160cfc05683210a4a029a019c1db06a615fc2a0402f89921972003c033000e00bc041803d117a00ac00a8045126900f649d8461072a007c49e80d312360dcc00a839d126a1a7c30b803d125a053c3768769124500f61ca801f127a034c48d8373127611841ce869f02fa06040ea8015126a24f4069833f038a0c82017c033000e00bc48b803d125a04641ca801f1236011c49e893b01a61a142c7402f922e0e5400f893d002a24d4284802f00a100f61ca801f122e00f449e841b0f2e1b4c2528923006200a402c403d927a24ec069802e800f00cc00380830079011e0158015009224d201ec015126a24fc01e891b06e202fa003c033127e245c0b78047127a015c496840302320054003893508c2014202bc16f002a24d4028816f002a24d41c68153008624fc48b841b08c20ffc00380570949011e019816f002a24d4023805194d624ea023c015126a24fc3b4841b094a140c057403d818a24ea019c047007a0144041801512ca00941ca801f1416239c015803313ba046406780590c2a00c434f805b02c60b743418643081e01a63a686d707ca0c8202dca0b1412034c4af403392ca00941ca801f1416106c02d8aad1412034c23081df019a00ca028c047007a020c00a8965141a00940288015141a259402f80690722104c0388add141501c600a88e700560da437d870880d300545068a53002a2824230837100d2259201ec047007a01c41ca801f01d6005416f8a0a80e3011c00a89930076283201ec047072a00544c9896500e2007c01e8a0a80b700541ca801f14161b4c3cb803100b626f2038c01512ca00944c980eb141a01c403a805180a2277203ac0150f2e26f43e7808d0c4901c600a8a0d12ca00940168a0908c21d7c4ee8a5300d3140c01940518db6033a023c05100e21da419f8047121e20445968a6b013a020c1ca802b154205740ab814907b60f841e9801f00f201a4042816d00ea002c233850d105501d605184e30ace1d42034c0cb00ea1a7c35f806912d6288c1598509004a0e6c2c582ba813b01c419f881107c2011c5968a6b072a007c550802b0d261394275800b08ce143404e808501b502762e580cb0b0e027a03cc41b084a15b203ac4dd019618541f586ad12d625644b6846105dd01c60418075013a29ac1ca84b90a32142420d80710b96119c2c1809f00ca01e41c680430e0e20ac21280c7138603ec3de409f8836037204ec07514d60e340218723072a12e428c8509083601c42e584670b0601e645783450c96148c158407580f2206c4b68a2900ea279203cc39501e6055c40d896d07a2146451487bd0d3e185435687cf021e048c4e2810701960d3c07d807080af015c04f81a703ed01460548395003e01e44cd816f00a2263401585090276032c08d858b045a030a028c127072a007c4cd841b0a1204c406580510b1626643cb86d31312028c2d68121107101e60b780790056012404e841b0f2a04ec06580df02421ba204ec395003e00ac4f281170139037e2c58373072a007c069822d0022278a03cc16f072a007c03c837305bd0146065858b00a1034e1ca84f90a16002a03cc02b00f202760248a2280f300b41b98a790d3a04ec53280cb00f2052404e80f913890276015809d0db902a6054802b01a6267406f8049133226744cd84ff09520e5428c800b0b96160c2d88a9b0ffa08bc3fc40df82de00ac072898d01860f1406585030d9d034e0b780d301ce00ac02480e1072a14644f1800b14462894201846701bd039e069816f0056060402481d5072a14640708395144628940fe800a81c30e5428c83d1087a002c01d8a290b060142069c16f00560f1406580e701a603b402480e081db046c16440e782de03960f1818081c300ec51240d38076279a062c02b0091030e024899881530dcc05440bf8a0602fa053c6d709061d0a017c95f0d3e185401740498092029a05fc95f0d3a003653281ef001a1d52057c0ff07661c22003c4ff06e2072c0038a96815b0cfc09a40a7867e235c23a86e2811b29944ba407582861ef2034c36f08c21132024c38f00920cfc292405b823e0166233858302061dfa02ac36f1621012619f804707160f74371819d0912038c0698a54808b0cfc18f832100ba1b8c0ac8594807b076c1b98b0e80771a5c35387bc8073134c2cd80a28067005426f89bc8007000c387803b014602fc01e4003806602340cc8002806700ec03a803b014600f402a8087007600f40518089007200ec01e80a30066000c07586f3003e13e40228a1d138a0b9451140458de600ec01e80a30066000c00a80e7141100ce18780890b3a0114401803306c6102c04383bb048e01a2001c0030076281402c803d0076028c00180551409000e0468967010e0c54193803d0076028c27c805b0092265450989df06f20e5c50884030006285c35882490da1000e01e839714220c3c00f8a1506f20c5401e81190806000c4df8029012b1aa431286448093016c01d80a3007a0124509405b8076028c327805a80d31b5c19080af07de0cda02dca1100d200f201cc0ef069a17243c58165012a00e42b380ec807b193c02d803b007a01663878518807b00ec051805b003e029c01e808d019613e43b2805912d225b44a781a312d5) (ReplayFast.packedGroup 6 0x183c142811f00a6279c30a83ff120a24041a48029005e28a406a8031025e117423180cb0afe10a409483b3084100be01684ab03b600ba06ac0210a2a0adc0d78a0c808f035457083490e1a011a062c0a9018a0dfc087810106921c341a48a85011200f43c2802106922a1428b8089007a0e0c22d811d8b6a0382089ca850112012401e838300c21f5c209818307b20f7c1f1857701c1043e1a48a8501120e0c08784c9023a189c3eb80cb05060f6403440e1826a1d22062cae10042287c1a4870d004203141c1811307a61f5c5148a0d01c2279a089c02101521f3c31280c50d0e06b450640e1823e00a420181a681ab05cc05440c3895213ec29840b58a022bb2054c0a9046205da054c177004202a4048893e815302a4048893c815302441a4862f1272076c27d84a9023e07ec15c40798cc60c82037c11f0232030a035c0830225017620180bc80970df408d80b4805f05540c585810b122994012802d06c21d7c332801306320c5c0a8814b03a500860108349063e0ee4190847d09060e141d180890a7e00bc01e853302b210442de845b08aa05d41f38200805f0084389853f069205fc017805d063e0ecc0358a230062012c4e2406b80420d24017808f02fe25b202ec02f00420d240bf8ae1143900f62e48171159900be02e81db00420d2429f8091070a0e8c27c832108f200f40448483063e0ee40d4805d0e262b840178791037e076c035862d050a00c42c184c4805f00bc4e0405d807a00841c28349074602241908483063e0ee40d483b308f22b8427c808f0a7e1c4c4b480310b06253c4ac8115080610b435c82850e7500f601e81db00420d24389853f01220e141d184f9007a0174037832108f21e42037c1db063e0ecc49180d5006101760108349064211e4570803d070a0e8c27c809103b61e4449c403d804214fc1a4808f007a0c7c1908479076625a42558031031a1cbc4b5403d95c2008600f80fd033a1e54010819d097603e402e8159071e00f400f813b024a049c0b081d9051606540534021833a1e5403980e1000600f400f813b024a01e409380a700de172c00584f90b1604fc0ec85e9067e0084008406f8276049405185ad0346162c41c81d900de21c203cc0790151038602e8003078204f43ad83250cd61f143d084390936102412386d680f30374070824500f106b61bc87cc807b01cc01e809380c6000c049415589560552052c11f0b06182a01ec03d071e04340ad84130fae116c1ec85bd00d100f60d6801f014a172c0058089007a01ea052c0a5067e01ea052c31f07720f1c03d838b0a4a00ac03085270e3e028c05241ad803e03f400f81ab035a172c00584f900e2031c0c081d514a60ffc0bb8379062a036c01386e1036a187c34483c30fe506d625586de835b06ac00f80710146002c0d180c70b0606040ea8379062a0ffc0d641af8c661994344861f06f21b543e687db036211141fa41ad89561ea20d5ca5b01f106a61c78413060a1d120d3c31506f20252080c14902010636161818c834b018c38041a38a0e002a010c07306f200820cec0030e0102ae055803082ab055454c41998eda1a0439e826b0fe5065e58d8760814b122405241958b1609e4430806f103d0646053824501b505de0018074825704ac0bb418f8932130a0c4cafb0e6105de03087a5031212d40bb418d8b06141c25e418b804a162c0aa82c483130184206836882c31f1c0b04187800227120c1c38314e5011e0008a1c800b03f4000c37f03de11cc0ed80050002011a0afc71f02bd02ee05d81a480d3157c034400d86fe0032052c36301490266207809882ff095c00f417d8a22007a0bbc3cd0919003e00781248213105c084417386aa1a5a0b7c3a30f66229c3e3826f0b46152418e415d8122000a0a7c1dd00d904e61c2801e81931ecc09c88a8800f001c06440d1800e03420a1c0070d7904fe00389f0826f001c3584131800e0922096c0070ce1049e0038536824b001c4fc4117800e230a089c0071301042e0038910820f001c48a4105800e11aa081c007146d03fe0038a4881fb001c50a40fb800e285a07cc007142103d600388ec81df001c47440ed800e23ba075c0071489039e003891281c3001c52140df800e25fa06ec007139d036e00389be81a7001c52540cd800e291a063c0071425030e00389b2817f001c4f940af800e2362054c00713dd029e00389de813f001c51c409d800e25e2046c007146501ee0038a0480f3001c4a34075800e24da038c00712cd016e00389a680b3001c4d44057800e265202ac4a906fe07bc0ec827903a201ea028c0350e4d01161c4840706d1001e0038395000500ce22d827d081e00ca01dc519001500ce2088068802b0ffc17940078066005449a80070eb624e2019c03b010600ec02280510cde1d6c1c98395003e017c015801512ca239c50586670a1211f430c81db00662c3a028c04500aa00544b28a0d15ba014202ac75b008b001c1ca896900ae007c50e804500aa286a02bc007002a281c02b881b1439015e0038a1f06e22c444b44045800e00545038a6b007705bc01d801500ae0e54022801f002a04fc1b98194808b005402280578eb6264a022c0150eb628343f88597141500ee0b78007072a00ac4cb8373002a281c01d801f143a011450d80d307361a74532829f007a2782022c015140e)))) (q (q (ReplayFast.packedGroup 6 0x8e0b1827d0b760e443eb8acd0f36115c208808302d6022c01f8041024a00ac16080e3004615a40f38a8f0176051a011c1630f360e4422b827d0b76020c01f8041081e10443eb8acd0582038c2b48141028d0066041802b02c62b340458095004600641c880330b7a16fc04e80f9012a013c03f808b00de007c042808700ea003607e807100620094006809a813b104c1de407f82c60e442db8acd005600ca027c6830116013c22f8099005603da027c3630046010402186ff036601fc027409b895611a2037c12d099201bc06e402382c62b3434180990056026c36b8022813700ac0b18acd0d06026436b809c810b0114038402382c6020c045801f159a00ac0b48ad303e2038c341808700be008c04d81e700ca02141b18413064a028437c827d09d62af2042c163159a0e4422b83a5014202140948568813b058c566802b0d06061437c83248137071c0c940958056058c56680990722017c20383c1139615042a3832480d70e0c0be806a80f3022c02a406b86920e8a016c08f008d005600a8713069201441d1811f09f201e200bc3750129005600b802d070e0e040148387070a00d40488387002a0152016c017070e02ac01740178022005c05580a9071a00b4041809c805b0ffc1c9806b00060bcc03a40178022000c03a8017071a01ea00bc0b50156026c01d8025062a02d4055836b072600b400b83ff0956076c37080950d521a2421188db0d96063c54c40b5815604e4008838d000601d406380fb002a01ea056c0ad0ec1026e04d80ab87220e0c00840a98106037a04dc463018e118c1c3802e805b0e4c1c2802c807300e42684089810601f6047801080e7075c038400180022322030c0011355016e00089a480b300044cd40578002265a02ac0011235014e000898a80a300044c4404b80022632023c001129100f6000898e806b00044ce402f80022662016c00100b500a60008992804300044d6401780020162008c00100ad003605c801f0013141c07e400582c603a43f2400180220014000808f018d001600b8001000a008401a84070012029c09983ec801300140008145024a00240064021800a005c3ad807a802f023c000c001000a2b84038400d804200044b78021011e03ea002c005000200344b4400980aa0022006c08f0019004600b801100021c4c03840118022005e047800d02ee10f4004802101f6005c25485b109fa1d6c04d807a802f002401084b9007500460ce8017002202a200bc0170012008425c802915fe145c0ae8001122e0f0452d880312b209140654029800a00044b440178002253c04780da8013002407e819d0fe2003600280f88013023c000896d000a00044b4809100520084000896f001a07bc256802d000225ac02880b500110036010800d002300040288964801b0d0c00b4007895213ec04d4005800a023c0034005800e02440028001001a25b2002c0a9000a000448b8007009600441ff84a906fe1c4c0108001005a253c57f803d066a011c017830707660f9c300817b061e032c2c581210e422bc2017c3db000e2bfc015834907021494389841b0bfa0c84017847d09061bdc2c8857100a6051c044404789f216bc1b2403d8952001c1a4800d0042000401884710b62118c023803d145d012e000896500220ffc3bc8028808f1acc36587350646110201ec7eb045e1f9a008c00112d500360108001001a00144b5400d887a00f40038001001a00244b285cb0b62118c1c08343019100361ff80610079002601882b712c9001e0008071000e011c0398131001a03f400280f1018e049400880a70286046c025800900f900465298006801b001c529804706fe029c008813b0249001e003813b024a05dc07e8005018e03940c8400782760494023837f00e612a42c580db000a04840638007001a031c090858b09721b2c3598b050016060427c8ac6801b0034023400787fe029c00386570d9a0c54359807b034210b2054c021007b00044b740298002245a002c005011a0d240478029007a0e0c05f80a902ca05c40ba816d018a02ac229831f01130084000807307ce07e404481ef12dd022604487130042106c118802f0a56145c30082d70f8e067c38840ab87f211542fc814d015609ca062c3b907b20fca05fc02901120d243c240a9869200f41c1802108b608c401480890692047428b408d8692056c089400582ee001402384fb004200ac024807b026e10d2002c02101f600040028117009208fc04e4005887a00ac02480fd078a0ebc03d80db01de03d409289eb004e1a2434786170c4618ec00280f30331001605381430d8d0006000823102ba0692000c08d000a1c4c0468001030d0236010808c813f0f7419a408d808e000438989c680c314f43d5404583b603f200bc553002e0112029c06102bd00be1a480e080530d245424001800200bc01081ef01f50006054808d06fe1a5431986150f9e18d43458029005e00040758b2714b627ac05f810300a6012407f408d805e011e01080fa805300bc054801f005600a4023862514ca1a04394809f0092034a023c02f003e1f3c38a80cc805300bc054837f0d2a18cc31a86150d161f3c4f5802910360232014c0a906fe1a543198615005e00a406c829d0249011637185530bd60112017c021008e02a40628a2515c2287c3e786250c561adc314819b0c5a) (ReplayFast.packedGroup 5 0x172c00584f900ca04940448a5301a2053c020862d0b1605e201ecaeb0002010c01e801d008a010401f80fc8087028c0054041803a03e201fc063000600140008583018e0ffc2318a5300ca034400a401d803a084410588d4807b0224038400782a6001a01ccaa5000d00de59680068023004439640358d26001a019c081000d00be1c98006805b07c4003402982ae001a011c38d000d008602180068033022c0034015804a0b3a008c05f000f001c3898010800f000401780070022008c00c838500420d24047853f02fe011c00a805a8043008c00c802100220ffc19e8513011e011c0bf802500b200c405280508047008c02b40078046015c0038011069214fc1c2808f02fe016400a8046800f00440118091000a006401a801106920c9c118832100c226c42438779000e10fc451402395c20042010c0110122001200dc1db0135006601a807d008e00640088349003618b4142832108f219da00dc0110e2601440ed86d8803301641188010802f078424087090df6134a007c315002d001603c80748003003c002802d0036003c0028001013e00a2000c005001e000400d8035012201e400c89eb0d121854012835700ce1f3c0d8812300a212042ab80ca8037003c0358001801e0e0c00c80050002006c1a4853f002b106c0188583002a05ba00dc00500b1000600c800f000a006c012802300020084019806708860234024803d00ba016a019c019000a046408f803d0f2e014a011c023000a00d2011c01b001e02340128019000a00ac024804b0052100c14680ce8037003c048800500a900660028057000a0064023800500f9006657080050125003e008800581160e4400780050aee017c3774005803229ac0078099000a156c01581630b86090c54a801b0066125436b8023064900ce034827a801f00641a5816304fa0f740b3808700ea03e41e9800e804711dc37c40058116008c1e08023000a00641ee808700ea0ea40b18acd072200dc01985b500d1008e0028163159a006404383910e120f740118075006e00cc2d780fd00f6001c07d4037821a041c05780e7021626d4593402382c60264566839107ae0c942da802b0dad003e05380fb00f6100c01b8a6e800b058c566839108ae1044207800500561d32002c1630f36008c045808700ea2b4c0f4808307660e4422b83fd0fae172c21e807101f2029c012811900ce18a4315853b0d6e1e6421681050d8a0304007828f000a036c04b80b10166035c101402382c60e4422b827d0b7600fc0208043081e104413d8acd0032021c0458023009e07840cb8038809f00ac187824d01c6159c1fc83a1123e125416b831b1579)) (q (ReplayFast.packedGroup 4 0x16c42e5800b014e0224038800301b6047c01481290212170441840098032002c053808900e212e400280fb0002031c0bb800301b61464004803b0b96030c2d882ed00f6049401180070252073441d811f0eb603e2005c019000a03ec00080c7001603e40068519001200ec23180b6801b006400080c7080a001407d817710360bcc03d400b803203b4015800b01fa0034011800f08f611fc008852d0159003e330800d8032003400180db011201c4079800501f605dc03d818913d5003600c800b01fa022400c80ed005601cc02681248017006400080c7080a001407d81770eb61de403d4005803203b400280f9001a002c053400d805e04aa005c019003e03f400280f9011201c4000800301b60444004865d08f2199a002c019003e03f4017800301b605dc0138001018e00340538115011201c4007807b00420cfc0048037000a01dc0a4801b00661394005400f80320224038800301b600340538115003e03f400080c707fe05dc013800e801b006400080c707fe007c07e800301b605dc013808900e2047c006800f00f5003600c800301b60224038811f0052007c07e800102ee03b401580350072002401680850956003416280e315b60492004c4f90012002a002c01f0109000e044807115d603f400e8aeb000600140128001007a) (q (ReplayFast.packedGroup 2 0xc4000859b002d000600c800b014e0224038800301b6047c00080c707fe001407d8177004e0494007806d0c5a110c30784ad092202f4009807b039e008c0f48006801f0064092808900e5003600c808900e2000c06d811f0002031c1ff817708c60034092858703ae0052006c0190002031c231800501f6) (ReplayFast.packedGroup 0 0x190016029c0d58019001203f4076802b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19872 : (runProg 6 (evenMask 217) (s19872,get4 s19872 0) p19872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h82 h85 h88 h98 h102 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1254,(R (R Z7641 u24 24) u88 88),Z1254,Z1254⟩,(R u37 Z2281 37),(R Z3313 u112 112)⟩,⟨⟨Z352,Z5587,Z352,Z352⟩,Z1477,(R u98 (R u82 Z2586 82) 98),Z3616⟩,⟨⟨(R Z643 u5 5),(R (R Z6485 u24 24) u88 88),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1629 u16 16),(R u52 Z2864 52),Z4106⟩,⟨⟨Z830,Z7014,Z830,Z830⟩,(R u101 Z1985 101),Z3166,Z4454⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5148 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1347 82),(R (R Z7677 u24 24) u88 88),(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2342,Z3353⟩,⟨⟨Z455,(R Z5759 u36 36),Z455,Z455⟩,Z1509,(R u52 Z2656 52),Z3691⟩,⟨⟨Z690,Z6748,Z690,Z690⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R u121 Z2931 121),Z4183⟩,⟨⟨(R u27 Z954 27),Z7137,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u72 Z2056 72),Z3204,Z4530⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5192,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1385 91),Z7790,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2386,Z3415⟩,⟨⟨(R Z509 u66 66),(R (R Z6056 u24 24) u88 88),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1538,(R Z2777 u38 38),Z3756⟩,⟨⟨Z714,(R (R Z6828 u24 24) u88 88),Z714,Z714⟩,(R u98 Z1848 98),(R u121 Z2974 121),Z4282⟩,⟨⟨(R u21 Z1046 21),(R (R Z7232 u24 24) u88 88),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u108 (R u98 Z2154 98) 108),Z3258,Z4590⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5452,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1421 91),Z2437,Z3519⟩,⟨⟨(R u80 Z596 80),(R (R Z6451 u24 24) u88 88),(R u80 Z596 80),(R u80 Z596 80)⟩,(R u27 Z1566 27),Z2834,Z3875⟩,⟨⟨(R u80 Z758 80),Z6930,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u101 Z1897 101),Z3052,Z4362⟩,⟨⟨(R u82 Z1139 82),(R (R Z7337 u24 24) u88 88),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u108 Z2205 108),Z3276,(R Z4659 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5017 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7655 u24 24) u88 88),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u101 Z2307 101),Z3317⟩,⟨⟨(R u72 Z386 72),(R Z5636 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1496,Z2632,Z3644⟩,⟨⟨Z668,(R (R Z6490 u24 24) u88 88),Z668,Z668⟩,(R u80 Z1635 80),(R u52 Z2871 52),Z4118⟩,⟨⟨(R u82 Z920 82),(R (R Z7041 u24 24) u88 88),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u101 Z1995 101),Z3175,Z4470⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5155 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1363 27),(R (R Z7685 u24 24) u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2351 u38 38),Z3375⟩,⟨⟨Z471,(R (R Z5773 u36 36) u112 112),Z471,Z471⟩,Z1514,(R u37 Z2703 37),Z3708⟩,⟨⟨(R u80 Z700 80),Z6759,(R u80 Z700 80),(R u80 Z700 80)⟩,(R Z1786 u36 36),(R u121 Z2938 121),Z4206⟩,⟨⟨(R u91 Z977 91),Z7149,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2093 121),Z3208,Z4542⟩⟩,⟨⟨⟨Z139,Z5220,Z139,Z139⟩,⟨(R u91 Z1390 91),Z7809,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2395,Z3437⟩,⟨⟨(R u27 Z518 27),Z6158,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1542,Z2792,Z3764⟩,⟨⟨Z724,(R (R Z6889 u24 24) u88 88),Z724,Z724⟩,(R u108 (R u98 Z1855 98) 108),(R u121 Z2978 121),Z4298⟩,⟨⟨(R u21 Z1057 21),(R (R Z7237 u24 24) u88 88),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u108 (R u98 Z2158 98) 108),Z3263,Z4610⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5463,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u91 Z1425 91),(R (R Z2458 u16 16) u44 44),Z3564⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z6461 u24 24) u88 88),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R u91 Z1584 91),Z2841,Z3903⟩,⟨⟨Z770,(R (R Z6976 u24 24) u88 88),Z770,Z770⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z3100 u116 116),Z4386⟩,⟨⟨Z1148,(R (R Z7342 u24 24) u88 88),Z1148,Z1148⟩,(R u108 Z2253 108),Z3280,(R Z4670 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5089,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7661 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2316 101),Z3327⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5734 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1501,(R Z2642 u116 116),Z3661⟩,⟨⟨Z676,Z6570,Z676,Z676⟩,(R u80 Z1651 80),Z2888,Z4134⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R Z7107 u24 24) u88 88),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R u101 Z1999 101),Z3188,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5177 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1377 27),Z7720,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2374,Z3382⟩,⟨⟨Z481,(R Z5849 u112 112),Z481,Z481⟩,Z1519,(R u101 Z2732 101),Z3722⟩,⟨⟨Z705,Z6773,Z705,Z705⟩,Z1799,(R u121 Z2943 121),Z4246⟩,⟨⟨Z989,Z7177,Z989,Z989⟩,(R Z2112 u97 97),Z3219,(R Z4558 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5431,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),Z7852,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2407,Z3445⟩,⟨⟨(R u91 Z557 91),(R (R Z6246 u24 24) u88 88),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1547,(R Z2802 u102 102),Z3823⟩,⟨⟨Z744,Z6906,Z744,Z744⟩,(R u37 Z1879 37),(R u57 (R u27 Z3003 27) 57),Z4318⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z7278,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u98 Z2163 98),Z3268,Z4630⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z5504,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,(R u91 Z1429 91),(R u121 Z2519 121),Z3574⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z6470 u24 24) u88 88),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R u91 Z1591 91),Z2855,Z4050⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z6981 u24 24) u88 88),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u37 Z1961 37),(R u121 Z3136 121),Z4414⟩,⟨⟨Z1193,Z7372,Z1193,Z1193⟩,(R u108 Z2264 108),Z3284,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,(R (R Z7666 u24 24) u88 88),Z1330,Z1330⟩,Z2325,Z3339⟩,⟨⟨Z429,Z5747,Z429,Z429⟩,Z1505,(R u52 Z2648 52),Z3668⟩,⟨⟨Z680,Z6725,Z680,Z680⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2908 u88 88) u116 116),Z4158⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z7113 u24 24) u88 88),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3198,(R Z4514 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1381 91),Z7774,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2380 u102 102),Z3388⟩,⟨⟨Z495,Z5870,Z495,Z495⟩,Z1530,Z2753,Z3747⟩,⟨⟨(R u80 Z710 80),(R (R Z6823 u24 24) u88 88),(R u80 Z710 80),(R u80 Z710 80)⟩,(R Z1814 u97 97),(R u57 Z2953 57),Z4266⟩,⟨⟨(R u82 Z1029 82),Z7186,(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u108 (R u98 Z2145 98) 108),Z3246,(R Z4575 u36 36)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5441,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u27 Z1400 27),(R Z2431 u112 112),Z3460⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6262,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u27 Z1558 27),Z2827,Z3854⟩,⟨⟨(R u80 Z753 80),(R (R Z6920 u24 24) u88 88),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u37 Z1885 37),(R u121 (R u91 Z3029 91) 121),(R Z4342 u112 112)⟩,⟨⟨(R u21 Z1104 21),Z7291,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u108 Z2197 108),Z3272,Z4646⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z5546 u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u21 Z1455 21),Z2541,Z3602⟩,⟨⟨Z628,(R (R Z6481 u24 24) u88 88),Z628,Z628⟩,(R u91 Z1598 91),Z2859,(R Z4082 u36 36)⟩,⟨⟨(R u80 Z815 80),Z7001,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u37 Z1971 37),(R u121 Z3143 121),Z4438⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R (R Z7635 u24 24) u88 88),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R (R u108 Z2274 108) u112 112),Z3295,Z4715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4730,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7642 u24 24) u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u37 Z2285 37),(R Z3314 u112 112)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5596,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,Z1483,(R u98 (R u82 Z2587 82) 98),Z3619⟩,⟨⟨Z660,(R (R Z6486 u24 24) u88 88),Z660,Z660⟩,(R (R Z1630 u16 16) u24 24),(R u52 Z2865 52),Z4107⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z7015,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u101 Z1986 101),Z3172,Z4458⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z5150 u36 36) u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z1350 82),(R (R Z7679 u24 24) u88 88),(R u82 Z1350 82),(R u82 Z1350 82)⟩,Z2345,Z3359⟩,⟨⟨Z459,(R (R Z5769 u36 36) u112 112),Z459,Z459⟩,Z1511,(R u52 Z2660 52),Z3692⟩,⟨⟨Z691,(R (R Z6752 u24 24) u88 88),Z691,Z691⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u121 Z2932 121),Z4190⟩,⟨⟨(R u91 Z967 91),Z7140,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2058 u102 102) u112 112),Z3205,Z4534⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5209,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1387 91),Z7803,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2388,Z3432⟩,⟨⟨(R Z510 u66 66),Z6070,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1539,(R Z2778 u38 38),Z3758⟩,⟨⟨Z715,Z6830,Z715,Z715⟩,(R u108 Z1849 108),(R u121 Z2975 121),(R Z4286 u112 112)⟩,⟨⟨(R u21 Z1047 21),(R (R Z7233 u24 24) u88 88),(R u21 Z1047 21),(R u21 Z1047 21)⟩,(R u108 Z2155 108),Z3259,(R Z4594 u112 112)⟩⟩,⟨⟨⟨Z247,Z5455,Z247,Z247⟩,(R u91 Z1422 91),Z2438,Z3524⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z6452 u24 24) u88 88),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R u27 Z1570 27),Z2837,Z3880⟩,⟨⟨(R u80 Z759 80),(R (R Z6971 u24 24) u88 88),(R u80 Z759 80),(R u80 Z759 80)⟩,(R u101 Z1901 101),(R u108 Z3090 108),Z4366⟩,⟨⟨(R u82 Z1140 82),(R (R Z7338 u24 24) u88 88),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2222,Z3277,(R Z4662 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5082,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7657 u24 24) u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2310 101),Z3319⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5661,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,(R Z1498 u85 85),Z2633,Z3645⟩,⟨⟨Z669,(R (R Z6491 u24 24) u88 88),Z669,Z669⟩,(R u80 Z1642 80),Z2873,Z4122⟩,⟨⟨(R u82 Z922 82),Z7050,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u101 Z1996 101),Z3178,(R Z4474 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5174 u112 112),Z88,Z88⟩,⟨(R u27 Z1365 27),(R (R Z7686 u24 24) u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2353 u38 38),Z3376⟩,⟨⟨Z472,(R Z5779 u36 36),Z472,Z472⟩,Z1515,(R u37 (R u21 Z2710 21) 37),Z3716⟩,⟨⟨(R u80 Z701 80),Z6762,(R u80 Z701 80),(R u80 Z701 80)⟩,(R Z1787 u36 36),(R u121 Z2939 121),(R Z4214 u36 36)⟩,⟨⟨(R u91 Z980 91),Z7160,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2096 121),Z3209,Z4546⟩⟩,⟨⟨⟨Z141,(R Z5273 u36 36),Z141,Z141⟩,⟨(R u91 Z1391 91),Z7810,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2403,Z3439⟩,⟨⟨(R u27 Z522 27),(R (R Z6186 u24 24) u88 88),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1544,Z2794,Z3810⟩,⟨⟨Z735,Z6893,Z735,Z735⟩,(R u98 Z1857 98),(R u121 Z2979 121),Z4302⟩,⟨⟨(R u21 Z1060 21),Z7242,(R u21 Z1060 21),(R u21 Z1060 21)⟩,(R u108 Z2159 108),Z3264,Z4614⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5469 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u91 Z1426 91),(R (R Z2460 u16 16) u44 44),Z3566⟩,⟨⟨(R u108 Z606 108),(R (R Z6462 u24 24) u88 88),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u91 Z1585 91),Z2850,Z3907⟩,⟨⟨Z776,(R (R Z6977 u24 24) u88 88),Z776,Z776⟩,Z1958,(R u57 Z3106 57),Z4390⟩,⟨⟨(R u21 Z1160 21),Z7347,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u108 Z2257 108),Z3281,(R Z4671 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5090,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1307,(R (R Z7662 u24 24) u88 88),Z1307,Z1307⟩,(R u101 Z2317 101),Z3331⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5735 u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1502,(R Z2644 u116 116),Z3663⟩,⟨⟨Z677,Z6606,Z677,Z677⟩,(R Z1654 u88 88),Z2893,Z4142⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R Z7109 u24 24) u88 88),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,(R u101 Z2000 101),Z3192,Z4502⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5178,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1378 91),Z7770,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2376 u102 102) u112 112),Z3384⟩,⟨⟨Z484,(R Z5850 u112 112),Z484,Z484⟩,Z1525,(R u101 Z2734 101),Z3742⟩,⟨⟨Z706,(R (R Z6818 u24 24) u88 88),Z706,Z706⟩,Z1801,(R u121 Z2945 121),Z4254⟩,⟨⟨(R u52 Z999 52),Z7180,(R u52 Z999 52),(R u52 Z999 52)⟩,Z2117,Z3234,(R (R Z4562 u36 36) u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5432,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u27 Z1396 27),Z2427,Z3446⟩,⟨⟨Z565,(R (R Z6248 u24 24) u88 88),Z565,Z565⟩,Z1549,(R Z2804 u102 102),Z3824⟩,⟨⟨(R Z747 u16 16),Z6909,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u37 Z1880 37),(R u57 (R u27 Z3012 27) 57),Z4322⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7280,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2170,Z3269,Z4634⟩⟩,⟨⟨⟨Z300,Z5505,Z300,Z300⟩,(R u91 Z1430 91),(R u121 Z2525 121),Z3575⟩,⟨⟨Z618,(R (R Z6472 u24 24) u88 88),Z618,Z618⟩,(R u91 Z1592 91),Z2856,Z4058⟩,⟨⟨(R u80 Z809 80),Z6983,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u37 Z1962 37),(R u121 Z3137 121),Z4418⟩,⟨⟨Z1194,Z7374,Z1194,Z1194⟩,(R (R u108 Z2271 108) u112 112),Z3291,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1331 u18 18),(R (R Z7673 u24 24) u88 88),(R Z1331 u18 18),(R Z1331 u18 18)⟩,Z2329,Z3341⟩,⟨⟨(R u65 Z434 65),Z5749,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1506,(R u52 Z2649 52),Z3670⟩,⟨⟨Z681,(R (R Z6736 u24 24) u88 88),Z681,Z681⟩,(R u98 Z1752 98),(R (R Z2910 u88 88) u116 116),(R Z4162 u112 112)⟩,⟨⟨Z936,(R (R Z7115 u24 24) u88 88),Z936,Z936⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3199,Z4518⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5189,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1382 91),Z7775,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2381 u102 102) u112 112),Z3390⟩,⟨⟨Z504,(R (R Z5982 u24 24) u88 88),Z504,Z504⟩,Z1533,Z2757,Z3749⟩,⟨⟨(R u80 Z711 80),(R (R Z6824 u24 24) u88 88),(R u80 Z711 80),(R u80 Z711 80)⟩,(R Z1817 u97 97),(R u57 Z2955 57),Z4270⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R Z7227 u24 24) u88 88),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R u98 Z2148 98),Z3247,(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5442,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u27 Z1402 27),(R Z2432 u112 112),Z3463⟩,⟨⟨(R Z589 u44 44),Z6276,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u27 Z1559 27),Z2829,Z3861⟩,⟨⟨(R u80 Z754 80),Z6921,(R u80 Z754 80),(R u80 Z754 80)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 (R u91 Z3038 91) 121),Z4350⟩,⟨⟨(R u21 Z1105 21),(R (R Z7332 u24 24) u88 88),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2198 108),Z3273,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z5548 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u21 Z1461 21),(R u98 Z2573 98),Z3613⟩,⟨⟨Z634,(R (R Z6482 u24 24) u88 88),Z634,Z634⟩,Z1603,(R u52 Z2860 52),Z4090⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z7008,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u37 Z1972 37),(R u121 Z3144 121),(R Z4442 u112 112)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R (R Z7637 u24 24) u88 88),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R (R u108 Z2275 108) u112 112),Z3301,Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4964,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7652 u24 24) u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2291 37),(R Z3315 u112 112)⟩,⟨⟨(R u72 Z383 72),(R Z5601 u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,(R Z1494 u85 85),Z2594,Z3620⟩,⟨⟨Z665,(R (R Z6487 u24 24) u88 88),Z665,Z665⟩,(R (R Z1631 u16 16) u24 24),Z2867,Z4110⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z7022,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u101 Z1987 101),Z3173,Z4462⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5152 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1352,(R (R Z7680 u24 24) u88 88),Z1352,Z1352⟩,Z2348,Z3372⟩,⟨⟨Z460,(R (R Z5770 u36 36) u112 112),Z460,Z460⟩,Z1512,(R u52 Z2662 52),Z3694⟩,⟨⟨(R u80 Z698 80),Z6753,(R u80 Z698 80),(R u80 Z698 80)⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R u121 Z2934 121),Z4194⟩,⟨⟨(R u91 Z971 91),Z7142,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u57 Z2067 57),Z3206,Z4538⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5211,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1388 91),Z7805,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2389,Z3433⟩,⟨⟨(R Z511 u66 66),(R (R Z6122 u24 24) u88 88),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1540,(R Z2779 u38 38),Z3760⟩,⟨⟨Z717,Z6833,Z717,Z717⟩,Z1851,(R u121 Z2976 121),Z4290⟩,⟨⟨(R u21 Z1049 21),(R (R Z7235 u24 24) u88 88),(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u108 Z2156 108),Z3260,Z4602⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5457 u112 112),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,(R u91 Z1423 91),Z2443,Z3525⟩,⟨⟨(R u80 Z602 80),(R (R Z6458 u24 24) u88 88),(R u80 Z602 80),(R u80 Z602 80)⟩,(R u27 Z1572 27),Z2839,Z3881⟩,⟨⟨(R u80 Z760 80),(R (R Z6973 u24 24) u88 88),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u101 Z1902 101),(R u108 Z3094 108),Z4378⟩,⟨⟨Z1141,(R (R Z7340 u24 24) u88 88),Z1141,Z1141⟩,(R u108 Z2251 108),Z3278,(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5083,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7658 u24 24) u88 88),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2311 101),Z3321⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5710 u36 36) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R Z1499 u85 85),Z2639,Z3649⟩,⟨⟨Z670,(R (R Z6492 u24 24) u88 88),Z670,Z670⟩,(R u80 Z1644 80),(R u52 Z2876 52),Z4126⟩,⟨⟨(R u82 Z924 82),(R (R Z7056 u24 24) u88 88),(R u82 Z924 82),(R u82 Z924 82)⟩,(R u101 Z1997 101),Z3186,Z4478⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5175 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1369 27),(R (R Z7687 u24 24) u88 88),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R Z2354 u38 38),Z3378⟩,⟨⟨Z475,(R Z5847 u112 112),Z475,Z475⟩,Z1517,(R u37 (R u21 Z2716 21) 37),Z3718⟩,⟨⟨Z702,(R (R Z6767 u24 24) u88 88),Z702,Z702⟩,(R Z1788 u36 36),(R u121 Z2940 121),(R Z4226 u112 112)⟩,⟨⟨(R u91 Z982 91),Z7170,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2102 121),Z3210,Z4550⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z5375 u36 36) u112 112),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1393 91),Z7816,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2404,Z3441⟩,⟨⟨(R u27 Z531 27),(R (R Z6187 u24 24) u88 88),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1545,Z2797,Z3811⟩,⟨⟨Z738,Z6901,Z738,Z738⟩,(R u108 (R u98 Z1859 98) 108),(R u121 Z2980 121),Z4306⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z7245,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u98 Z2160 98),Z3265,Z4618⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5479,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u91 Z1427 91),(R u57 Z2490 57),Z3569⟩,⟨⟨(R u80 Z608 80),(R (R Z6463 u24 24) u88 88),(R u80 Z608 80),(R u80 Z608 80)⟩,(R u91 Z1586 91),Z2853,Z3927⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z6979 u24 24) u88 88),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u37 Z1959 37),(R u57 Z3112 57),(R Z4394 u112 112)⟩,⟨⟨(R u21 Z1162 21),Z7348,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u108 Z2258 108),Z3282,Z4682⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1328 u18 18),(R (R Z7664 u24 24) u88 88),(R Z1328 u18 18),(R Z1328 u18 18)⟩,(R u101 Z2320 101),Z3333⟩,⟨⟨Z406,(R Z5736 u112 112),Z406,Z406⟩,Z1503,(R Z2645 u116 116),Z3665⟩,⟨⟨Z678,Z6622,Z678,Z678⟩,(R u37 (R u1 Z1672 1) 37),Z2899,Z4146⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R (R Z7110 u24 24) u88 88),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,Z2011,Z3196,Z4506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5180,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1379 91),Z7771,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2377 u102 102) u112 112),Z3385⟩,⟨⟨Z488,(R Z5851 u112 112),Z488,Z488⟩,Z1527,(R u101 Z2738 101),Z3743⟩,⟨⟨(R u80 Z708 80),(R (R Z6820 u24 24) u88 88),(R u80 Z708 80),(R u80 Z708 80)⟩,(R Z1812 u97 97),Z2946,Z4258⟩,⟨⟨(R u52 Z1009 52),Z7182,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R Z2140 u44 44),Z3240,(R Z4570 u36 36)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5434,(R u72 Z173 72),(R u72 Z173 72)⟩,(R u27 Z1397 27),(R Z2429 u112 112),Z3447⟩,⟨⟨Z567,Z6250,Z567,Z567⟩,Z1550,(R Z2805 u102 102),Z3835⟩,⟨⟨(R Z749 u16 16),Z6911,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u37 Z1882 37),(R u57 (R u27 Z3014 27) 57),Z4326⟩,⟨⟨Z1095,Z7281,Z1095,Z1095⟩,(R Z2193 u44 44),Z3270,Z4638⟩⟩,⟨⟨⟨Z320,Z5538,Z320,Z320⟩,Z1446,(R u121 Z2529 121),Z3578⟩,⟨⟨Z621,(R (R Z6474 u24 24) u88 88),Z621,Z621⟩,(R u91 Z1596 91),Z2857,Z4074⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6986,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u37 Z1969 37),(R u121 Z3138 121),Z4426⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z7383,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R (R u108 Z2272 108) u112 112),Z3292,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5127,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1344 82),(R (R Z7675 u24 24) u88 88),(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2333,Z3351⟩,⟨⟨(R u65 Z437 65),Z5751,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1507,(R u52 Z2651 52),Z3689⟩,⟨⟨Z688,Z6737,Z688,Z688⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z2911 u88 88) u116 116),Z4175⟩,⟨⟨(R u27 Z941 27),(R (R Z7116 u24 24) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2035 u8 8) u38 38),Z3200,Z4522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5190,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1383 91),Z7784,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2382,Z3403⟩,⟨⟨(R Z506 u66 66),(R (R Z5984 u24 24) u88 88),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1536,(R Z2774 u38 38),Z3750⟩,⟨⟨(R u80 Z712 80),(R (R Z6826 u24 24) u88 88),(R u80 Z712 80),(R u80 Z712 80)⟩,(R u98 Z1845 98),(R u57 Z2956 57),(R Z4274 u36 36)⟩,⟨⟨(R u21 Z1043 21),(R (R Z7229 u24 24) u88 88),(R u21 Z1043 21),(R u21 Z1043 21)⟩,Z2150,Z3251,(R Z4582 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5443,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u27 Z1403 27),(R Z2433 u112 112),Z3465⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z6449 u24 24) u88 88),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u27 Z1564 27),Z2830,Z3866⟩,⟨⟨(R u80 Z755 80),Z6924,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u101 Z1895 101),(R u121 (R u91 Z3040 91) 121),Z4354⟩,⟨⟨Z1115,(R (R Z7334 u24 24) u88 88),Z1115,Z1115⟩,(R u108 Z2201 108),Z3274,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5568 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1470,(R u98 (R u82 Z2577 82) 98),Z3614⟩,⟨⟨(R Z640 u5 5),(R (R Z6483 u24 24) u88 88),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1606,Z2861,(R Z4094 u112 112)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z7010,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R u37 Z1973 37),(R u121 Z3150 121),Z4446⟩,⟨⟨(R Z1199 u88 88),(R (R Z7638 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2276,Z3305,Z4719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4975,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7654 u24 24) u88 88),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u101 Z2304 101),(R Z3316 u112 112)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5606,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R Z1495 u85 85),(R u52 Z2600 52),Z3642⟩,⟨⟨Z666,(R (R Z6489 u24 24) u88 88),Z666,Z666⟩,(R (R Z1632 u16 16) u24 24),(R u52 Z2870 52),Z4114⟩,⟨⟨(R u82 Z911 82),Z7025,(R u82 Z911 82),(R u82 Z911 82)⟩,(R u101 Z1988 101),Z3174,Z4466⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5153 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1356,(R (R Z7681 u24 24) u88 88),Z1356,Z1356⟩,(R Z2350 u38 38),Z3373⟩,⟨⟨Z463,(R (R Z5772 u36 36) u112 112),Z463,Z463⟩,Z1513,Z2700,Z3696⟩,⟨⟨(R u80 Z699 80),Z6758,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1765,(R u121 Z2935 121),Z4198⟩,⟨⟨(R u91 Z973 91),Z7147,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u57 Z2076 57),Z3207,Z4539⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1389 91),Z7806,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2392,Z3434⟩,⟨⟨Z512,(R (R Z6124 u24 24) u88 88),Z512,Z512⟩,Z1541,Z2790,Z3763⟩,⟨⟨Z722,Z6857,Z722,Z722⟩,(R u108 Z1853 108),(R u121 Z2977 121),Z4294⟩,⟨⟨(R u21 Z1055 21),(R (R Z7236 u24 24) u88 88),(R u21 Z1055 21),(R u21 Z1055 21)⟩,(R u108 (R u98 Z2157 98) 108),Z3262,Z4606⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5462,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u91 Z1424 91),Z2449,Z3563⟩,⟨⟨(R u80 Z603 80),(R (R Z6460 u24 24) u88 88),(R u80 Z603 80),(R u80 Z603 80)⟩,(R u91 Z1580 91),Z2840,Z3899⟩,⟨⟨Z765,(R (R Z6974 u24 24) u88 88),Z765,Z765⟩,(R u101 Z1903 101),(R u108 Z3097 108),(R Z4382 u36 36)⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R (R Z7341 u24 24) u88 88),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R u108 Z2252 108),Z3279,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5085,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7659 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2313 101),Z3326⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5713 u36 36),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1500,(R Z2641 u116 116),Z3651⟩,⟨⟨Z671,Z6516,Z671,Z671⟩,(R u80 Z1648 80),Z2887,Z4130⟩,⟨⟨(R u82 Z927 82),Z7065,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u101 Z1998 101),Z3187,Z4482⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5176 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1372 27),Z7702,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2361,Z3380⟩,⟨⟨Z478,(R Z5848 u112 112),Z478,Z478⟩,Z1518,(R u101 Z2729 101),Z3719⟩,⟨⟨Z703,Z6768,Z703,Z703⟩,Z1791,(R u121 Z2941 121),Z4242⟩,⟨⟨Z985,(R (R Z7176 u24 24) u88 88),Z985,Z985⟩,(R u121 Z2106 121),Z3211,(R Z4554 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5421 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1394,Z7840,Z1394,Z1394⟩,Z2406,Z3443⟩,⟨⟨(R u91 Z554 91),(R (R Z6188 u24 24) u88 88),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1546,(R Z2800 u102 102),Z3816⟩,⟨⟨Z739,(R (R Z6905 u24 24) u88 88),Z739,Z739⟩,(R u108 Z1862 108),(R u121 Z2982 121),Z4310⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7266,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u98 Z2161 98),Z3267,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5492 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u91 Z1428 91),(R u121 Z2516 121),Z3572⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z6464 u24 24) u88 88),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,(R u91 Z1590 91),Z2854,Z3931⟩,⟨⟨(R u80 Z806 80),(R (R Z6980 u24 24) u88 88),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u37 Z1960 37),(R u121 Z3132 121),Z4410⟩,⟨⟨(R u21 Z1164 21),Z7371,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2263 108),Z3283,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1329 u18 18),(R (R Z7665 u24 24) u88 88),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u101 Z2322 101),Z3337⟩,⟨⟨(R u1 Z411 1),(R Z5737 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1504,Z2646,Z3666⟩,⟨⟨Z679,(R (R Z6719 u24 24) u88 88),Z679,Z679⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2907 u88 88) u116 116),(R Z4150 u36 36)⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R Z7112 u24 24) u88 88),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,(R (R Z2032 u36 36) u38 38),Z3197,Z4510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5184,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1380 91),Z7773,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2379 u102 102) u112 112),Z3386⟩,⟨⟨Z491,(R Z5852 u112 112),Z491,Z491⟩,Z1528,(R u101 Z2740 101),Z3746⟩,⟨⟨(R u80 Z709 80),(R (R Z6821 u24 24) u88 88),(R u80 Z709 80),(R u80 Z709 80)⟩,(R Z1813 u97 97),(R u57 Z2947 57),Z4262⟩,⟨⟨(R u82 Z1018 82),Z7183,(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u108 Z2144 108),Z3245,(R Z4574 u36 36)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5436 u112 112),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u27 Z1399 27),(R Z2430 u112 112),Z3449⟩,⟨⟨Z579,Z6252,Z579,Z579⟩,(R u27 Z1554 27),Z2806,Z3841⟩,⟨⟨(R u80 Z752 80),Z6915,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u37 Z1883 37),(R u57 (R u27 Z3015 27) 57),Z4334⟩,⟨⟨(R u21 Z1103 21),Z7290,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R Z2194 u44 44),Z3271,Z4642⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5545 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1447,(R Z2537 u97 97),Z3596⟩,⟨⟨Z622,(R (R Z6476 u24 24) u88 88),Z622,Z622⟩,(R u91 Z1597 91),Z2858,Z4078⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6989,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u37 Z1970 37),(R u121 Z3142 121),(R Z4430 u36 36)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R Z7634 u24 24) u88 88),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u108 Z2273 108),Z3294,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5136,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1345,(R (R Z7676 u24 24) u88 88),Z1345,Z1345⟩,Z2341,Z3352⟩,⟨⟨(R u65 Z441 65),(R (R Z5754 u36 36) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1508,(R u52 Z2654 52),Z3690⟩,⟨⟨Z689,Z6742,Z689,Z689⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R u57 Z2929 57),Z4178⟩,⟨⟨(R u27 Z945 27),(R (R Z7117 u24 24) u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3202,(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5191,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1384 91),Z7786,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2385,Z3413⟩,⟨⟨(R Z507 u66 66),(R (R Z6054 u24 24) u88 88),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1537,(R Z2776 u38 38),Z3752⟩,⟨⟨(R u80 Z713 80),(R (R Z6827 u24 24) u88 88),(R u80 Z713 80),(R u80 Z713 80)⟩,(R u108 (R u98 Z1846 98) 108),(R u121 Z2973 121),Z4278⟩,⟨⟨(R u21 Z1044 21),(R (R Z7230 u24 24) u88 88),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u98 Z2152 98),Z3257,(R Z4586 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5444 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u27 Z1404 27),Z2434,Z3517⟩,⟨⟨(R u80 Z592 80),(R (R Z6450 u24 24) u88 88),(R u80 Z592 80),(R u80 Z592 80)⟩,(R u27 Z1565 27),Z2831,Z3868⟩,⟨⟨(R u80 Z757 80),Z6926,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u101 Z1896 101),(R u121 (R u91 Z3041 91) 121),Z4358⟩,⟨⟨(R u82 Z1138 82),(R (R Z7335 u24 24) u88 88),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u108 Z2203 108),Z3275,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u72 Z332 72),Z5577,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1476,(R u98 Z2584 98),Z3615⟩,⟨⟨(R Z642 u5 5),(R (R Z6484 u24 24) u88 88),(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1627 u16 16) u24 24),Z2862,Z4102⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z7011,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u37 Z1974 37),Z3158,Z4450⟩,⟨⟨(R Z1200 u85 85),(R (R Z7640 u24 24) u88 88),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u37 Z2278 37),(R Z3311 u112 112),Z4722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19872 ok19872)
