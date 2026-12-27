import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 738675006653104154) (lf 57349)) (node (lf 6789194545579406164104) (lf 1008913530592428078) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142154248) (lf 9297969744653746339864) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7449976939) (lf 1112510067393658948) (lf 7449976939) (lf 7449976939))) (node (node (lf 106507) (lf 3162479) (lf 1062939679261245476) (lf 106507)) (node (lf 106114751766697) (lf 1035935129564659776) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916741) (lf 8264979113515059462196) (lf 14295916741) (lf 14295916741)) (node (lf 1007667) (lf 8781388844198808289288) (lf 1007667) (lf 1007667))) (node (node (lf 981871590588432522) (lf 136349106503691) (lf 8707746005082144538672) (lf 981871590588432522)) (node (lf 3825541145) (lf 1117015865977405536) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 135800692178956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 84667764260876) (lf 16980598971) (lf 16980598971))) (node (node (lf 55528894308389) (lf 878296496611885096) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 131953073455150) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 792723702357032996) (lf 59930162520133) (lf 59930162520133)) (node (lf 3482023) (lf 1071986461069115404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3490121) (lf 8707655920994969059354) (lf 1204363)) (node (lf 103365905588388) (lf 900818890849321012) (lf 103365905588388) (lf 103365905588388)) (node (lf 1794255) (lf 1135039057694261272) (lf 1794255) (lf 1794255)) (node (lf 1639370194860933164) (lf 122057803939920) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7600842271574514024582) (lf 3506553) (lf 107763951239216) (lf 7600842271574514024582)) (node (lf 434227) (lf 1035937874786959432) (lf 434227) (lf 434227)) (node (lf 14967038103) (lf 1135039060378615872) (lf 14967038103) (lf 14967038103)) (node (lf 1728691) (lf 8707655911099364409352) (lf 1728691) (lf 1728691))) (node (node (lf 17044242358287) (lf 878300893584719896) (lf 8781532987974186729532) (lf 17044242358287)) (node (lf 11585104750433446281242) (lf 1117019164512288870) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520908) (lf 120954265763852) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067180253) (lf 90168543707148) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6641602578041397330052) (lf 1008913530189774888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 1144019868133081152) (lf 17114325179) (lf 17114325179)) (node (lf 125909316706469) (lf 98417297588260) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293455) (lf 8707601871202370748430) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 990876586591518746) (lf 4630814725)) (node (lf 97318524477583) (lf 1135014320561684532) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 9371720700947792756776) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007367613317292) (lf 9126903816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 204805) (lf 13087408139) (lf 13153910852) (lf 204805)) (node (lf 9002857885867424759972) (lf 1026937276360065108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711852233) (lf 12013461516) (lf 16711852233) (lf 16711852233)) (node (lf 16980549845) (lf 74775381196808) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076303) (lf 1116976279800709144) (lf 8707863109667572662340) (lf 122606218076303)) (node (lf 4094124085) (lf 1144052853146370172) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862871) (lf 806229005224329230) (lf 140202833862871) (lf 140202833862871)) (node (lf 69827243663455) (lf 999895880608120844) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11745419427) (lf 878300894926897196) (lf 11745419427) (lf 11745419427)) (node (lf 869299194305118384) (lf 1144031962760986710) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 974928) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522851) (lf 8191147080333092323342) (lf 3522851) (lf 3522851)))) (node (node (node (lf 747680011046158471) (lf 3457381) (lf 7231916400593078714404) (lf 747680011046158471)) (node (lf 35737416622121) (lf 1116999922454822970) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 8265096202707324796972) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 8117206978352254140424) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 107215269789760) (lf 15972810832) (lf 7895918115861830975622)) (node (lf 1466535) (lf 131955757768790) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 98415418064904) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515448) (lf 792711602964119564) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123158188507288) (lf 963857191004717086) (lf 1071977664975962192) (lf 123158188507288)) (node (lf 106115557187765) (lf 963862688898400296) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 792718200235491354) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590881) (lf 120952453644300) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 97318121824421) (lf 1116999921515298860) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 6641539518842936737816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175112393) (lf 96762392371248) (lf 16175112393) (lf 16175112393)) (node (lf 3309873) (lf 999877188910628878) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3522881) (lf 103364428267546) (lf 286727)) (node (lf 59926672416805) (lf 1035935128356700206) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 8264979098121896673304) (lf 13490495625) (lf 13490495625)) (node (lf 8255299691) (lf 1112518863486812228) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269899) (lf 3342703) (lf 999889283538616356) (lf 1269899)) (node (lf 132503030833297) (lf 1116999922857476160) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443416773) (lf 9150422829054728552500) (lf 16443416773) (lf 16443416773)) (node (lf 111830139851395718072385586) (lf 107761266884616) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221197) (lf 138551552508028) (lf 999895880608301104) (lf 221197)) (node (lf 12953526453) (lf 1144037463741677664) (lf 12953526453) (lf 12953526453)) (node (lf 8389369947) (lf 2023436) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 1071941381091704844) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414894044227608610) (lf 878300894658461736) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341807) (lf 1008905282241953844) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918501) (lf 882803944261713956) (lf 64328745918501) (lf 64328745918501)) (node (lf 3211529) (lf 84671925010446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3260747) (lf 8191201130125690634266) (lf 1597587)) (node (lf 129754989961380) (lf 963869285632622644) (lf 129754989961380) (lf 129754989961380)) (node (lf 1925315) (lf 6862999530218191224862) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 8590590003) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879456905) (lf 3375485) (lf 122057602613296) (lf 11879456905)) (node (lf 1482931) (lf 131954818703432) (lf 1482931) (lf 1482931)) (node (lf 14430150857) (lf 1080987069293789256) (lf 14430150857) (lf 14430150857)) (node (lf 8121131109) (lf 8781496930589865377800) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613777399830) (lf 900803497686532120) (lf 1062952873400778812) (lf 10551960982613777399830)) (node (lf 138001528610971) (lf 1144040762276560998) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690034775) (lf 122053777408012) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664527037) (lf 573452) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113556504708) (lf 1035935127954047016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1117002668415320136) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 12013928496) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 107761669537806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 107763146489989) (lf 3490139) (lf 990876589007536154) (lf 107763146489989)) (node (lf 131403519221903) (lf 878307492936286266) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 1135039058768003112) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 74771488407560) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 696325) (lf 92368640737291) (lf 129755526299716) (lf 696325)) (node (lf 466995) (lf 131955624009812) (lf 466995) (lf 466995)) (node (lf 15101141145) (lf 98415417589768) (lf 15101141145) (lf 15101141145)) (node (lf 16443416757) (lf 1071931485487497224) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562897) (lf 1143997877564981272) (lf 122052099571782) (lf 10671562897)) (node (lf 8389107771) (lf 774706006990356510) (lf 8389107771) (lf 8389107771)) (node (lf 140202699612319) (lf 1112485874513608718) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824383) (lf 103358791122956) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 900814492802809900) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1117015862554853472) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 16577691740) (lf 16040911015) (lf 16040911015)) (node (lf 3408169) (lf 846754799969337358) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740205152082650513412) (lf 3424615) (lf 7231970443788607258660) (lf 9740205152082650513412)) (node (lf 1369129474381430828) (lf 1144021520219095098) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6107586579) (lf 9371981911925203976236) (lf 6107586579) (lf 6107586579)) (node (lf 9372022478413690945710) (lf 7231817306008113594376) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261038683667218440) (lf 116557897359444) (lf 130856648556636) (lf 1261038683667218440)) (node (lf 2023615) (lf 1135024763170685014) (lf 2023615) (lf 2023615)) (node (lf 6107586587) (lf 990890333439754248) (lf 6107586587) (lf 6107586587)) (node (lf 16712114361) (lf 78070694395916) (lf 16712114361) (lf 16712114361))) (node (node (lf 1335331) (lf 1026907585788018718) (lf 130850474541136) (lf 1335331)) (node (lf 139100906021045) (lf 810742500590780460) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321437) (lf 846775146571595802) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421467232) (lf 8590508044) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 11879653543) (lf 1144021519279570988) (lf 11879653543) (lf 11879653543)) (node (lf 56629748359175) (lf 7895918115857467949080) (lf 56629748359175) (lf 56629748359175)) (node (lf 15369576617) (lf 882808893070671932) (lf 15369576617) (lf 15369576617)) (node (lf 3473717) (lf 990869989521752078) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 120956614574106) (lf 1138821)) (node (lf 33538124849165) (lf 1116999921649516590) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 9297996766251510611992) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 16576544838) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067773902854) (lf 3473779) (lf 8707854084876131860516) (lf 9961593097067773902854)) (node (lf 132504104607889) (lf 1144021520621748288) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 9298167918430513791028) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007219) (lf 122054918258696) (lf 2007219) (lf 2007219))) (node (node (lf 6241345549) (lf 878288798956634136) (lf 999895880608383024) (lf 6241345549)) (node (lf 12953526441) (lf 1117018061242564708) (lf 12953526441) (lf 12953526441)) (node (lf 8389369941) (lf 107756703342604) (lf 8389369941) (lf 8389369941)) (node (lf 70926889558125) (lf 846766893925957644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99517145063587) (lf 878307491728326696) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 963872584503050298) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382426148) (lf 98417297195044) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195149) (lf 8707556835206096961550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3244369) (lf 8117450182627737239578) (lf 872488965)) (node (lf 34637904994319) (lf 1026927929504596020) (lf 34637904994319) (lf 34637904994319)) (node (lf 8634058124478226382986) (lf 8264952079822667284510) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057627309) (lf 1112511168515915868) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 679955) (lf 3473789) (lf 107764756545596) (lf 679955)) (node (lf 1482805) (lf 1135017070347386952) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 1144046261109768278) (lf 16711950551) (lf 16711950551)) (node (lf 8389566549) (lf 8707745983091911983112) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966579355) (lf 1008889888743620632) (lf 999906875724578884) (lf 14966579355)) (node (lf 1126003273486450842) (lf 138554572824700) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 130849266098188) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139548161054703804) (lf 15838576652) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3154452519) (lf 1116999921246863400) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779568176) (lf 1026937272937513044) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 130307497435301) (lf 16577429564) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391773) (lf 122055320911886) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 107763145932836) (lf 1543626759)) (node (lf 1071961176731410598) (lf 963877535123947578) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972559) (lf 1080962878158569516) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735787) (lf 1062924286097981448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838675991) (lf 107213927612460) (lf 14764703814) (lf 5838675991)) (node (lf 417831) (lf 1135023667417153620) (lf 417831) (lf 417831)) (node (lf 1008923978503880856) (lf 738665113665699848) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 974951) (lf 8781641045777941495816) (lf 974951) (lf 974951))) (node (node (lf 15100797073) (lf 783713205909569566) (lf 999920069864292422) (lf 15100797073)) (node (lf 4362575917) (lf 963857191340261406) (lf 4362575917) (lf 4362575917)) (node (lf 8265145767599913156766) (lf 98415820718094) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1148555360443547838) (lf 107756837699596) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31339370061861) (lf 1008900883859898412) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 1117018061578109028) (lf 1613893) (lf 1613893)) (node (lf 15504023721) (lf 15972810803) (lf 15504023721) (lf 15504023721)) (node (lf 3522857) (lf 882783597659455502) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92919001325701) (lf 3359083) (lf 8781496945983028166692) (lf 92919001325701)) (node (lf 97318524526737) (lf 954870336271843392) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 8486313017503677579310) (lf 14295916691) (lf 14295916691)) (node (lf 16175177905) (lf 8707556831907562078216) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253513) (lf 123158389719136) (lf 15972958318) (lf 1253513)) (node (lf 1515577) (lf 1026943869671735392) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 78068748238860) (lf 14832853203) (lf 14832853203)) (node (lf 8389615723) (lf 1071934784021839884) (lf 8389615723) (lf 8389615723))) (node (node (lf 15235063971) (lf 131954482855966) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472877) (lf 954857688666898476) (lf 139101174472877) (lf 139101174472877)) (node (lf 1859683) (lf 98416626024474) (lf 1859683) (lf 1859683)) (node (lf 14167680481138641207360) (lf 8590589964) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 11879653541) (lf 864786795295408174) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 9297870665461944008728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16711753897) (lf 990895278289027123) (lf 16711753897) (lf 16711753897)) (node (lf 3473719) (lf 8781641049076476379150) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 7231916395095520575514) (lf 1138823)) (node (lf 103915728511141) (lf 837768496066019380) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794253) (lf 9150593950447406153752) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 135805524607046) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 3408249) (lf 999889285820432420) (lf 6420178585566483398790)) (node (lf 8855301943827497320592) (lf 1008916277022687304) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104419007622332438) (lf 9298276004821570879540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 7231916385199915925512) (lf 2056419) (lf 2056419))) (node (node (lf 761917) (lf 878296495538143256) (lf 8781641067768174051376) (lf 761917)) (node (lf 9150449853405299277976) (lf 1144039662764933220) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218701) (lf 16576462860) (lf 139103322218701) (lf 139103322218701)) (node (lf 68726792364093) (lf 990882084149297164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99517145063557) (lf 954870334661230632) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 1116994971833925690) (lf 12953575583) (lf 12953575583)) (node (lf 15906676963) (lf 1112510065246175268) (lf 15906676963) (lf 15906676963)) (node (lf 3326221) (lf 7231862345302922264590) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3391829) (lf 84667764621338) (lf 106501)) (node (lf 61027123585039) (lf 131954483036212) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 8265042151815214858270) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 130850474614894) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 945853788618670227) (lf 3408255) (lf 122058407919676) (lf 945853788618670227)) (node (lf 103916265447589) (lf 963886881576763476) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 1135039062794535012) (lf 16711868569) (lf 16711868569)) (node (lf 16980582645) (lf 990866690986786824) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966579343) (lf 1035911486507892760) (lf 107760730112068) (lf 14966579343)) (node (lf 35738222026797) (lf 1135043454868357240) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 8590352396) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 882802288551657484) (lf 2089087) (lf 2089087))) (node (node (lf 11342766243) (lf 1144021519011135528) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 1008923973939626070) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808365639) (lf 1466438) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440927) (lf 7231916388498450808846) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 122056797306916) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1035935129162006586) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 8412616112101741101100) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735727) (lf 78074452492296) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 107214464483380) (lf 1048646) (lf 14429642899)) (node (lf 1515687) (lf 1008923977362178134) (lf 1515687) (lf 1515687)) (node (lf 1117015867118911640) (lf 882780298319126536) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2023655) (lf 1062924287440945160) (lf 2023655) (lf 2023655))) (node (node (lf 15101075609) (lf 878307491057238046) (lf 1071978764487606342) (lf 15101075609)) (node (lf 68723570810925) (lf 1116979578671136798) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 806234503587856410) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841345) (lf 1062957271447273484) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10920724719606218145828) (lf 1035935128222482476) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940565910645915652) (lf 136355549151352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711999689) (lf 882802288551682096) (lf 16711999689) (lf 16711999689)) (node (lf 3457327) (lf 8781532962685419290638) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454313395251101828) (lf 3244397) (lf 8707745998485074772004) (lf 7379454313395251101828)) (node (lf 132503030849705) (lf 1008913531800387648) (lf 132503030849705) (lf 132503030849705)) (node (lf 51132995625029) (lf 1144046258425413678) (lf 51132995625029) (lf 51132995625029)) (node (lf 958547) (lf 738665110377365512) (lf 958547) (lf 958547))) (node (node (lf 6107160603) (lf 126456924602470) (lf 882802288686039088) (lf 6107160603)) (node (lf 8120639541) (lf 131956428505099) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 135800021008396) (lf 16846151899) (lf 16846151899)) (node (lf 8523833435) (lf 792718200033984524) (lf 8523833435) (lf 8523833435))) (node (node (lf 55528088969251) (lf 1135014319085289502) (lf 55528088969251) (lf 55528088969251)) (node (lf 1135012671898730668) (lf 1116987275252531244) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7181492323) (lf 1112518860668239898) (lf 7181492323) (lf 7181492323)) (node (lf 3252619) (lf 120954869743628) (lf 3252619) (lf 3252619))) (node (node (lf 101716705222793) (lf 954870335063883822) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 6862972505321892069400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117019166727536808) (lf 1071960073394044988) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3359035) (lf 1071934785230585870) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8191093043734633545754) (lf 90117)) (node (lf 1417261) (lf 1026916381881040942) (lf 1417261) (lf 1417261)) (node (lf 1477224663142137864) (lf 7379535382582227583000) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315742819) (lf 999906881429028932) (lf 7315742819) (lf 7315742819))) (node (node (lf 122891) (lf 3211631) (lf 1071946878650204196) (lf 122891)) (node (lf 132503030833321) (lf 131954281373760) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510330785989) (lf 8412553066105004310580) (lf 121510330785989) (lf 121510330785989)) (node (lf 811091) (lf 738665114269679624) (lf 811091) (lf 811091))) (node (node (lf 981886983952621706) (lf 136349106659448) (lf 8781532981377116962864) (lf 981886983952621706)) (node (lf 8120639529) (lf 1135030260728823904) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 417804) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 990876586591076364) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528088969221) (lf 783718703467708456) (lf 55528088969221) (lf 55528088969221)) (node (lf 4362592303) (lf 837768496401563700) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520101) (lf 846766893926080548) (lf 59930162520101) (lf 59930162520101)) (node (lf 3514795) (lf 129750962896908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3539273) (lf 7231970438291049119770) (lf 1335435)) (node (lf 1062952877965025444) (lf 900827139937992756) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925327) (lf 1144046256949018648) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517228) (lf 135804584968272) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9731956873) (lf 3539321) (lf 11811733552) (lf 9731956873)) (node (lf 483379) (lf 1035937878545055816) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 1144046259633373248) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 7231970428395444469768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915343) (lf 837753102903230488) (lf 882808889648119868) (lf 52228882915343)) (node (lf 11585104751532957909018) (lf 1135033559263707238) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135028616763703500) (lf 135804450734092) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139105067180221) (lf 11811553292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526040113757855906) (lf 1026913083346157608) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1008916277358231624) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 90168544387108) (lf 16443613413) (lf 16443613413)) (node (lf 3326223) (lf 738668412804562958) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 1071941381092147226) (lf 11074084997)) (node (lf 131403519221927) (lf 1144013270727770164) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 6641611585233067819048) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 792708304429219848) (lf 1957999) (lf 1957999))) (node (node (lf 434201) (lf 83572548526104) (lf 13153992772) (lf 434201)) (node (lf 1098981675520925874) (lf 1035944471856726100) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14295834777) (lf 135800021213210) (lf 14295834777) (lf 14295834777)) (node (lf 16980549813) (lf 990866690986868744) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218043535) (lf 1116999920173121560) (lf 8781650085962545086532) (lf 122606218043535)) (node (lf 68723570860085) (lf 1144052856904466556) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 1112473779885522958) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634616894) (lf 1062946276330831884) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745419399) (lf 878304193461829676) (lf 11745419399) (lf 11745419399)) (node (lf 1597507) (lf 1026943870007279712) (lf 1597507) (lf 1597507)) (node (lf 13208400242012120989734) (lf 2023504) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195173) (lf 8707655914397899292686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3539301) (lf 792723699068698660) (lf 1122313)) (node (lf 35737416605737) (lf 1135009370007896122) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 9298113870836938735660) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 8707502788712033533960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 109960827043851) (lf 1048656) (lf 1253401)) (node (lf 1466519) (lf 131955758227542) (lf 1466519) (lf 1466519)) (node (lf 6376087635) (lf 135798813409288) (lf 6376087635) (lf 6376087635)) (node (lf 1693419988264583224) (lf 846754799297871884) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123158188507280) (lf 963877533244899358) (lf 120954869743696) (lf 123158188507280)) (node (lf 106115557187757) (lf 1008898685172187176) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313297) (lf 806241100657721370) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590849) (lf 122052099489804) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 92919941079177) (lf 1135001673426501676) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 6862900447727854010392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112361) (lf 96765009854512) (lf 16175112361) (lf 16175112361)) (node (lf 3326257) (lf 1062927584633339918) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 107762474844186) (lf 548871)) (node (lf 33538393350157) (lf 131953073414190) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646729) (lf 8412553050711841521688) (lf 1646729) (lf 1646729)) (node (lf 13355992209000642732130) (lf 1112519962998456388) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1206988890263601156) (lf 3482023) (lf 1071946878650286116) (lf 1206988890263601156)) (node (lf 106114751733905) (lf 1135012668542779456) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098999269653364932) (lf 9297996781644673400884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023669) (lf 9127378952) (lf 2023669) (lf 2023669))) (node (node (lf 499739) (lf 139647641542782) (lf 1062946276331012144) (lf 499739)) (node (lf 12416622761) (lf 1035953267949748324) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 98418102239244) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 84670985486348) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274414894044026257412) (lf 837761898996252712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 131953476108340) (lf 4228341791) (lf 4228341791)) (node (lf 59930162274341) (lf 1112496871106445348) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227913) (lf 6493947546356924235790) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3293515) (lf 8781496940485470027802) (lf 1597603)) (node (lf 1062952877965025444) (lf 1008905281906409524) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925339) (lf 7379508364282998194206) (lf 1925339) (lf 1925339)) (node (lf 139104396091621) (lf 12013535312) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96766755192968) (lf 3391869) (lf 129754184122416) (lf 96766755192968)) (node (lf 1532083) (lf 1117002668079775816) (lf 1532083) (lf 1532083)) (node (lf 16711868629) (lf 1135039060915486792) (lf 16711868629) (lf 16711868629)) (node (lf 8121131093) (lf 882780298453483528) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579287) (lf 900827138058944536) (lf 1071960072789737532) (lf 10671579287)) (node (lf 855787295844221082) (lf 136355549110392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701915) (lf 135804584968204) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104664395965) (lf 655372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113757855876) (lf 131952670761000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862583857) (lf 1135017066924834888) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443547813) (lf 12616958003) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 9530032142) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3195229) (lf 8707863086577828479002) (lf 1105927)) (node (lf 131403384938639) (lf 900822189384204346) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 6862999537914772619308) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 74772159496200) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 696373) (lf 92368641548328) (lf 130855037943876) (lf 696373)) (node (lf 516153) (lf 1117009265149542484) (lf 516153) (lf 516153)) (node (lf 16711950489) (lf 135798812934152) (lf 16711950489) (lf 16711950489)) (node (lf 9298276040562678857908) (lf 74775381278728) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12953313433) (lf 1144021517937393688) (lf 129749620490310) (lf 12953313433)) (node (lf 35738221977645) (lf 783713206245113886) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579599) (lf 846754799298174990) (lf 140202699579599) (lf 140202699579599)) (node (lf 140203773386943) (lf 990895278289027084) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 26940786663461) (lf 900827139401121836) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1135030261064368224) (lf 1614019) (lf 1614019)) (node (lf 1108016365720846502) (lf 14899634270) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424553) (lf 8117414147233648443406) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152083657170950) (lf 3457383) (lf 846766894597242916) (lf 9740205152083657170950)) (node (lf 1369129474381414440) (lf 900825487919087680) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102157552558725185994768402) (lf 1135039059036438572) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194349) (lf 693629114103578632) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893321) (lf 116561319952468) (lf 14764998748) (lf 10268893321)) (node (lf 1368215) (lf 1135024766928781398) (lf 1368215) (lf 1368215)) (node (lf 8255135771) (lf 1112510063367127048) (lf 8255135771) (lf 8255135771)) (node (lf 2039993) (lf 990869989521211404) (lf 2039993) (lf 2039993))) (node (node (lf 6644080675) (lf 1026927928028200990) (lf 8781650099156684619868) (lf 6644080675)) (node (lf 139100906021037) (lf 837764098355052588) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 1112492472388780058) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421467200) (lf 120952453726220) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 11342766217) (lf 810743599766863918) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821735768226848834) (lf 8264852997332330070040) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712081609) (lf 1112496872717058108) (lf 16712081609) (lf 16712081609)) (node (lf 3359031) (lf 78073916162062) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 129752707727386) (lf 1204357)) (node (lf 59927477723173) (lf 1135002772938129454) (lf 59927477723173) (lf 59927477723173)) (node (lf 12175328519692063621130) (lf 8265105198911463276568) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040943843) (lf 120958292295750) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105863866925062) (lf 3506547) (lf 8781641061171104284708) (lf 9961593105863866925062)) (node (lf 7084346957107568115856) (lf 954873085252239432) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232641372183) (lf 9150620987438333214772) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 129751499767816) (lf 2056439) (lf 2056439))) (node (node (lf 6241624091) (lf 756688309610414104) (lf 1071953475720052784) (lf 6241624091)) (node (lf 12953526425) (lf 1117018065000661092) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861204) (lf 107764152565772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 882795691481792524) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229436579) (lf 900812293779554344) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 1008908580776837178) (lf 8523341855) (lf 8523341855)) (node (lf 13134568224772871192612) (lf 90167940087844) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244301) (lf 8781343811501069385742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73733) (lf 3293521) (lf 8191237158922709663770) (lf 73733)) (node (lf 61027123601455) (lf 1035926879670681652) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832738501) (lf 8486313008707584557086) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590573) (lf 120958292590684) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 3539325) (lf 12617039932) (lf 10403111059)) (node (lf 64325255864357) (lf 1144024265844047944) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255833) (lf 1117024664016584800) (lf 15101255833) (lf 15101255833)) (node (lf 8389566517) (lf 8781532959386884407304) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546511) (lf 1008913529116033048) (lf 1071964470836248644) (lf 10671546511)) (node (lf 1126004372998078618) (lf 139654083887115) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 130853897093132) (lf 69825498701855) (lf 69825498701855)) (node (lf 1139548161054572732) (lf 15972810764) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6912548903) (lf 1134999474403246120) (lf 6912548903) (lf 6912548903)) (node (lf 11806492703664705601592) (lf 131955623592020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705543946405) (lf 13154803780) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490077) (lf 129751902421006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 11006427172) (lf 2617368583)) (node (lf 1071953480082833550) (lf 1008908580441292858) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714383) (lf 7084387488397454164012) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 1071931485486940168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563207) (lf 95667176431662) (lf 14898937926) (lf 2080563207)) (node (lf 93696104730989123072213014) (lf 1144030862913814612) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253227672) (lf 1112479277041090568) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974935) (lf 990866693402886152) (lf 974935) (lf 974935))) (node (node (lf 15101075615) (lf 810734803673841694) (lf 1062970465587003462) (lf 15101075615)) (node (lf 68723839311917) (lf 1008893187614048286) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 135799216062478) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148553160883421374) (lf 107757508788236) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 26940786647049) (lf 1008913530458210348) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042054213) (lf 1135032460087623780) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081639) (lf 15973376110) (lf 16712081639) (lf 16712081639)) (node (lf 3359023) (lf 8117450176030667472910) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110512261177481) (lf 3441003) (lf 882795691616272420) (lf 110512261177481)) (node (lf 132503030849709) (lf 963875882702389312) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 1080969475362652206) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 90169080578056) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1515673) (lf 125353990381668) (lf 7231970450385677025328) (lf 1515673)) (node (lf 4362543157) (lf 1026943873429831776) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 98415820259340) (lf 16846135515) (lf 16846135515)) (node (lf 8389615707) (lf 78073915621388) (lf 8389615707) (lf 8389615707))) (node (node (lf 1017911383462019235) (lf 1116979578335592478) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905971885) (lf 1008900884195442732) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 135800021368858) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 999920069864292364) (lf 3162371) (lf 3162371))) (node (node (lf 101716168319113) (lf 878307492130979886) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768159698950) (lf 6862945483724127797272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664420122824) (lf 990895284127760444) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3506487) (lf 990869991937769486) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 792718201510559770) (lf 1204359)) (node (lf 130304007577765) (lf 878304193998700596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925325) (lf 9298167903037351002136) (lf 1925325) (lf 1925325)) (node (lf 59930565189677) (lf 130853897093190) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7600770206283894702214) (lf 3424633) (lf 1062939680603734052) (lf 7600770206283894702214)) (node (lf 8855301943827497287824) (lf 1008916280780783688) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12618104422856248573974) (lf 9150593969139103825978) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056403) (lf 792708305905909768) (lf 2056403) (lf 2056403))) (node (node (lf 6241624077) (lf 783709907374686232) (lf 8781650074967428808752) (lf 6241624077)) (node (lf 11584834534455804051482) (lf 131956831510630) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9298167940976811344076) (lf 12013142028) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419772) (lf 999889283538255884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229469349) (lf 963862688562855976) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 1135009370343440442) (lf 17114341567) (lf 17114341567)) (node (lf 15369789637) (lf 999897534573559844) (lf 15369789637) (lf 15369789637)) (node (lf 3162383) (lf 738668408912248846) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 990876586591436826) (lf 2483134469)) (node (lf 11142328850567662002214) (lf 1116991672963498036) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465223) (lf 1080973872335487006) (lf 5436465223) (lf 5436465223)) (node (lf 8855504637150434525356) (lf 639585914816921608) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 204819) (lf 3441023) (lf 129754989428796) (lf 204819)) (node (lf 134702591025317) (lf 1008922874092453972) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101239497) (lf 1135043461646352504) (lf 15101239497) (lf 15101239497)) (node (lf 16712114389) (lf 999873890375745544) (lf 16712114389) (lf 16712114389))) (node (node (lf 14966841503) (lf 1035935126880305176) (lf 8191345268403510935620) (lf 14966841503)) (node (lf 4362575931) (lf 1135043458626453624) (lf 4362575931) (lf 4362575931)) (node (lf 105785658228184424664186958) (lf 12013535244) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023825007) (lf 96761721257996) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 11745435815) (lf 783720902490964012) (lf 11745435815) (lf 11745435815)) (node (lf 12953559225) (lf 131955757809750) (lf 12953559225) (lf 12953559225)) (node (lf 61029808136231) (lf 2023494) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490079) (lf 792711604440793102) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3375461) (lf 129753378816036) (lf 11208302727)) (node (lf 1450033) (lf 131953878720570) (lf 1450033) (lf 1450033)) (node (lf 184723389923400) (lf 1080973873275011116) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203773452495) (lf 6493893499862860808200) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546503) (lf 102264246198330) (lf 14764703824) (lf 10671546503)) (node (lf 1515671) (lf 1026938372113596502) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 882803942382665736) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 693632409685573644) (lf 2023639) (lf 2023639))) (node (node (lf 15101075601) (lf 900806796221415454) (lf 122054381387846) (lf 15101075601)) (node (lf 8389107765) (lf 1134993977180651550) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 10335182874) (lf 1843297) (lf 1843297)) (node (lf 70927023808609) (lf 1071964470836232204) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10920724715757726105608) (lf 131952939196460) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125908377182341) (lf 138554572406908) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999657) (lf 882803945067020336) (lf 16711999657) (lf 16711999657)) (node (lf 3522863) (lf 882783600880680974) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7379454317793297612932) (lf 3260781) (lf 8781532974780047196196) (lf 7379454317793297612932)) (node (lf 106114751783057) (lf 1026926277485690944) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241820741) (lf 7084387492795500675124) (lf 6241820741) (lf 6241820741)) (node (lf 958515) (lf 738665111048454152) (lf 958515) (lf 958515))) (node (node (lf 3959644179) (lf 16107307019) (lf 882802289357127728) (lf 3959644179)) (node (lf 4362543145) (lf 131956428857440) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 90163376324620) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 846761396367736844) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528357404707) (lf 1144001176099864606) (lf 55528357404707) (lf 55528357404707)) (node (lf 1135011022429913260) (lf 1135001673762045996) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6913024035) (lf 84670985691162) (lf 6913024035) (lf 6913024035)) (node (lf 3326211) (lf 1062971565098647564) (lf 3326211) (lf 3326211))) (node (node (lf 12416589993) (lf 963865987097739310) (lf 12416589993) (lf 12416589993)) (node (lf 44535120453641) (lf 6862999526919656341528) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664419893416) (lf 107764152582212) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3391803) (lf 6493992588950267789338) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 8707601877799440515098) (lf 286725)) (node (lf 33538393350181) (lf 1026927929101942830) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646789) (lf 7822257240352062128152) (lf 1646789) (lf 1646789)) (node (lf 8255283307) (lf 1112511166905303108) (lf 8255283307) (lf 8255283307))) (node (node (lf 221195) (lf 3285391) (lf 90168543985700) (lf 221195)) (node (lf 106114751766673) (lf 131954483134528) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 8486340042399976734772) (lf 14832804037) (lf 14832804037)) (node (lf 811059) (lf 96766150443016) (lf 811059) (lf 811059))) (node (node (lf 981886983751221386) (lf 136352529252472) (lf 96762392526896) (lf 981886983751221386)) (node (lf 8120639513) (lf 1135030264486920288) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 1466380) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816731) (lf 999883785980035084) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894341157) (lf 878297596123529256) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 864790094165835828) (lf 4362592287) (lf 4362592287)) (node (lf 55531981545509) (lf 846775147242684452) (lf 55531981545509) (lf 55531981545509)) (node (lf 3383707) (lf 130850474541068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3162443) (lf 846761397039104026) (lf 1597579)) (node (lf 129754184655012) (lf 954862086377865268) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695883) (lf 7379472335485979164702) (lf 1695883) (lf 1695883)) (node (lf 1639378441399468076) (lf 129754385449040) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316511015049) (lf 3187075) (lf 11811815472) (lf 97316511015049)) (node (lf 417827) (lf 131954817695755) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 8412670170690432434248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 846751501434454024) (lf 2007157) (lf 2007157))) (node (node (lf 52228882882575) (lf 864774700667502616) (lf 990895278289109052) (lf 52228882882575)) (node (lf 105016045559963) (lf 1135033563021803622) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232471756) (lf 122052099334156) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139105067049149) (lf 12616957964) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412490009117514285188) (lf 1026927928699289640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1026930675867746376) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 135800692932644) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 96766553096206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 8191345245313766752282) (lf 13221568645)) (node (lf 105015240155279) (lf 1144021519816441908) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 6862999535715749363752) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 846751500762972168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 696345) (lf 107212585435160) (lf 120959433146436) (lf 696345)) (node (lf 1098979476296319140) (lf 1035944475614822484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711852185) (lf 2023475) (lf 16711852185) (lf 16711852185)) (node (lf 16443547861) (lf 999873890375827464) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592719) (lf 1134990678310223896) (lf 999906878006476868) (lf 122608365592719)) (node (lf 4094124077) (lf 900803498022076440) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862815) (lf 9529876494) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457101795695841518534718) (lf 1071953475719790604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503581351) (lf 864785695783780396) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 1035951069262037088) (lf 565315) (lf 565315)) (node (lf 16040911075) (lf 14764703795) (lf 16040911075) (lf 16040911075)) (node (lf 3309861) (lf 8781442890692871716878) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 8117360116132747804708) (lf 40134926082057)) (node (lf 11215908654132681343016) (lf 1135014320964337722) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107603027) (lf 1080987067414741036) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 639585922467348488) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910025) (lf 109960827592776) (lf 122060555403356) (lf 1677910025)) (node (lf 1564839) (lf 1117010364661170262) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 98415418146824) (lf 8255168603) (lf 8255168603)) (node (lf 1693423836756623416) (lf 882783596853706764) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1008911880251703440) (lf 1008893187278503966) (lf 1071978764487606352) (lf 1008911880251703440)) (node (lf 139101174472891) (lf 131952670801960) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585337444088922204) (lf 792718204798894106) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889394241) (lf 129749620408332) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11342766245) (lf 1135014320024813612) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 7379409281792660979736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 1112510066051481648) (lf 16711983305) (lf 16711983305)) (node (lf 3375413) (lf 1071934784022298638) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 10335338522) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 131954482987054) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 8486340027006813945880) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 107764153057348) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3359091) (lf 90168544067620) (lf 1171471)) (node (lf 132504104607913) (lf 1135014321366990912) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 8265042163909842763828) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 9127460872) (lf 2056437) (lf 2056437))) (node (node (lf 761883) (lf 139651064135806) (lf 1071953475719970864) (lf 761883)) (node (lf 12416622745) (lf 131956697292900) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 135801497583628) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 11006148620) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608580) (lf 878304193193394216) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 1135006071808557108) (lf 8523341883) (lf 8523341883)) (node (lf 64328208785445) (lf 98417297113124) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326217) (lf 6936669404126758780942) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 882790194058133530) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1008913530995081268) (lf 1433647) (lf 1433647)) (node (lf 1794187) (lf 7822230222052832739358) (lf 1794187) (lf 1794187)) (node (lf 132507057823917) (lf 8590909520) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 3416479) (lf 130853695766576) (lf 1204243)) (node (lf 1466531) (lf 1117002671837872200) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 1144046260170244168) (lf 14430150809) (lf 14430150809)) (node (lf 8121131061) (lf 8117450172732132589576) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671579279) (lf 954846693215076376) (lf 107757508804676) (lf 10671579279)) (node (lf 1126004373065261234) (lf 136355549569144) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034719) (lf 129754385448972) (lf 53332690034719) (lf 53332690034719)) (node (lf 139104127525053) (lf 14764703756) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 131954482937896) (lf 1368103) (lf 1368103)) (node (lf 70922862567473) (lf 1144024266179592264) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369543845) (lf 12617932860) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 9530114062) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3277149) (lf 96768029491236) (lf 1006706695)) (node (lf 131404458745999) (lf 900827140340645946) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 7084360466799689891884) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 990866690986311688) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1677910035) (lf 107213659177000) (lf 13154385988) (lf 1677910035)) (node (lf 466983) (lf 1117009268907638868) (lf 466983) (lf 466983)) (node (lf 16711753881) (lf 806229004821676040) (lf 16711753881) (lf 16711753881)) (node (lf 991351) (lf 8191345235418162102280) (lf 991351) (lf 991351))) (node (node (lf 15100797081) (lf 878294296917508126) (lf 130849266335814) (lf 15100797081)) (node (lf 4362575925) (lf 837756401773658142) (lf 4362575925) (lf 4362575925)) (node (lf 140202699579551) (lf 882803942785318926) (lf 140202699579551) (lf 140202699579551)) (node (lf 1148555360443678942) (lf 1062952873400696844) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 22542605918217) (lf 954857688331354156) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 1144037460319125600) (lf 1728707) (lf 1728707)) (node (lf 16175128805) (lf 16577708126) (lf 16175128805) (lf 16175128805)) (node (lf 3457321) (lf 8781496933888400261134) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152083657170948) (lf 3506535) (lf 8117414159328276348964) (lf 9740205152083657170948)) (node (lf 97318524526761) (lf 900827140743299136) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 1144046258291195948) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 693629114774667272) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253527) (lf 117657408987222) (lf 130856782774366) (lf 1253527)) (node (lf 2023591) (lf 1144031962425442390) (lf 2023591) (lf 2023591)) (node (lf 104576584825608357357961242) (lf 1071955126732570632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 999877188910170124) (lf 2056315) (lf 2056315))) (node (node (lf 10699552943005363372067) (lf 1035914785042776094) (lf 999920072146010204) (lf 10699552943005363372067)) (node (lf 106115557138605) (lf 864785696119324716) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 882803943590625306) (lf 1843423) (lf 1843423)) (node (lf 14167680482238421270592) (lf 122052099571724) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 101716705222821) (lf 878300895061114926) (lf 101716705222821) (lf 101716705222821)) (node (lf 98530627489893313900199942) (lf 8486213926217247342616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081577) (lf 103358791122995) (lf 16712081577) (lf 16712081577)) (node (lf 3408183) (lf 8191345238716696985614) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 130852219371546) (lf 1335429)) (node (lf 59926403915789) (lf 1135014320159031342) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 9298122867041077215256) (lf 1695949) (lf 1695949)) (node (lf 16846282987) (lf 135804450734150) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598986) (lf 3252619) (lf 990882086565675044) (lf 9961593105864873598986)) (node (lf 8855301943827497320616) (lf 963880280748900424) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104422856248672326) (lf 1135039059573309492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023651) (lf 130851011411976) (lf 2023651) (lf 2023651))) (node (node (lf 499725) (lf 878294296514854936) (lf 8191345257408394657840) (lf 499725)) (node (lf 16711688377) (lf 1135032463510175844) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 135802839924748) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492541) (lf 90164651393036) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 99517413531813) (lf 900827139132686376) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 1026922979286351930) (lf 12953575611) (lf 12953575611)) (node (lf 13134604253569890156580) (lf 135800692539428) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260685) (lf 90169483231246) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 8707745992987516633114) (lf 2483101701)) (node (lf 61026184060943) (lf 1035935128759353396) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 9150395795362336374814) (lf 15906480325) (lf 15906480325)) (node (lf 139104127393965) (lf 122057804218462) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 3359103) (lf 12617121852) (lf 14161207443)) (node (lf 4094074917) (lf 1144024269602144328) (lf 4094074917) (lf 4094074917)) (node (lf 16711868617) (lf 1135039062526099552) (lf 16711868617) (lf 16711868617)) (node (lf 7852564565) (lf 882780302345797640) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966579351) (lf 1026904287253135384) (lf 107760730030148) (lf 14966579351)) (node (lf 1548349) (lf 139654083993726) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 130849870561292) (lf 52232909938719) (lf 52232909938719)) (node (lf 1139548160517701820) (lf 1048588) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6912532515) (lf 1135014319756378152) (lf 6912532515) (lf 6912532515)) (node (lf 12953575613) (lf 1117009265485086804) (lf 12953575613) (lf 12953575613)) (node (lf 9003074083391570215076) (lf 16577495108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359007) (lf 130851414065166) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 11006509092) (lf 4764852231)) (node (lf 1071961176731410574) (lf 1008913531397734458) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130856783569038) (lf 1080969475228434476) (lf 130856783569038) (lf 130856783569038)) (node (lf 132507192058031) (lf 74775380721672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 107214061830190) (lf 15838576710) (lf 5838725143)) (node (lf 1515699) (lf 1144030866671910996) (lf 1515699) (lf 1515699)) (node (lf 1117010369560772760) (lf 9127223304) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2040055) (lf 999873892657643528) (lf 2040055) (lf 2040055))) (node (node (lf 12953264273) (lf 878300893987373086) (lf 1071977664975962182) (lf 12953264273)) (node (lf 8389140541) (lf 1026907586123563038) (lf 8389140541) (lf 8389140541)) (node (lf 9371954918371161129118) (lf 990890333842407438) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841401) (lf 990899676335603724) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 31338833158153) (lf 1026915282369413164) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953868501719538221060) (lf 1144039659342381156) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128777) (lf 1466496) (lf 16175128777) (lf 16175128777)) (node (lf 3408175) (lf 8191237152325639897102) (lf 3408175) (lf 3408175)))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 882795692287361060) (lf 6198790635083801870468)) (node (lf 106114751783081) (lf 963877535526600768) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 1080987067548958766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007733) (lf 6936714436824497684488) (lf 1007733) (lf 1007733))) (node (node (lf 2080595987) (lf 125357412974692) (lf 846773491667009584) (lf 2080595987)) (node (lf 3825639465) (lf 1035951068926492768) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 135799215603724) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 738675003700232204) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 1116999920575774750) (lf 1351717) (lf 1351717)) (node (lf 864795044787683500) (lf 1026915282704957484) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 7181475939) (lf 98416626106394) (lf 7181475939) (lf 7181475939)) (node (lf 3195139) (lf 1062970465587003404) (lf 3195139) (lf 3195139))) (node (node (lf 12416524453) (lf 900815592314437678) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 7379472332187444281368) (lf 1646665) (lf 1646665)) (node (lf 1117024664420122792) (lf 1112510066856788028) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3522871) (lf 8781650056275731136526) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 8117360110635189665818) (lf 1335431)) (node (lf 130304812916909) (lf 864790093830291508) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679499) (lf 9150620972045170425880) (lf 1679499) (lf 1679499)) (node (lf 68726792429613) (lf 120952453726259) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 1071946879858491428) (lf 7600842263877932630150)) (node (lf 8855301943827363070096) (lf 1026930675532202056) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038163) (lf 1080987068756918336) (lf 14967038163) (lf 14967038163)) (node (lf 2056371) (lf 792708306576998408) (lf 2056371) (lf 2056371))) (node (node (lf 1279072875734843404) (lf 878297595049787416) (lf 882808885755805756) (lf 1279072875734843404)) (node (lf 11585104751533025091634) (lf 131956831969382) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1008927827197329612) (lf 120952453488652) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 114852675792889672658288700) (lf 1062939679260966924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229502117) (lf 963877533915988008) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 131954281414720) (lf 12819325103) (lf 12819325103)) (node (lf 15369789605) (lf 1112511164757819428) (lf 15369789605) (lf 15369789605)) (node (lf 3211535) (lf 738668409583337486) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 1062934181703106586) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 1116999922052169780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376005711) (lf 9150593953745941037086) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368015970476) (lf 693629111150673928) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704458259) (lf 3473791) (lf 130854501072956) (lf 5704458259)) (node (lf 134702859460773) (lf 1008922877850550356) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950549) (lf 1144050660901109880) (lf 16711950549) (lf 16711950549)) (node (lf 16712114357) (lf 1062924286098456584) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421577519247) (lf 131951597019160) (lf 8707854102468317904964) (lf 87421577519247)) (node (lf 68723839311931) (lf 1144050654123114616) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 8590909452) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 96762392346636) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342766215) (lf 878297596391964716) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 1117010364996714582) (lf 12953559217) (lf 12953559217)) (node (lf 13208400242012121219142) (lf 655411) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391779) (lf 792711605111881742) (lf 3391779) (lf 3391779)))) (node (node (node (lf 10134610055) (lf 3391845) (lf 130852890460196) (lf 10134610055)) (node (lf 26941189365801) (lf 131954483085370) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580942) (lf 9150485875051465343020) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 7231763262812585050120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429708439) (lf 107214867136570) (lf 14898937936) (lf 14429708439)) (node (lf 2023609) (lf 1026938375871692886) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 1112496869227397128) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 738668406630367244) (lf 2039929) (lf 2039929))) (node (node (lf 105563720712336) (lf 954849991749959710) (lf 1071986461069115462) (lf 105563720712336)) (node (lf 8389107757) (lf 1144001176435408926) (lf 8389107757) (lf 8389107757)) (node (lf 53332690051153) (lf 12013748250) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808577) (lf 107760730013708) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10920724719606218145800) (lf 131954482970668) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412670172896167502018) (lf 139654084034686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503794345) (lf 882802291974373424) (lf 15503794345) (lf 15503794345)) (node (lf 3178801) (lf 78070694854670) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7379454317793767399558) (lf 3309933) (lf 90165322760228) (lf 7379454317793767399558)) (node (lf 132504104607919) (lf 1026927930309902400) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 7379535397975390371892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007715) (lf 8117306057544056471560) (lf 1007715) (lf 1007715))) (node (node (lf 50029859659795) (lf 16107307147) (lf 8117450194722365145136) (lf 50029859659795)) (node (lf 4362543129) (lf 131956429316192) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 98417296834572) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 882790193923571724) (lf 16980599019) (lf 16980599019))) (node (node (lf 29140078370853) (lf 1144021518340046878) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671898681516) (lf 1144008873016803372) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8634112179769926238370) (lf 11006271524) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 1071978764487606284) (lf 3416479) (lf 3416479))) (node (node (lf 11879653513) (lf 963877534318641198) (lf 11879653513) (lf 11879653513)) (node (lf 44535120437257) (lf 7896017195049270280216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664285675688) (lf 135802839941188) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3440955) (lf 6936714446720102334490) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 96767358402586) (lf 90119)) (node (lf 26941055082509) (lf 1035923581135798318) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 7896044216647034552344) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 1062957276212330564) (lf 7449960547) (lf 7449960547))) (node (node (lf 1171595) (lf 3309935) (lf 990882084149657636) (lf 1171595)) (node (lf 132504104607917) (lf 1116998270033264704) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443482325) (lf 1080966177230372916) (lf 16443482325) (lf 16443482325)) (node (lf 679987) (lf 103363220307976) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 138548129915004) (lf 990888681219342384) (lf 8043618172539877081226)) (node (lf 94300641436780481642561560) (lf 1144037459983581280) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6241869909) (lf 974860) (lf 6241869909) (lf 6241869909)) (node (lf 17114816699) (lf 1062934181702746124) (lf 17114816699) (lf 17114816699))) (node (node (lf 88253503491431971867082756) (lf 810740301231980584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 900818891184865332) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 846766897885577252) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178761) (lf 6051225688587089690638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3195211) (lf 8117414153830718210074) (lf 1335443)) (node (lf 129754989985965) (lf 954870335466537012) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794243) (lf 1080959578684112926) (lf 1794243) (lf 1794243)) (node (lf 139104396091627) (lf 130853897093200) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879456911) (lf 3219847) (lf 120958090969136) (lf 11879456911)) (node (lf 417811) (lf 131954818244680) (lf 417811) (lf 417811)) (node (lf 15101255893) (lf 8412724213885960978504) (lf 15101255893) (lf 15101255893)) (node (lf 8389599349) (lf 8117414143935113560072) (lf 8389599349) (lf 8389599349))) (node (node (lf 52231030431759) (lf 878307490654584856) (lf 999902477678067772) (lf 52231030431759)) (node (lf 138001394393243) (lf 1144040758518464614) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 122057803939852) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 13153894412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526037914533249156) (lf 1035920282600914984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 131954818285640) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 11811577904) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 103363622961166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 8707854079378573721626) (lf 13221798021)) (node (lf 131404458762415) (lf 864793392365174842) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 8486313014205142695976) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 882780298318807048) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704687641) (lf 107212988088350) (lf 122058944790596) (lf 5704687641)) (node (lf 1098981675319574692) (lf 131955623551060) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950537) (lf 135804450734131) (lf 16711950537) (lf 16711950537)) (node (lf 16443547829) (lf 1062924286098538504) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 1135014318682636312) (lf 120952453726278) (lf 8191210140077751713934)) (node (lf 68723570860077) (lf 756691608480841758) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 12013649934) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204578824415) (lf 882808885621522444) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8486285992611741450374) (lf 878307491996762156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 131956428898400) (lf 581699) (lf 581699)) (node (lf 15504007335) (lf 14765416540) (lf 15504007335) (lf 15504007335)) (node (lf 3375401) (lf 7231970431693979353102) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9740205143286557491204) (lf 3408231) (lf 8707655926492527198244) (lf 9740205143286557491204)) (node (lf 1369121227842879528) (lf 1144016569262653498) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107619411) (lf 9298167914032467279916) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762097385646) (lf 84671522357256) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410057) (lf 109964250185800) (lf 129757136912476) (lf 3825410057)) (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 135798813491208) (lf 6376087579) (lf 6376087579)) (node (lf 2040053) (lf 78070023307276) (lf 2040053) (lf 2040053))) (node (node (lf 123158188458128) (lf 1008913529518686238) (lf 129750962896976) (lf 123158188458128)) (node (lf 103916399665325) (lf 1134999474738790440) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585337444088905808) (lf 1112485875318915098) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70926620958785) (lf 130849266253836) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 97318121824393) (lf 1144008872681259052) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 7822131139562495524888) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711983273) (lf 1112518862144634928) (lf 16711983273) (lf 16711983273)) (node (lf 3391797) (lf 78073916080142) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 10335420442) (lf 1106053)) (node (lf 59926672416781) (lf 1116988374428614702) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 9150422813661565763608) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 12013142086) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961448981879698046982) (lf 3391859) (lf 8191345250811324891172) (lf 9961448981879698046982)) (node (lf 132503030800529) (lf 1144019867797536832) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641470535) (lf 1080987067951611956) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 120955406614536) (lf 2007251) (lf 2007251))) (node (node (lf 4093861901) (lf 711652313336627224) (lf 990888681219424304) (lf 4093861901)) (node (lf 16711622837) (lf 131956697751652) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 103366105989132) (lf 8389402717) (lf 8389402717)) (node (lf 70926889607261) (lf 792723697592205324) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 95119098552483) (lf 864783496760524840) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228243487) (lf 864793392700719162) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382426180) (lf 90165322604580) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178765) (lf 7231817309306648477710) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3211601) (lf 882790194729222170) (lf 1089541)) (node (lf 26941189316623) (lf 1026919680415924276) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925259) (lf 7896017198347805163550) (lf 1925259) (lf 1925259)) (node (lf 139104396091565) (lf 999920075568562268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 221203) (lf 3441021) (lf 11812208688) (lf 221203)) (node (lf 1466515) (lf 1135017066589290568) (lf 1466515) (lf 1466515)) (node (lf 15101255881) (lf 1135039061855010902) (lf 15101255881) (lf 15101255881)) (node (lf 8389566565) (lf 8191237149027105013768) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819095707) (lf 954870333587488792) (lf 990899676335620164) (lf 12819095707)) (node (lf 9224227824150620029082) (lf 138554572365948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 135805524606988) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703836) (lf 14898937868) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2751782947) (lf 1116985075893731368) (lf 2751782947) (lf 2751782947)) (node (lf 70922862534705) (lf 1008922874427998292) (lf 70922862534705) (lf 70922862534705)) (node (lf 134706081079461) (lf 12617441340) (lf 134706081079461) (lf 134706081079461)) (node (lf 3522841) (lf 120955809267726) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3162463) (lf 103365099356196) (lf 4764803079)) (node (lf 855780697969049742) (lf 954870335869190202) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040845519) (lf 7379508371979579588652) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538181550126) (lf 999873890375270408) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2080579607) (lf 94567664803884) (lf 655430) (lf 2080579607)) (node (lf 466967) (lf 1135023663659057236) (lf 466967) (lf 466967)) (node (lf 1117015867253227720) (lf 806234502379896840) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1040503) (lf 8707854069482969071624) (lf 1040503) (lf 1040503))) (node (node (lf 12953313425) (lf 878296495940796446) (lf 8590590022) (lf 12953313425)) (node (lf 68723839311925) (lf 900806796556959774) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 1112496869630050318) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1148555360443678910) (lf 1071960072789655564) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 26940786663433) (lf 954870334929666092) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 131956697333860) (lf 1859779) (lf 1859779)) (node (lf 16711999717) (lf 15839158380) (lf 16711999717) (lf 16711999717)) (node (lf 3506473) (lf 882783596988366862) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92918464454791) (lf 3539303) (lf 8707709969688055742500) (lf 92918464454791)) (node (lf 106114751783085) (lf 954868683447631936) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 9372062976718496792620) (lf 14698586323) (lf 14698586323)) (node (lf 16175194289) (lf 8117261021547782684680) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393353) (lf 123154967126112) (lf 15838740588) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 1144031966183538774) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 1112519958971924488) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 1062927584632881164) (lf 8523849851) (lf 8523849851))) (node (node (lf 11208532131) (lf 131951999672350) (lf 1071977666184069212) (lf 11208532131)) (node (lf 139101174472885) (lf 900814493138354220) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843421) (lf 1112496870435356698) (lf 1843421) (lf 1843421)) (node (lf 14167680482238152835136) (lf 129749620490252) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 97318121808009) (lf 878304193596047406) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 9150296712871999160344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16174882985) (lf 103362079539260) (lf 16174882985) (lf 16174882985)) (node (lf 3424567) (lf 8707854072781503954958) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 6936768489915630878746) (lf 1597573)) (node (lf 59927477723149) (lf 1144021519413788718) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679555) (lf 8486511163792654336024) (lf 1679555) (lf 1679555)) (node (lf 1126030764565946594) (lf 129754385449030) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 96217938927759) (lf 3375481) (lf 8781650068370359042084) (lf 96217938927759)) (node (lf 8855234388183685070992) (lf 963880284506996808) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104422856248672278) (lf 1144046258828066868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 9127854088) (lf 2023635) (lf 2023635))) (node (node (lf 761869) (lf 774702708119928856) (lf 8707854091473201627184) (lf 761869)) (node (lf 12416524441) (lf 1144039659006836836) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 12013060108) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 90165322481676) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 95119098552453) (lf 954855489308098600) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 131953878761530) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382180388) (lf 990890335318802468) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293453) (lf 6493992582353198022670) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 882790197950447642) (lf 4630585349)) (node (lf 61026049777679) (lf 131953476067380) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611405) (lf 9297969747952281223198) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 135804585246814) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161240211) (lf 3383707) (lf 120958896275516) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 963886877818667092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430052505) (lf 1144046261780856928) (lf 14430052505) (lf 14430052505)) (node (lf 7852564533) (lf 74772159971336) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819095695) (lf 1026927927625547800) (lf 990899676335702084) (lf 12819095695)) (node (lf 35738222026805) (lf 139654084452478) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451359) (lf 135805658841100) (lf 69825364451359) (lf 69825364451359)) (node (lf 1139544861982818492) (lf 846773490995822604) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 6912598055) (lf 1144006673658003496) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 1135023663994601556) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 573491) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 9530507278) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 120957285662756) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 1026927929907249210) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513262256791076936) (lf 9371810775139363586092) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735759) (lf 6051171642093026263048) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 98965711314996) (lf 15972810822) (lf 10671562903)) (node (lf 1564857) (lf 1008923973604081750) (lf 1564857) (lf 1564857)) (node (lf 1117015867253129368) (lf 12013600776) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2089207) (lf 8781713103371979554824) (lf 2089207) (lf 2089207))) (node (node (lf 15100747921) (lf 864777999202385950) (lf 120954869743686) (lf 15100747921)) (node (lf 4094074925) (lf 131951999713310) (lf 4094074925) (lf 4094074925)) (node (lf 9371954918370892693662) (lf 98415821193230) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841377) (lf 999906875724562444) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 31339370061833) (lf 1026927928967725100) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940559313576148996) (lf 131956831551590) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128745) (lf 2023552) (lf 16175128745) (lf 16175128745)) (node (lf 3440943) (lf 8707745986390446866446) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7379382255801213173892) (lf 3195245) (lf 8191237164420267802660) (lf 7379382255801213173892)) (node (lf 97318524493969) (lf 1008911878976176192) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 1135039059170656302) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 7231862342004387381256) (lf 958563) (lf 958563))) (node (node (lf 3959676955) (lf 126453502009446) (lf 8707709976285125509168) (lf 3959676955)) (node (lf 3825639449) (lf 1035951072684589152) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 98416625664012) (lf 14967070931) (lf 14967070931)) (node (lf 8523833451) (lf 10334978060) (lf 8523833451) (lf 8523833451))) (node (node (lf 24741763391523) (lf 1134993976845107230) (lf 24741763391523) (lf 24741763391523)) (node (lf 1135012671898730676) (lf 131952939237420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6778806307) (lf 1112511164086730778) (lf 6778806307) (lf 6778806307)) (node (lf 3227907) (lf 1071977664975962124) (lf 3227907) (lf 3227907))) (node (node (lf 11342749833) (lf 900827139535339566) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 1080958478769815576) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080990369708572840) (lf 1071960077420576828) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3227961) (lf 1062927585975828494) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 8191147086930162090010) (lf 1597575)) (node (lf 130304812884133) (lf 878307492533633076) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695939) (lf 9298194924635115274264) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 120954265763920) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7600842271574581174410) (lf 3473785) (lf 103365904662576) (lf 7600842271574581174410)) (node (lf 1466419) (lf 1026930679290298440) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 1117024661869101120) (lf 14430134423) (lf 14430134423)) (node (lf 1859763) (lf 8117360100739585015816) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 810731505138958360) (lf 8117450201319434911804) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 1117019160754192486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520916) (lf 120958292295692) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852565098911132447113276) (lf 1071946878649925644) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229436549) (lf 1008898684836642856) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 1135012668878323776) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 1071946879254511652) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244303) (lf 8117306060842591354894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3424599) (lf 84670985846810) (lf 565253)) (node (lf 11142328850567594819598) (lf 1135006071473012788) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 1144046257351671838) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 738665108095467528) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 696339) (lf 3309953) (lf 12617515068) (lf 696339)) (node (lf 846777897163571364) (lf 1026937272601968724) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101239449) (lf 1144052859924365436) (lf 15101239449) (lf 15101239449)) (node (lf 16980549861) (lf 1071931485487415304) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 131954482806808) (lf 990899678751719492) (lf 105014032031887)) (node (lf 33539064504365) (lf 1144050657881211000) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862875) (lf 16576937996) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023595583) (lf 990888681219162124) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 15503532199) (lf 810742500255236140) (lf 15503532199) (lf 15503532199)) (node (lf 12953526449) (lf 1135024763506229334) (lf 12953526449) (lf 12953526449)) (node (lf 13208400242012121219110) (lf 1466448) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457315) (lf 8117360104038119899150) (lf 3457315) (lf 3457315)))) (node (node (node (lf 11208351879) (lf 3424613) (lf 11006902308) (lf 11208351879)) (node (lf 35737416622125) (lf 1116994971498381370) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580936) (lf 9371846803936382615596) (lf 184724396580936) (lf 184724396580936)) (node (lf 9372026984762366017742) (lf 639585919246123016) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 105562781081664) (lf 15838576720) (lf 14429642887)) (node (lf 1564851) (lf 1035945571368353878) (lf 1564851) (lf 1564851)) (node (lf 6241869907) (lf 74771488727048) (lf 6241869907) (lf 6241869907)) (node (lf 1693423836756623476) (lf 9529573388) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 123155906756752) (lf 954870333990141982) (lf 999920069864292432) (lf 123155906756752)) (node (lf 95509714830349899919687724) (lf 837761899331797032) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010329693) (lf 16577151002) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023611969) (lf 5369282572) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10920724719606218129416) (lf 1116987274916986924) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7822338331541218279556) (lf 1135043455203901560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081637) (lf 1112496871911751728) (lf 16712081637) (lf 16712081637)) (node (lf 3211569) (lf 990869989521670158) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793767399556) (lf 3342701) (lf 990882084149575716) (lf 7379454317793767399556)) (node (lf 132503030849681) (lf 1035933476740448320) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832804051) (lf 7822257255745224917044) (lf 14832804051) (lf 14832804051)) (node (lf 1007699) (lf 8191093033839028895752) (lf 1007699) (lf 1007699))) (node (node (lf 837756402512576650) (lf 16107724944) (lf 8191237171017337569328) (lf 837756402512576650)) (node (lf 8120705081) (lf 1117015862219309152) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 90167939727372) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 84667093172236) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528357437477) (lf 774711504212951080) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 837765197866680366) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 12013830180) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 122054381387788) (lf 3449251) (lf 3449251))) (node (node (lf 12416524425) (lf 1008901983371526190) (lf 12416524425) (lf 12416524425)) (node (lf 1477220814650114056) (lf 8486313005409049673752) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1925227) (lf 107764152664132) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 7231862351899992031258) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219440391ed14fe29ec53986d10ae647228f6c38307620cd415f873723da278c3b289d0a3db0d2c1a98a3e956f1074008802507c2096c0118929126a24e455b85730da20a2414881a5122e24940bf82fb03b21f1c3c288650b820fec1fc9074963706c412d802300220c0403288e5153a0a2414881a5139229ac0bf838303b21f2c3bf880707620cd41a58a2105830aa41604ae184b626ac0d891ed15c213042628aa700ca24f2570c8fd085a109420e802500222b1c58d8aa707be019449e84b9099605245708afb12de154428e85310a1a47d68af83fd22752c6e37386eb0daa131c2ec84cd096a2bec58d893d15c21b4406891f50f0a20ec8c085270a6214bc4b78b35074e1d4a8fac3010f8e0764063817523df28dc162c2a9058947b64d581b104b647b48f784cb097a47c649e80c5158d47be12d8019002247bc25c84c523e202a403c51f3885a107428e51f195f610b4212841d1d1a158c2b088fd0292154428e8ecca3df26ac0d8893d060207743e687810f5603a406280d1158e12ac57051ed899a12d449e8ae1060203448e8c1dd0f9a1e043d580e89197232c8e851e9804600440d381a506e6089a55bc065118510062008403156e0f9c58583d315852ade56d83d3156d479e82690ab042a3c8a8bcc217213d0c76151831c9d5f1c1c8bc48cb810e006400888cb0baa174c48180ab23c601ea465c8cb010e006400891e723da10740128019002201d448188f70bbe17ac1f088f311ca3a2c1f388ed09563abc47451e7883a009400c801123c6240c2ef85eb097213141f091e69197107404380250022018c05589031196177c2e985eb07c223cc47b88e500ca230c25c84c511da23a4138c3e707a6430212ac08704aa190c13891d10cd6195432c91e900c602ac46591ef1206230c2f5806511c947be0438063015623dc485842d084a1074012801123de240c2ef84b9098a132c1f0854f11ca23cc47688e911de14bc1f383d3226147be0438063015617ac48151e9a3d247bc8f18902a3df021c00c8011120647b605591eb881601ea8f4c087003200442ef85eb23d201ec05588cb11e623dc3688087015606cc0cb88650f0a1f1c8f58301118547ae04380ab03b605d40bf8225119d47a600c841d002200941f084b9098a478c8f3c07911ca479647988f711da23a41e98eab87ce3aaa8f1c08723bf03c405551d1803200448e891df23c303c403d51df810e09ea8e8c087081609ee05588fc84e30954321842d084a091c33789ab16561b548e88271154e019449e88fd0972132c13d8afb15061d7c3b28149166a2cbc2a886fb0ea109c612d85d90bca133458d8b0d127a1b440d98301032e23f443282710f0a276c3e391dd82fe07628e8c66f1356096c32191d1154e17642f284cd16362c3449e86d103660c040cb81dd23b3219445b87c6a3a31b5433789ab048e096c321842f084a47442e7865f16361b440d988fd04f62a0c17d81dd0f8e1f343c2878110ca1eac2e183e715c212c425c8afb127a1d9459780e90df6033c3a8854d12dd47461fa866f003200442fb865d166a474403d8079099609ec57d91d58ebe2a0a8e8cb3523aa2bec3af91d0a3ab2c3420e83f5002200941f084bd158e3abe1e98e8884ab10b4212841d010e009400c801104a647641fa82550db2071412c8397074a0e8c8ee89ab16562a0c59a896f0b9e47541f08b0d15f6132c25e84b100f624f45638ae10ab201941e985391d5d477613f85d312054766043825323b209fc48191db8bd623928ecc08704a62cac55386d5098e2bec8ea91d1950609ec47e4255810e094c12d825523a226ac5958b1b03661b5436888fd04f62a0c17d91d515f6132c25e84b1127a2b1c570806501a20f9c23181dd09321f1c8ebc8b7107547563b2875f165e2cd41d291d38df61d3a8e8c27f0bbe240a12ac3f504b617dc2fc827f04e609f447b8011004606941fa801900f2095446551cfa39a472e8e58e72a39b392c72383f71c91472e10a8e9284ab06cc368841d07ea004401283e111e6237c46782fb02fe07643e382550ae61e14476886523930f9c2e04255895612e447488c307a6019473b425384a60b9412a51c782de071a8e2c4f50201470e097812b020a0aac196869305dd0afe15482be8e6f1cdc3468734a3830aac3808330a37f0aac19551bd993e32ec3ac8cbca3770e6c3a851b990f2204644a8810a36f0b941e0449b8da6126a11ec23d05a61f5c8dac89d0fdd22f659e8aff0ebe2a1a3ecc8bd11161f628d9c087013946c601d8207011646be13391ad8f22229c3ef477981161e4c3bc881107ad46ae442884ca3530f142c583d6a34f0f142c5804107ad469630684308f8b21443e251a389ee1a8a8d0c2352331467e27d843081170204045519d8082074c1fc919b809e01a28ccc0830125465e24b8689107a4656456888e9033229440c5193916e1faa8c8c1ef00f1463e02a8092a31b07dc03c517f874e1bec8bf518b8f1e4626452879aa30f03ac177518590fa21443cb485790b2215a8c1c38105460ce418e518188c6125a8bfc6d70a8a1d428bec6d9037e0bba8bdc2a306720c6a8bcc3a106650cbe1d08707065d45de22980a0a2eb1b5c32e9173838a172a8b8c5730b210bce17982a1030a0d2c15b41e983f607a417741978ae616fa0c7c18f032e00b236fc6cd0dbd) (ReplayFast.packedGroup 6 0x484c12a92070eb648344cf5207a3ce021c90c825d240628dc52189eb1e6f19641294a3f8046004491382031e6e487c0d092150ec21d6c51f89b3130e26ac4db92330df61cc4917862b030a268a51fc203004600440d08a3f243a48cc8274a3f947e481a8f7c089055647ba919c08923820d5c9194a3f811228fc5a0833f073646fc5315233868a286290ec20302fa275451b921d148548c637d8730a45f02247fe81091e213cde04491ff238205849178a771e6e1d7457d8b070dae1bec1d387310cda1d3a917c75b0ece2a3c54186d70df60e9c398922d8cd61d3a79bc089133e29dc52982630672405c0848f36a44f489c4e8922d23fe059c57d8289244548b60118011243e48b41108227034e18b457d522d850a23ba915c1dd0dc648a63e6888b113d489e216841d0eb647f490f8521244e48a4142828711f948a64ed8291119d489e91286fb0e62484c0118011044218cc0d35225966a488c4f3521f85520c2416151fda43e47f2911c62f044d488648b82871279487e3ad8767151e271454186fb0c5e1cc290ec6fb243718ac39852199226485e0618986a42b28ac0618930a427245c06189bea42328740618924a41f0dbc1b989c50ece2742906d2031455482e216841d0a4148264cf87611365481e901920594561d8451f520386061b3415086ad02fa480637182b723a222628ffd1fd16061d8c53b51fd8ec21d9c5454ae18dae2b820a3c3a7028d47ee3618732a3f304247b951f79cde042472647a987621ea407451ef872a0caa8f5c1750589051e044808701ba051a8f2c3090d920aa41b782c2a3b72104435c88b10d522363c2888d0d11474645687e6a3971c1c3a84eaf8f0a1fac16947cb913a1f2a59cc8b710c909c601180190e9e1d4432c8653094209c258dc2d323261e923d4c7a9113a201a570c39b0df626bc3a84a0f811225ec4f38a6701ee0d148044a078d3a0bba501c30123a127ee0108019094204d407049bb803200448f549af885a10940a5855093371b1c162499380320044465c40b23c1170e1fb8ce0880324c409a82ef05520d4e0618a2a84e3071c17742559196096c12a842f084a0d4c13886430cde26ac59586630dd61b9c2ec85cf0802170c5418993161a266c0c091ee93370e0c17d81b103b21f1c3c287d30475264e01180110432260e0d387ab85520b0a2e1c28511f911f63c187ac88032c340088aa71356008c00c89db052e0a540d2817f02aa24f403d899a86a7096c5078983141619c42ef85d30bd6281c469828905220d4c17d89f086a7280c2b9898303661b444fa841d002200941f08023003206944dd817f03b21f1c3c288650b820f9c4fd84b900f6246c03291ce84e3232c12d808904e226bc59581b108022aac2f08b1112060a2414889df150e05fc17d838303b21f2c3bf880707620cd41a983391672470452f41478a9a051a200c671135e006400883f508020f444c985cd163e2b0c3d5807b00f21b440d8825b01120a2414889df150e0bec1c181dd0f8e1f2c3c2877f0ff22194403847d15ca0f9c2e185c10c8e19f459e918314be2b7e1558eae88fb2a1c12d84b315fe1d943af8b390d7e11f41d84ac387fa28ba4c9c40107ea26bc0118019002217e458886d907a62b2c4818289052206944ef817f132601ec4a0899b80ca39ca4c9ca87085a109425684bf15fe22f43b28b390df61d343a783a70aa110061fa8671083a009400889930b9a2c7c4cd83df0b5a12142004ab785561b5c38386a2880310040448a999e56269e084900e8803100404489a7152b3cb40868ef6934f269c829821521a9269e1fa801900220f9c1fd8ae5239612b403d499ba18643041fd8e890152240a4c9c3f5135e1074012802300220f845888903051206944ef817f20a11006481828913bd09c6465841d004a004457085df0ba617ac1f08401134e268c4c98a95097213144cd8271132d2a564c98019002201ec3d588399072430c517c3f9219d20e61fe83fb21811eae7468e89092b0fdc74544018032232c57085eb083a004401285df07c2096c0d88a2f080201ec7468e891d160fdc494830103ba1f343c087ab152a12542558838952b12c441cca950f9f03440744495945e004400c85eb080201ec746841d004a177c1f08e891d160fdc37384d115322adc2b0849d1d2111f619a808923821cc437d890b14ce0a2419c89e6880328bc0d885eb0ba6107400880250bbe0f8433886e704b610b401084b9098a132c23a8ab71636476c17d81dd0f8e1f243e587cf0f0a1df43bf87831076219441c88071042100423e8b0b157e2b6c57886d108c60f9c2b0849488fb47945618adf15ea1ad41e984630ac611f28f2c3830da215cc0cb85c10c8e0f9c56b8aed0eca2ba41d886fb066a1cc28edca7f14f629cc1388a6e9637006420e8011004a0f84148807923c92ade012842f0046174c2ef857d0bd61b548ed4a2f836217ac2e98025085e008c2ef857d083a00441f086710dce1bac36a842d00422c6c55b84b9098a132c23a8a2f23b72a648fb8a6b0522476a8fbc7650ebe2abc55986fb0e9e472616f86a2945f28bc47688e911ee09c44794a2f84b610b420e802300220a2414881a50a3a0b144ea8a2f05ea0bec50e4a2f836247240ec49d593aa05fc0be8a2e93ab27540c089bea3db29ec0bf89c4a3931f1c3e587850efe)) (q (ReplayFast.packedGroup 6 0x29cc03280d101d21e943d687850f0620ec45086e30cf21aa424c8a7b07ce278a1c4c7a50f5a1e143c1883b11421b8c33c86a909322c5c1f385cd164d08f60628ad283bf0d4c12a81df071208f428b91f0847b09541a981df071215b411e491b8186254a489c0c3018a289211ec6fb0dae46ec3a8874d06fe0e841d383a50c8625bc4d5893d019e0c14366808912261afc3978633052a246c52d8a0b054606c4130823d200e048c854491b93e248544e249138d9a296c5058b0d054606c435487ea87131bec36b856f0ada46ec3a8874d06fe0e841d383a50c86194c9088913240e0e24361895d018e254a489c6cd1226249448d892d12720c0c0d882610d561b8c44b889b0f0a1dfc4328807032e0ec449a83350c561cda1c4c56f2422033c90386c3147e1b0c352830501860e2246dc0f702510e2636689eb143206c41c482a30fd50d1e45b889683bf0d1c0ef48d38d9a298a0efc25503be2cbc3b18a8283bf0d4c12a88db11a6077c4d989451516098c4bb8065155e12ec0628ace92ef264c4bb8a029327021c0d681b303622c8c50987cd8ca60e9412c41df86a6095404387630d4e263c49287cd03be096c12e8f3713e11f360328a6b09761e060628a6e83bf0c0c36686e3113e1e043e6899303be06cc8f689e38b9a29fa4c9c3030d9a48aa46dc25511b6241c3b188de9263222c3e64273810e09cc79b48db810e0a244c980aa91a727143b189e2868f0d4c498834702b6233a1a3c35302b623f41a9834702b6489c469434786a60954583815b073647bc18286cd120e236c35383470dea0e2418e8a8f0ff147be0448ffd85561c1c1994b0795d20d4a498c35312622ba60ad88c2926324c41a9836d137d1fae16987eb151f1e14531c8970dc526fe0ad80c311ad24c61cd8931040624f4910840106120f02498c39b06a624c418483c1050e1cd24bfc0d1019e2582498c7d308030a1c20082268fa7030c51b473582b623f2200c02300220a1c31681a704410d4e12a8023002210043e9897f126227444df835323fe268c1cd82870e6a089c11083c10c5a0c240d34735a3fe0db4061920486a727444df89310df62bec3178735241e0d4a4dfcb03160e48345318afa92ff1f4c20082550ec21d6c547897f137e487490c89e706e248924bfc9b312fe26ac531c3710c5e1cda4dfca8f073609543b087d30d9a022418189bf13c6268c4a28287244e284c0d8897715d23ff407487a50f0a1fac169838914c60aac1b1832a9ffb022414f82a105464814531836d06552ba604380630156241a4bbc0d1019e2ba40a38976937f2a3c3e984010046004437d89bf13b60dc48f787370e66296c31986c3034e2c3451b834103023ff24dfca8f07361b5c37d874f0802095436e89bf09a6484636092078cd61cba4dfca8f07361b5c37d874f0fa6100404380190022481c4df86c109521ccc397807b06e219b405588cea40f0e6c36b82a9061209c24dfc9bf139b19ac39b49bf86e2273406589be951f09543b3875b0fa610048ff89c515062a3c31786fb0e6a483c90847d384aa1f4c906920724132a3c3b38b06a40f09543e991ff08021bec2b8899f14ee2bec13183030d9a482451586c30e661cbc19a83690c56294c57883810d52481a919c807245b227444d52098696480a2b8c25523fe080c04487671506263c2b88a1d24060cd419f91c1148d15c618186fb0dae1b34216842505521b0c39786190c5647b453d86a90dc622643be885d0b2215c42b986a314fe194c3a7874d13170e9c24e85508fa709543e9840113164824581d219160e1d5458152198ec21d6c5a052099346482490c8761244e284c1de9214a44f021c13e8f36a433021c1de92151e6e27fa90ac08904ba429c80381111e4528ce01180190ca619640e349a395f61d8459747d384aa10044c5833506de0d944d18a330fa6480c50c4a3394661d6c90a4a339292030c52147d38dae0e6c37d874f2406190c18186cd146e194c32c8a3313d606cc12e838904761f4c3eb87850efe225c43486e30cee16fa4d1c2550802262c1b792189317080c011801123de489c3b0875b246648b44d9898b136e1cdc37d862b0e6606944d186c3130e0d140c28ffca45b080c91387610eb648cc8f7923714c6299c1cd922ca46f080c91387610eb648cc0118011246e0e6c916834524720f0418481a1240a05f47fe52398522241a7fec0891ff948b636b87370df648b291bc2030112008c0088b41068a1cdc31581a5162e05fc7fed06d1ffa04447885233885e107459a8b2f0e6e1bec31d86bf0e65489e8f78a5301120d1457d922724660c2491ac3c10732259407b9008a467267c101802300220684515817d245d489e14888eea43b1d6c59a828713cd100620091f2a40f0ec4403877f11361b8a8f4c0e908fa2282163c2a9058d28fe4c380c7132d100612a8087090e28fc90587250e5a481c0b08167241a47a42008767131e24945418a8f0dae0e9c0a3874f14e6194c32c80d114fe27c40d9825d1406018c33780aa8803095490686dd004600644cf8a77160e098c36b83a70ea22bec3a786530cb2071c2008319057219bc8f3520d8eb61d7453b51e984aa1b7490689d1160e051c57d84d7051208942f091e8a41b095436e8767138a2a0c5478289028e08948f485e109ad481e19a802300220dbc1b883bd0342) (ReplayFast.packedGroup 6 0x15c48e44973810e077c37d8025085e008c2f185d70afa17b4136866f0cd61cbc8f9847f156e0dd411281f7015625924b7c025085e008c0ef85e30bae15f42f6826d085a1074154836f117a1bec35185710cd61cbc23f851c8ae31bec2168425120e262c3a74353874a19640dd825884db077c13682a9061625ba1a3ca5f148e1d9c529427b8d361cca136c0892382077c217842d084a10740438025004600840088353068e17c42f685e707be09b413d8afb146e296c5638aa7161a15c41e9897313b60cfc0c2906884db1ae436a85db0bda1bec398826d08ea12743a88907130f0e943314973850209ec110434783be0d1c4c7831100460044595889b07360f041408973130e06a24c7cafb16561d9c5414973868e02248e08973130f077c217842515f62cac3b3889b15061b5c37d831107361d3c1e082750ba2198a4b9ca3714b62c344d789da868f02248e081df004600441a386fb0efe25cc14189870352267c4d9876714a628ac578898f13a126ce00880230352291c50e8a7b138a26be0c2833f209d267e00880230352297c51d8a871622277c4c7c337030a413a4c3c6bf243525ce0ef8353068e1dfc4a98023002225cc172922305ae08042f181a892e70d1c37d86d706a610b420e874f0a3a27324b2c90311de1d9c46f495381e213642698073028e05923bfc31107360a341e0434786a6077c45e8089238210b420e851d0efe0d1c39b48bd930e22f244dcafb0eb62cd23e9cafb0ae3475459a427b810e07dc0f8827a86a71b0404491c103be10bc212841d010e009401180110ae21f4c37d87330e6211fc1368a5f14760d04595862b0c5e2c441a989de84db1b5c2f685db0bce15f431d86a305be0b843a7866304da093a3e9c1df11361f4c45e489b83be1dfc3e9c4c50bda1f4c49e477f862210b4212808915fe297c51d8b3d06822cac14683c1073225cc2aa853301ee40a22b8c6c10ae2077c3bf87330e6e1bec1a3477f83be1b042b883110112470444d86fb0e421dfc4a98a5306822bec146923492a70c443ad8b35051a0f041138399141d226e360857103be1cc444d8347868e1dfe515875b14850d1e04491c1004600443bf875b166a299c146862b0c5e0d0491281a9068e2c5a3bfc0892382008c0088a5306821dfa44dc1df062210bc212841d0dae0e6c3a783c104ea19b414086630ba218ea2b8c5710f9b28ac3b38a1c8ae3261c37d87310112470401180110ae2294c53b83370eff2bec315862f03522bc41a389d08ae3008c008876723fa2a0c10183570c5629ec1a9c1a9068f06149174273861a0b0a138c6cd0d564604371834710750956336872e83bf09c41a981df04aa1b340798953130e15c44cf8a7706062bec3e682730efe19ec35286ab0d5a263c55d8a2b029212b4162896515ae05d41c280d5100f076416991930f8d1dfe13983030d9a0224371889b11de1dfc0a4880712ca0e141d8833506764704529427384c2098c4ff827313a126ae36182c4931f15c41a988ee8f9b021c0d681b303622bd43e689fe8ae309544a9876711be09543b3895303be0d4c13889871506263c25686fb085a107401180110a3a15c44e282890c5e089c112872f241e16ac0d3498f931e0c0c37d86d70d9a10b42128a7311be05244ab85510a6203543a8837f07420e9452389f1054603dc0d8899782520b4c8da87b8930f4834904495383be09c41a9825512ee05544cb833506e226ac256898712a6235a4cbc1df02aa09c41a98255132e26ae57089a391de1d6c485499783be0554138897706a610b420e84ad0a3a1cdc4c389a311f9261e4cb80cb130d268e0448023002218ac31781a713aa48bc4aec10b022a0464781427186a6077c12a91ff13462c0c18986d7073625744d580ed02aa052c13889af05de0aa43509205091626ca4d7c35304aa268c58181df23fe0c4c1cd814b04e2055491386d7085a10940118019038e28cc3a98551095a17344d792051367032c47449af8046004490f82c506da06924d5c39b0dae0c4c07689ab135e1d443a9869d14660bba4d5c41d004a004425684b707bd09c636b842d084a1a34348875104e215424aec3532415254e90188ce928b0e848f7491387ce1262483c6d70df61d321c4cad30eba29ba1a9c1df047b12fc008841d004a13241ef856f02ae03c411e8353120e04247aa83891ec1241e044903120760e261fc88e486a7022408681171dfe3c041fd88e4847b022411e8e4d021a38f211ec117021239ba0efc25506a6077c1c4823d0eba1d54545815b120d08f648983050d9a26dc5a086a7047a12ec2538ab315da019406891e90dc5244e4a2875512910e261a9838915d20e244bb8913071225dc4a9835308ee12ec4ae8065018628824a9c35307120954182895302a603a406789771235254e12a83050d9a1eb43c188a112a6264e35586e292ef0aa41b7830912df1b0c161495d8712265c8f2921692a70d4c1c481df04aa1eb43c188a10f4a1e1441d83050d9a257437181530d9a19e435286ad12a628941b7921e92a7129c8f2897f12a628a429c849692bb2b4c4b791e50d5a290a1c4c1df06a60954366895d0eba0bfc59a89b71292031456984bb094e2acc576806501a20e24074496f8d9a25ba4aec35304aa24944c7895d0f0125be3d6878311421b8a4aeca83060a1b3425d84a714d6))) (q (q (ReplayFast.packedGroup 6 0xbbc07983bb02c1242e01880689207011403d48f7849e19a2474c8e9011523ce10c829291db0abc156802c91d3461431148e581de01da46fc1c904d51f8642887e091b704e42a848c3826604dc17748b58366065a43ec85110f9155e02383e28aa7155c21085529167108c21585508ca3195c328843090cb1b5c1d091ca8ea31b5c3a842c385560d9c1614273855209ca195c2ab06551e6e033879b114a1e1a41dc56b0a4120e62e481c6901f10944174809807a1fe604584590fcf1e6440188348fa715bc290432b873e0caa3d6c31507360f023c5c0f720391e16045879300d21e0e44a878a8f031e743bec8a710ed1cd62f684d6863f0a8c07b831e8dcb0a8c18f4679916e22d22dec35301151096453880e871312141ef43538f32200c40b42eb903a22543cf42559012202c459423d916e1fe20a6c6cd0dc9051e0ef8087028e1cd42f6814d0ada0954175828f02ae02ac0318073155608f453589290bc61b343ae82ff019e2a7455980e906a6241c32987a513ea190c5508785036e21940cb42eb829a23940ef85ef0e690a0e1d1824e84ab056c2f788e4847b29ac555895b0eba45fc559414d828e15bc12a81df0e6a17b40a3814d159608f40628940829b077c39a8147029a0c1417f8283124a16f446f428382b22ba20a6c1470f0605344bb89be829b1e0c12a8781028e15b40a682550022107401283f507be1cd40ef875d0f5a0e2433c88990efa1f9c42e87d30506178c58b42838d560fd42f6842f084a021c1e985d7164e15cc2c78619050619cc17586688fa71d7417382d70d561b6c252868f0d361cbc2f186190c5e2c5c4f383d305e6165c8f58a428f5b15b436d86fb0ea2241c17384a50d1e481a3c1c147029a12cc36d825503be1cd449686ab15d224943ae89490df615043a8890705ce194c49c84a50f5a1a3c44c872f0bc61df430c893510ba0f4c2b9858e8b7b0a3c8f1414d83be095439a85ed07ea13540a3815907ea09540ef87350bda135436681470b7a29cc53786ab0bae29fc37183e711421e0c4218277029a255a2dec3f504aa077c39a85ed09aa051c3ae87ad112e1e1443285bd0fa605344bd47d38d9a021c37d835322fe175c4a8896108c225b439783e7036e1afc2e0857312d11eb636686790df61b8c35286a90d561cbc3158abe8cf31b344c98ad28b7b20ec1fa85ed09aa1b342eb815711d223b447b83e704ed1186335856d120d09560ef87350bda051c36084bf0a2e12ec25385e308c2056c0a88255124a243c49a89410eba0bfc1c286a90d9a252437186fb128a225c39789230f0a18bc07b87f922f6245a12ac255028e021c0ef87350bda1b0425f85170976129c2f184610156018c0a8815b12fe16f45358aab12b61d7417f8385156603a437d89450f4a1cbc52587850c5e03dc3fc917b139116f60a381df0e6a17b436084bf0a2e12ec25385e304aa11840a8897f010e02ac031815b0ada19e45728a8716221b4c17e80e90f4a1e1441d88650bae2c7c1f385730b7a126c321873d120e2cf233cc30501d21e943d687850f0620ec45086cd0bae1b8c33c86a91616244c56d4461883a004401283e11206239447688c311e61b3418280d10d521b8c44b87851076122c230849907ce175c47b4255828e077c39a86c10a2e15b42f6828d051e1f4c37d8255120d1f4e46f89030eba242a141c28d050607c40fe87d311b620e4535875d1555236e4e2875d13bd1f4e3e98ab28e6b051c0ef87351506236c25e8b2b0eba2cd425f893d0d82145c37d87330e5e1b5c217841d0ada1d4416b80c3146e26ac1b9819b0c75236e56388db028d201640283b091b7031411e893c91af0e5c46b47d39072279a2b8c5990d4509de06a8463093109b636b85410ea20b9c2524147828e09b43e9842503be051c136898f0daa1ae42ed8025085e008c2f3857d010e15c433183a50376093c13b88fc907320e48e748d7837609d4127426d84da0dbc0a381df11fa28dc14591e3018624f2467c0f100ed1ed615087b4917b0a8c1c580f711791ed635687b4917b1b3418280cf132d1f360788160868f11fc35143178d7e18ac39742eb8376093a0a3c1df0bda09b419a85ef05d61a9436086c309b2051c1b888db0bc6055446b88f3119e0a840c287b4828f0bac36081df0bda17bc26c81470cde478c4b2414783be17b417586c1117a1a2c361826d0d4a1a343a788bd0bde133c0a384d9066a0c5c1478162862f22f44a983a1068e0a8c1728317040205d43e688db9476032c56547cd8f9a1ed636682f924010bae012842f0046077c2f185d70afa17b417582dd06220c2c45e89730ae10bae0ef85ef0bda0bac36b86db117a135c0aa891a85d710940ef85ef0bc617b4136842d004600444b787b5117a0a341b881a911b60804175891b02aa053c26c84d70aaa11b4252491b9346240a46dc28d083a178c00880250bde0f842eb85ed03d610bc2128087076a03c412784d909ae19a423686730e5a122a3dac96f004a10bc01181df0bc6175c2be85ef0bda09b4216841d0032004437d85710cde19ac4b9872f06ca0dc41cd81a90a3a1d4423f85270d460b84100806301e201dc0a7921311b6246c3da8a3b0186250248dc9230186286246dc91b121d1ed604487b5123e24d407b81851ab11ed61c58305019e03a43d287850f6a236a2b8c6fb0e9e) (ReplayFast.packedGroup 6 0x48cc48a583ee01ea44ec16d0fd9225638383a10659224e11a8abe9123180411a864c83f315ac277844f0aa9079e0f381f905dd201e0188806911f02248e14779807a1de2445c43b1449221610689ea91030f1452d4873889e254a13bc6d304ed21c636888b4832f1b440cb45c18da217022dfc6d10b7d0f561e283d487b30f141ec43d7878a0f5a191c2a306450c6e151831a892f1b4c24b48618da64602370c6cd0dc11b8e36686e289331b4c24c47438d9e1d0a3a2c6cf0e890fce1e383f286430a8c19043eb878e0faa1f8c3c707e10fbe1e383ee812b020c04a42b785420ada047c083011d0246041809087db0f1c1f6485f8556254242ec80b12c1216622889be901710ec4ad47bd90161ef23edc80b0fb51f4640587d08f5f202c3d747c1913a1f02401c89d10bd1dee401877a8f47200c3d147f3914e1fca006c8a700191f0e45387c289db2164276484390b2210a410c85910411ece42c87b282db222c0b6485191162182427c8ad111d1fde45687f68eeb22b43ba4849915a22aa423c8ad10b91fee45687fa8f6322b43d8460b916e182a41bc851117d2006428880088d722142354307912a0c1a3bbc8950eed207644a881c8fdf22943f74773914a1dca415c8a5110120a6452884e8d13224c344482791221a22305c8710c152096439860a89db212427647f7908e13b2235c83708d5104e41484128fe7209c20947f19056104a3f7c82508250c1e3fb830685a71fcc16947ed8fe20b4a3e0c7ef05a51efe3f682d282db1efc0b647bd8f8205b23bac7bd02d900363ba800c8ef71dec00647778eee00323b9c77300192afe2238083231d2aee02283e095671b5c8e945578796155a4fdc0ed13f52abe36b91ba955702248e241038112040a07fc08901fd04160448104820f02240834099810e0262553c08722ed028604380a08e9b1b5c3a6433385560cca198c2ab06611d3e36b874e820302240804475879a11d21efc3cb07bd1d4e36b875281730abc05c4aa18db245ca2e5c6d90b950bce35b82f28afb0f3c2be43dd87960f721f2c3cb07c90f8e1e583e287c30f2c1f04173855a05ca04fc087013d026e043809a894b1b6c252409d88a6027254ec4770a392a3e1e28a6707a92a2e2b7892c940713cc501492d886624b2543c4150842147253fc241238d29ee386851e94ef029c043812d238a058c00d80b3076e0efc04c8a7384820bba443c851110d29be2cd85a90d4529ae39e864c91b71144277856b11b5299e062806694c70efc51d4a5f815228762058a1c8127015404183c70f121e7440d806700d2024404983ed01a20e3c0d8880694b700f410a858b0ef1294e04187890f3a019c04880e3023e057a51dc0591475292e1db82470535291e0e48a438b6e17da51fc48509a128ee02d82ee946f180432648079216019c18088069467113c277856b0aa128ae8ec81d8945346e4310478d90061e32512c3fb08b5288610a904e943b03c403fc1fd00fb01f4007807e94330f2c2198485008e0f7a509c04f1215283e1698689232a1fb20d5c1f505dd068e0d5801503450276043805f04960272505c13d05dd280e27886a292c32584221844522c927fe0ff82ee8feb0b4c40587f493eb1ae439849f1808607dc0d54389879610cc2048045071126fe04384fb028226fa4f5c20f1e49279e3c48791914e1e424f1cdf31bea0bba4efc3cd0861275610790ba93a311dc26c49cd8796011c1f049c9a23e1c4c891432f85560cba4e2ca7915221d6c544484d909a221440949bf8202006c04d49b7936e3dcc0898f04936f043c08d904493671c143a849af8e32188a4d1d1ad04d1264e1138c6a92f726044e38261137924a6494843b12f642d24c5c5ad034d25ee494898b12f521a644e8868931724a4221843b131604e486e498b9252110c21d8439126a263c4c581151c95263e08a81191ed5262e4c7898b022a3db24c5c9a309de262c4c949a3822a3dba4c5c98b0872103c38a8623127221fc4d187e390061f8a4d1c98b010e09a411680a1003604044cfc10b1e01264e08a8f70931f10e449a83ad1d960d541d6898b1ee224e48b3498b841a437a447c88f0d1125fe00e81a48f7721643dd497b8876111c7d64929925242ca43bc877114e20ba4b9c22d04d101b623b852280d701b4000806a92df48b442a483f913a20fa4b6c1bb04a10cb6155832c907713bc41d49698c2a184c35149299252436438a90d492cb0f2c022840707c125864ad914d089245224adc43f087a45624abc0290861254e3a5855492a31c041964949879e1a8a4a2c311078124a649490ce8f33200c3cc4929925211047d5492d890a1472494c929087a04e4869484b914e212a494c92d125243624a0c4ef0aa924b6859820d21a924a64948441125a2504773492d925210e449689351c92250601c891e926b021c49a492d810e103c494862310ee229c3ef843d087224e47a48f63075a09a411680a1003625047b08113125a3bfa4a0d1c5127b042c77f49398062247a494c4411fc644a41d68087225210e47b28929114e1f7c134822d0142006c08d810f22a6471481e4929810e10e4494893580ae028c04d492d89f60402494c79110ee103c3118ebd1eca2496018808a92471f84419491f881e23a248dc6db0dae156248bc6db0dae153a489c66f0cc51ba637486a2921f)) (q (ReplayFast.packedGroup 6 0x1f022d0c5a106ad31365c58b9d066e2e5a1abc04707c90d161a88357068a31ea625cc4b06760d046265013842e4b72572c04d15ca01a2629cef7042e404a625cc4b069a314a837c20b22f242aa429d06f10a54b76108905a8fb71f6c43752db87fa00dc03352d9807a022a96bc44123314b56220879b809a1e6c8cc52d3809a013c6a8506f841e41ba968c82d08b54b3e3c8882f08b54b362cc8a02a597036401652c9809200b287bc6c9058941be83790f70422419a837c20b040e41ba429d2c11e9a081478e408f809a023a33cc67910a54b1e220845aa58b203c22d52c388b600fc94a52c1841e08241068f10a4331ab490c52bf847a22a295ec03d0b7a0f5295dc43b08b54ae636c86d70cbd4ade01a92b5809a01a2959c7df0f2248ba3bcc3c50ef14ac68c48abea55f28ec03d52ad8c0210fc3f752ab823e1542954c82f254f10945a052a589ba10f43f952a380aa0fba292d2991249147e28f84190a4914f639e853ca5430ef414c529f80aa0fb294ec4fb0262154294dc45312691f9e3f3845ca53300c402688ab0122242c033838f019e09740d8880694f700f40458791105e1e4c408841907aa117c22d84770ab629ec48f5297809e0fb294ac80f07a94a4e22991b2a52306cc0ed528f8bbe0692320c6a90dbd18e631c841b0c814a3627d8102838300b447681c105dd4a2e06780e88dfb1bf437f8430a513003c00e81a8a50f093409b809ea50b0fdc22c5283879610cc21852818d5a1b8a93fc3a50cb22aca1d9c759070e0eca93ec6530ea549ee328874ea4f3103c93bc83108b549d6220845b24864662939c60d0c79499637d8750a3531e4c3c88811235249941eb527189de113c218526f80760854045526d8aba115a40ec81d111549ae39e8cb6a4d3158c22b526790d220fc2df8683092d22ce459854f074e1d3a932c04f0f12206c033806907de0c0451552639062222a930cac710e1497e49887e8a4bb07643e4c7c90b21496e053813902c90a6e337829aa4b310ac31d525789ea14723e4c8470f912a3e01b882f106210943c18a8ea4ab48f422c525381e603b41774ae595ca1e1a209c41324a346ac289524f8daa17d2926c1690019467e320863b0dfa467a925c1f104360a72924c5a5162d491e22881390135491623f91b4a4871e8c41a52418fde20b291fc82d08ad48f63c68834a1eb110487a481d903a20c291dc0310c4246168c2808aa4731f9c045512789c21fca87ac43b087a10fc89590f51f92449c91bc13911592c3609c8b0ca46b029c456824911860efc0f68292a45f00e404551eda3da125a3eed1890fb948ae00d807a80c3036c03052258c1a19923f8c2090c021fc490941438286026a3f8c87d0fe1488e020858b07b1488602a84470121487e0e4921d881601f255dc4091575486e11a8094a3cb04148f28100a34311348d0521985f21b8290bc47707a9485638383a10e9d2d0601f8b40a427162c90752118ad2146a907c6010c4127fe0f589fea41b11243f74a73813629cc8d9520b87a629f2904c24b049a0bba539c3a314e5481e2288430a40b0f7c1f0859b149548060c9802ca3ff16b42ab51fd87de0fc42218496a3e7017402f82eea3c710d48f14a0b808e106427f84fd0b420f9209fc13f141528ae0d98a2b10e147c635e86eb058147be00e81a6a3db1fd442251eb893a11d2567c60d01122b3a8f2c39f10bd478e2d88b1ea3b3013403351d58abe144a8e9c20701152aee21a8abaa37746ec55f407f815201fa574c04315d1473e22581230129472e09c8451126947260518453013a230c49a51c58ab6057a4a9c45312a5470e045835386a60f5a8ddc79d0f22022a8dac611233f183c351519d834206942d787aaa32b0fbc11685b70cc5464e50186a30c2210c28c7c08708a645ce335860d0b4e45ca8c3c3cb086a10c28c0c1c900d1273621a89cc9be7112c6f9517b804e06924e6c5b1139937d610381d31bea284a8bbc2eb157d45ce45b9122a2cf080c0454fe3886e16bc2cf8fe2a2cb04b4050515989fa1a8a14dc0a7115a092404e81370266230c0f483bf053544a62b981b30b7e1ad443388470b21448e21b863720531c9c4efc7211406277c3515007886e168c2cc8fe39406148428e8721068d392e1ce885e963f183410d8b1e9c93081c8ce8df593ce24926f9c1230121356605180570812233a55dc5a515752d0623d83d4917f086c45f45718b4615c2413c59110a2209a59ec415084618ea59ac86b0fd92cbe04d805d05dd2c9e20283e09647183458fc66d0c752c5e306866b0c752c460788074961b11442aa4aed95da18443078a4b8902122435148bf808619b405481ef052e292c14e8243117e2c2e0779186960f0fd44674b0382fe0f5a57fc5a703492bd633885a70c752bc6360873295db10d433885a50c752ba60fb807492c300fc4b04ae5a3120242570c1c905352b6e42f87d295af1c4c3124ad38b022272567c44f233d2b2e389862292c318848dc8960916f05c445b4ac7909e219a531c56d0aa1296e05481fd0535289633485530b6716dc24683f28b4316842d986a2937f04943fa496188f60f62075c0eb03cd14263be87f30a12188a4adc40900f9254e0538249236525460268090917f298c03a48b78b3a22d62e2857c915b029c1248453013d22ae026919884ab095438e48a78116) (q (ReplayFast.packedGroup 6 0x4f040458b6b0f1e1dcc025818b053246cc1ca80a48317091442f8d7d0c7215fc0c5417382ea169c0f88639052e091442f8b6b16be2e543e491dc80db029c14f80db00da4efc661406d814e4a84053829f00da0f441208245198a0ef414e8af5010e07a402e809b082a107c211863d0c761ca439185990d4605cc05a92c899874a8414f8245077a04cc096829d03d2330c0888cc695eb169c57a81f10c720dbc0d140db8492114c30692b92526199414b809f01b60e9c0f453bf886e1cb49198639085615fc01e85210a46156c23b83d9102220c46e893211b79352e21b872d1075321e415882c94d7112453540a585460a8420a84230c7a1ef442f936f190d01b63bb80a500da04546a540a58ce201b40528dc487731cf45ee40a5814a10dc15181fd279e0a5c3088245065a2e5a036c67100d904f601e83f7277e4aea036cdc50e5a10dc3bb80810c7a18e4215857f00da012c6a2872d086e18f43088423198a02948d9809b07460a7c15181fd053a0ee4539813d06662e5a9e7c63d014a0a8c15081fd0f7a0a5c14e824526de217c5c1538ba71620b29e6c80f24d948163bb8d4481d702a40754c4b880a48121bcc90706f1229e22088a6868b0d1462553cb887e49a258fc21b163d4a7e223929ea4971aa4371506f866a41ba8bcc20f22f1288610b8a2095eb19c492547bd84362bd23bac2a50f7905b6152816c88d70a943ba43c9879211aa999c04326654a8e22392a2a5030be4940528788a64a1a8f5c4f723d528a651483d6a6df0dbc9b750f7861a43da45bc613116d4f26211863c8eef00f41e28083054e0a943bb820301161e3c9e587728eef4f249e68dc5086e00f41e28b171ba24f2c3bb8da6a79b15fc2d38d7d23a6369a9e4c0832792106c2158dc527761cb4338821d0c7215fc03693cb80aa36da036c03d078a0a9c1528773101a01b41ec53c98ce24eec10e92331b89474e01e91d2a78f4efc22d5233886e48ca9e2c0a9077a0a729e1c7ab03454f061088d7ca77f203c1eb4b1f886e07f433880430b4e2c7c9d1c1a502de05c420593a2831700f4108818b0115371608b8dc4a77b13d429053bb822a36aa8e9d1d3040e062e3cb87c503154ee60fb807c8c971804325477781060a9c15287770f3e46829dbc7510cc9261e4c3865ea76b13bc2b5851ca767158c22e53b18e1a18920c5c2a5054200ec0c54a9d953a4c5a9d7c441078a020c15382a5009a0ff401b845b0ef620d29d6c04f25b54eae21d83fb2619484e1049212a42313bc90853a989ea148a0f3c325025e03fa075c1e700ee03ac03c41e780b6016458581e700f94e9e09884fb020146460219190a74b08d48d853a38b9617da9d0cb0b00f5233e02b80a3119d4e7e09b89fea73b088458b539ba45a1ff29ccc3f7234d4e5e4f3806a94a701345295395871e06c406788068a2b1454218526d887a49b29c9c47725791c7644688a90e394e462188949879a2522206c40d08b14c6e98d888aa71f00d49c6c1d326794e2e1e384dd08861fba9c4c4f515154e1e2d29314a70b16941ee529f87f24a7a906c44b0121392e26e920c8ccf0dac72546618cce108c3305383894215421bcc75310ca0e6c1bc53818dea1c729bfc109021a3dd29bec53125fd4dee3648272a6f31aa49bbc3030dc14dd691686e0a6e703dc9b8c50f20214dbe18482c18d860b029b6c3a50ea54dae1ce8664a6d31b8438e9367909222629a1c44d26852cae419845c9137226c595536586161b1c0cd82c4a6c7014402987c0a6c32c6c074535f861e1eaa8cac44723291f5e3e087d704754d7643b8622a4671cb431e43b1a4660ec2477c8f111de00b29adc4b9124d4d66989882ca6af099c17d8268a6ab00ec8e953538e561a8a3eec7dd04cd4d462148668a67b013c1fd933d11154d3e18682bea69b07fc03e5343a6864662920d24108ad4d2e22d882d106246243c1809100ce4d2608f934781c605829a2c39b08a21d4a949c24925252eb639e8bac92ff003c4bf53438f42221c3265341826e07a299fc441009a116c99ed23d00d14cee1fd888b247a284a99cc8c301314cde1de8166a66b02cc0958100a667078c0b781a08b5f16bc2cf86a2a66302840a891b2a65f157421e845ca28710fc21e9142a4b3106492c532d808a0f8a995c43f1682203c934532985460e2c3fa532783664c962b985c0a6470dc439b491388a609244895321887e11724abc08909fe0c9c4ab5313888e4c4a413c6010c12209a98fc8bb0e85465602a9189103246548cc531d857a1a8a98dc8770c414c6601b83fd07a94c5e01e83d4a62b101424292e0958f15cc3028ac7032d4c4e40c918900aa4a7c048848d25554c4605382450482494c4618164a61f10dc21586270a454c3602783eea6171c3430f5309841e022a983ca030a354c16107891e909b0f544268512a607494c0b253018b4e18e297fc0d510c14bf621d92cea5f70134220806724ef1e0c93b4a8f88820134547845a928b0a2c4a25255a4aa019a97cc04f07f2019a97bc1d9245348a43714c5799460a2462b52f58f22459a979c1b30ae6283a978c6e3108e22624abc95702094bbe1fe8458a5db003c8f752eb887e116a974c027034d4b9e19c8b84a5cb111c94f52e388821162970c43307b92e8e5d18baf07a62f0a96fc6ab0dc14b762a283a70ea531ee3668305019e) (ReplayFast.packedGroup 6 0x20b42b783c5184a313c300876f9b6e3bfc1e2845b105a36dc4178425263211dc4188783103220cc41b8887006e4cf494b93ad091a038c26986dd1e161584535873d04c21dba627c82f084a4c6423b8c250a4e20b41e28f09010a4fc2612c12d150e028257cc8270ade190c794803708b620bc21283d70b024c6423b88310f0620b440c9279078a013c99e929707de4eb40e7848d10e2038c05e84d109a6219c2f58f3508d6158457c8772904f116c41688191066221c4138c251e5d30ee37582ee984b15bc228813911b613bc050848d0aaa08b494b8739146e3d9a413c03708b620bc21283d70afe4c644188783105a206432188271ec6013c5fad33d252e0fbc9d680d12845209e229856f0272236c277891b01421234250855510e6092c32e92970cb2345ca1546078c0e209a34ac12d15550afe15f8e4081df4dec3d586c30a3d01d602180ef00e90afe15f91cb189e50e45fa869518492fd667e8d2717ea347a34ac3d10d161a5434b8d231a02122c2da847b0b16102c6524c25a87203c462780a3184a08ac960840b00fa316c0ff91c90ce53096a1c80f1189e028c8e583c5081601f40ff81eb2392230c935843d184a0ed43398753154a30ec65685330a6e115c417882d084a4ab48d38f1e984b05942ad8457105e10948d38b411e312fd69e691a685ef0e5c1e042bf81e2313c051856f2872500411592c108160afc03e8c5b17ea0bdc0ff81eb0bda178c26b8c5d18b21b6c35486e30b16228467e847d11864a2c6125401a87215bc0788c4f0146057c0b383bb026604dc07880a323960f44205807d03d65004a1e86910d3e33f469d85b50b161584653543d83d6102c4ff817328771b5426b54019a56349c461526b9e3650047be4f4d81462ba2627cc4f239634b67bd8f750d13157421e8688989f50e405180f11a5a08ac78e8f4d040a0ad415fc40b00fa313c0ff82be9a5b15bc07891cb1ef634b469780a302be059c09b83bb1f0647242b08f810ce61d4c93554398146015c574c0f115d150de1cb8250a86b1c3428f4ac7878a20643f78ac707dd50ce30084450fdd50c630084450fe550be4218496a85b0e6c3a9542b85de06ac37585f4a85310fc21d910ca84f4b148d34689a552115a276c4ed0d11509611686608e13127435143318e120cc2894c04f087600dc417882d1062109440c878326320f5c986912900d1508e43091db10e150860e4933ca83f05c42be5415809e5052a0dd41b0aa9502604294088e33083438c941d8c02188aa0dc739045a1932a0cc8b70d45505e05e8772a82b10ec01b882f105a20c421288190f064c641eb930d252e01a435a81b308c62b1aa09c86b113d504693c8f0ca81f02146e248d39672234aa06c6b522e345c40cb8b3910b5502e30090e0914b010c20588a4a81313849565407a7d2115aa00c6012801205640a940590fa1892a01c58b27e55006020858b041228a29ffc2a9055a069a9fec43b087a44228aec43f087645729fdc40b16dd4fe620585fca7ef16dc9fb41f383e6078c177435f875a1c541af53f78ce617da9fac40b274149e68d380410b160824408927914514fce3008a28a7e33cbc7998ef709ce4ab2671c3fd07ee338a4d7c20d135d4fbe67283f91c1d4fb61fb8d16a7d70fe474647f189ce1fc20a2c24d028a2a9a3f8c3c50fe14fa6956882c835707940d553e787fa3a2a9f2c0b3020d4f8e2e491c6a7c31fec3df53df89ea040a6dbc0851b6d4f760218224a7b720ac43a53d9a7ae14743958a02a7af148428f848714054f560438057008623b2900c19f240145ee009917aa7a70aa415681a8a7a3012c8c0897e828701740a1437d877a0df29e7c419085618f29e4c12d02054d0610d86710b4e07c405281a305524d02987c4370c724c3c31f4adb825a13d4555810300364f0456d53bba77641729e0c0a7048a04dc04c4ed58aba158c76a53bf877a42fa9ddc21121794d060538b3d26820904122818b03f70efc0fd829ca683029c8d9809f052e01749a040db814e09243e492870c1a114c336866501b64ea634e8750a65f0874964c72d0c71493e01e9239a472116a66ac4370e5a3354902c21d2465464e21b9192a3a710dc31b842b0a35456620a93c89be3111494b4dc5887a36de27387ee9b5719c49804da783da19ea6bec43f087645526bdc2af055604126adc3f708b51dde3bb93ba9a8b0fdc95d47779b8a1cb40368437040636f43bb81091ab51dde9d48477257a0fdc6db406d8eee01b46a24b2f825a2aac00d809a80eb07cc03a42a189fe4562036c2a10afe2cbc0364cd588561482036c06d1b4d2cbe8e985a71af90a866de806d240a37c46d38437054600f45978dab0416022c3cb8791100220bc150863f0c1a18446e8833125d62dac1fe80a319a90a8610582a305421c341af810f075a35ea597c1151be213d49028437007a2cbc3c988110ade147423b83d507ee37b2597c06d007a2cbc0454df1a40a045c08a8df0a40b371421b872d0c7e10ac3e94cc788323316215863e998720bc9974b2f9b4e082c6d5406d80da481257ac6c30f551f262288139013d1a1600b802b034101b6338806c8cf70ae40d142d1882a108c31f418b91862cba0b9c6db01ba0bba052c6d9249d01b603680a704b60b24168867b0d0a0a8c30c817300da029c15382a3054a00f41e280811b56))))) (q (q (q (ReplayFast.packedGroup 6 0x201e226804d0f1e1e4c8c48783012246644038066a30b00f48c240d782ce035c0b15161822e45829cbc2151ce54d1e30d83d6a673220473942a18542041a94ad29508b5484e99a8332a35f00f48c6c4412471455652f8e589cbf297c72f508184320a72821c43d0aba2022713c2151f2916ae2d586c303453866101803d1b6e08b414a8e1783924cfa6dbc04d24e92a1e975843f150d363608f8160900f033c1c78237100d35d601e9154953b109454e4347890e0d1a62ec6cf0da21922612c47b1da1299e1eb8a2f887e4b12509c43f2471099e0e9939726a901d602b80a300ea472203ec26700fa42923f8c4450c0220aca1984db0a163b147258ca51d8639b42b7812d165e040c20a852102c61f7e1ca836510bd142e22881390ada506c3e4416d836a05b2221c4f527910c663758318857f0fe4509407d84ce01f451782bf0a16083c95e803d00fa099c86793090f261e0c2214743984a147a284c37102c1110e0278a6684cb505c033407d84ce01f47464173888636da03ec0f10146472c02b8267057e02041e8850b08164634467807d002607240f581ff1b1a21741328137026604b462e81730e86389c3f88d7484cb083c07880a300ae020449a8099045a385c30083c502be05742b783a904ca1f7c3be85092426421a70bc421021204048214d8d814603c4205807d07a2114c9438935026636fc0b9c1ff03d6102c078817295f30f3c0b8802c8e8736446ca89fe8c13042481c44e58c1213943f7450b84ce437a276c6010102022c3cb878f0f22221c956882f09d9099e28583f704ce428a34bc6bf0b6919e63a186790ac913b6276932084cf0afc28583f507ee4f9c68080a301e2099c03e4439a35e4c22133c1c901e2028c02b803d0d2e083c98487970f2221f43f0882f04ce08b48d980990872114c09b813308ba156c0ff943d1c36484c6c646978392028c02b90811c2e38648d881eb03fe08b499c464b887e192a276c52b0c9102c605880af09d9142e15f8af921561a5c2859346a43f042480d450b8c86142c8518a2b827a4aec515921e8a1700f492792c101164af449c879108ee20bc22f855b0a161c3428f9106a79b10fc92746978d2e2be47424a2b901a205c40c878d2756284c9d6830102fe28aa9a3d42908b620bc41884250f064c5c6b190a2a2ab10ec8d44af9857e00f457c820f11024c2495e879108ee20bc95d845b08be4c142ad870d0a16455428f907ea2ab0afc57c803d26121e44417845f041e4af422d93050a161c342ad92bb25d61e4c3c187970fc211dc3bc857f0d2e4d1c28f9154a68f10f4386855b1252147c75c91510272455c3b2826904d608b40e48aa7001e007402593d1034e019c1b69346a2bb081c8404af9857e1a5c57c915d1d26435422d882f084a487e98b88310f06358a57cc6970c862be474951c586120bba6b1c0c527591a5e9e6921f23960afc9fe943901e2028c205807d03fe07ac1e891c5026e04cc0968d6302e750f44ff81730ade1a2c34b86d5091613526b1c1091ac54716a0091a7102220c48e28456a803045c83293fb8ade057a9f8c21520994f36855921f81e2028c02b82bf007a4f3410793090f2e1e443f0882f08b610e48d9822d243e099a9e6c2bf014650e4894822527f54d3601e92c0a5eb00f409e92bb0afe20bc97a81a4a5834bf4045526b905e4aea8c6c043231944a6103905a9a03010c4674ca5889236da643c56b09de21ca62ec1391c4638844614c5988a204e40504c4f8ce617d240fc44511b613bc24685551be21ce440f8887146d26be3008b41237226ba612c97702c10afe15f8f2a97eb196432e85f495f3435401b933d1116074c8944ac78db61b5c2a94aa58ac632a2413c40b119d0afe1e882bf07fa0fdc7b28aa5087a209c79d496193fe2c2c03e482787fa0fdc41383d1154a0fd41e291cd1ece015c07888cf0c0222940098f150b160824909896110ea3d846db86951dfd209e1e883f5239a346468b80a301e2209a552d1cd23963d8a543cc87146d243e5438b2e904f4d348e442bf857e3c8a374c56308bd199e17781ab0dd217d215fc2bf0cce10ec413882f08be3d842b18f68904f10ec2128b411ec1199e15f86668edf19cc552466788b620bc2128b411e590e760278826857f0afc2b78f31073a017402f8667087e10ec21e89291ec63d9c68c8d17027213bc439890e8ccf006c34a804b24f215bc01b845b105e20b4418842510321e0c98c83d700d21ad40e78af919fe33ec78a8ef5252e021433384631e36139c3b78ac695f300dc025845b10621e0c03481c9105e10941eb857f00361a5402f805d003a003c2b781a705522be45fa876f184a3d9a3b7c6010edd30964168819252e1b4c1e28f091a6250546db4bf588b620c43c192db01c620bc212931908ee20b440c856f08a622dc794929707de12342db84d109a61b542f586e70dd6280c177847512d2261a57ccf2908b620b440c9297091a236c7974827806e2fd21cec39d2821199e46d848d252e3c521cec39d087e10ec7b3843d087610e42b78f630272236c277891b01421284439824b1252345c487439d8ade00dc22d882f084a4c641eb84770afe209c57c8c251e6618043b7812d09ea35ec99a93c91556147c1ce866722f607240d5933d1a311dbe1e2845b0ede20b2612c82708b620bc212931908ee) (ReplayFast.packedGroup 6 0x58a1c1c06b007a0e0c3cd8a2b08a619bc6e885ff1b2a162c5144d9594560e0c3cd806b151f37046de8d9a94570e0c3cd803d1102207a3cdc06b04b608543cd908b210628ac547481fa1164b04841438380d600f440f838327e6162c6db8dbd0763421c6c88d950ade29dc08490008707190c40f885d0c02096c01e8215042e416439e905508ae15844178833084a221c41b83d714d6161c30e876d0ed20e0c17f83b10dc5207e52f806b014e04e42b687c9045a207c0b1827d04de2dda40fc4510272085482b8e73103e414a426c03d109938768dc861e9c331c4c01e8081078a18049f9941d0b1621d443e81111c9620cc6db93cb10b24002479c3bd11e5374605382490f924a1c95c8dd10cc9385e6e18dbf053537469d4829a9b8336546c8829a9b37029c12487c91b36367414d4dbd887a493a6dbd3cd2111115e2b084568f37080c05382490cde1e6c14c4bad86f22eb2402d1d11009367e8c286249b27112c3f744138892104a6c7c7132839360e1de83769aeb297c7454c558c0242d47fc8eca951f297c7404495a80a1e5a035c06b151e297c24a8e8c951f2b0c03544138e26180404083c50abe1374725841310ea0f4c30f491fa72e08541fe9054902b11dc38687428c3f180430f47f78e2a18923cdc3bd1441103e36b866081f31374289406b910203e40358f94811f4fa4975406b881e1e6c03581f101f2023c10187f7105e222c7d547f7822e3ebc01e842507ae0f54084857f08ee3e248bd81a30e8613d4403440f81f2103c047479b81f23eb2035c0f900d602a472c40f9811e01ac44080a9007a1e6c99c80f908821fdc22082171b0e360c963882d106246243c192988f37023c035879b151e11040f88217040602a401e8081078a4b1c417842507ae0f542bf861b08ee45ec0d187f309b6141c74381091d1e2054733479b83e201ac0478217040602a485a83bd1d1a1e6c14a866f123e1134223914c923f045c10b90b50406220401e8081078a43846de8dc121b6180423284250fe604241eb83d509b6403c2bf847722f6068c40ac743100f0da4082479b9d1a08b43cd8447219d1e6e01e879a8fef0ef470c866f258e4ebc4178833105a20c4212888723121e0c1eb92990c3631746cf44658f121e7494c40f991024152047c881011e03e42328f9c81f3023c03592bd08ee02a412d803d01f235d4509808b0f2220bc91c845f123e158c3b2870d0e2a1fdc1de82190e8631543378ff08fef096c87a40f99f5a023e035803d01162204054825b011e463473d8d8f1b26201c40a907c811f01ac01e87790afe02a40f88db70432068c07c87f7231a220412d803d1c5219bc04740f983e21de42bf821903464af423b803d0116220412d918d01f2023c3378e2d0e1a1c4c3a191611c3e387440347438ade147a047c03d22d2038c1de808b0f1e462495e8477052a08b40478abf023e1d0c08b91468e8715bc3a14db7807a01ac054888101161e4c3c1878f2312096c07c804d22d2242c6db8e171c52110450988ab0122374471c93949c2f00f4045825b0c86205486c4db7807a01ac05480f9231a42d438a8e2d007a4634045825b0c86205486740f9807a03e23fbd18d1d9503e68c68e8c80d71fdc10a806b01f2297c70b40f98fee01ac52f8e2701f237e46db8e969bf3045c8b140f980d61fdc52f8e271bf219bc0f88203007a02041e28e65077a0a4c1168fb5088236dc9638ec9105e047c21283d707aa15fc30d917b0fe6136c07c8507020239ba7dac22d007a45842268e8d0f371e6c455879d084a03141ea4e659bf219bc10b90b51b6e3aa49958ea69c4f37e433781f1040600f42b78e27077a4cdc1498163045a047c7328ec988824b1c92180949ccb08b407190e1089a1e6c7464e27842e42d46db8e869bf307c410b9081216a36dc6fc4a878822144a3fbca8700d6096c01e918d0fee4ff452f8ec8950f07c40ba806b04b600f4713866f231a297c7148a871cca0ef410c8293045a00f48c691610c023ed40268e2d16da1d649a14fb5822e3b0a543ca5f007a4634337856f150e42d499b80e322d23a32732c03d231a42d438a8e2d02363b0a713c7f714be05d4035825b007a389c8c68e289c4f1fdc52f81f1210201ac01e918d216a2a1e38a803d231a38b47464815807a46a23fbc64314be01ac12d803d231a022c74691a9219d103e10b8fa680d701ac7138fad00d600f4232858b081e28a239dc58b102a469a232d34d1f3501ae73294010cde3eb410b820303e2297c7db8fa7077a0a4c1168fb51cb210fc300803d01020f149758a87105e20cc418873b0e7a10943f988870f060f5c1ea864b0a0e11946b18109018a1fdc0358867264d3996732866f1f5a00f450992c11fc93fe638a88e89ccb07c452f90811f5a096c01e8d7527a2500a6bac03d1cca3fe4321808b1aea3f9a7fcca131ff1500e87a924e881f103c9274e17a0aa08547398db7807a385c6db4df9842e42047434db78882085c10a8203007a36dc1168297052619bc1de92c7275e20bc419882d1062109444391890f060f5c94c861b18ba37e2a00c1f1042e42047d34ec99cf6500c76453fd807a24944408d8f1b26201c84551a9888e46a28b4c92513ce4762716c9250f2e21f4a0586229c533b2c7148e2d22d2201c4925081877a42028e1c57f23854f469278715123d)) (q (ReplayFast.packedGroup 6 0x36f639693bc8e4b1c949a94db783021ed2503c693140d35d63f3808a944328846ba4daf822e384a6bad0132175201e0d1917b100d338e0f681e105dd0c96097832527bd2c8e1eb83d50afe11dc987484d88764a12036ca5f00d9203e05b810486fb07040e182ee835f045c7d7406d86fa3a34407803d00da022c3c9881107ae4af403583c504b606ba407cfad06fb01b48d78e5900da4af401e808b0f261e0c1be8115018a4eb47e4437d807a022c3c9881107ae15fc671821d18de46bc1be41af8d6a022c3c987830f1e02040d7437d807a022c3c9881107ae1e4441787830f1e206495e884d022e36f2036c06d145601b4671820306fa317a036cce31b8a203c0364a679d0e0844739406d80da045c232c115216d01b603681151d0d01b667184410eee00f408a806d0afe0f5c6d7846480db338c21b82030ce218e4591872700da07c40d189771b6e1eaa036c203086e2c8c01e806d14ce4eea407cce31b8a080c4078117077a3a3c08b82030ce200f41e28081009a35d41eb83d5018a02fc8ec92d50f1208b4006829502f607c482b4dc59b8a04547d34dc5822e080c1be8fae9b7b3fcc6de843b1fbd36f697584590ac20e747ef437d877a19c421b872d265e36ac93985a306fa4d941628db7852a096616c82589b6347ac3514da7a79e14826cdc6b508f2181a671ca5f19c506be8b4804d256a0c041328179035d338e6cd8ce288cb013401e83c50102205c212878d08ca476495a817701761dea6bac04d101a205c40891890f1a20c46ba4d9b80d6437c035803d258e20bc41884250f060f5406291d91d25096616b82589b2b1ae43994d8d9daa3b342b08ed2911f223c08041fd83fa19c410e93c49b0f087431c8729233d290e2bf8a4299ab01ac74941af835e15dc92e480f807a19c46378cd50afe156c1eb880f25c501b62bf820300da110401e843716464eec975933f105a20c40bf91890f06361c94c4d75a3b21104971809101c6156c6c64ce78e5a10dc31f4ce58ce22cf2671c06b1f6533868c488aa8a7b113427381230a7931be33892c898d31cb49874c5f822e436a62ac5b72849310695192e524422afc0db819723b64df2547c39b0cc928ae08a90b491e7090c4794a298db21b542fd491f85520ab40d048f3848e0bba43cc117210d213608b8e608fe302dc3514413855247120a1c05f27c501ae52f806b02860ec674b83fd21c501ae52f806a85331a34163406b80d60ec4229866f0532029c12487c9250e050c6e886150ea2198436c829b1c5636f471a43b18762104a39dc11b021e41021d8c3b10e751e6e597841515b51cee0a193cd21c5104e0a190f08763085c10a8203028601ac05383b1277e0a4c0e481f11d06423499d90848763050c10b93bf00d609141208203014e0ec46eb8dd5217e438c86c813d0afe494c6d388c302b90ec610a905e8533029c943809d0492080c10b8299077a0efc6d88dad03150e0e38a941c828701ac0a18a2902860e0c52f806b07fa0fdc75f8ce319c20a6a0a1c38314be01ac053803d028607c41d8873b0fe22134209879b07f23b0c6728ce7145631523cdc1090f3521361c183b100d61cec52f881f9d8a0fe48a447f180d6029c10b8dbf216a43746e183bd11e6104c120824521b6494c2b781668c3708646d343b187ee0ff46ba41438c020e0c52f806b014e02041e2861b02861cec86e84130762162c3108875194a1e6c1fc87f08f37384470790391b36451a39dca5f27de142e05387c9048a15b409c8ac7248e017c228879a8287180452f806b07ee0ff40a184130a1621d4907858b1cf1142e1fe83f7078a32946718eb919c2366c7354143887e0ff41fb860114be01ac0538081078a050c75c8713283a21d443c882b255a204426d85070a16488c73f414387fa0fdc52f806b0ade3aec1fe83f714be029c92384510f92050c02f8ce319c2091417792530e75186e1c18a5f123d0e0e426861b070636f4514806a870701ac1c181f1103e2134547481f814e04e42b687c9103e09bc0b1484d822e01ac1c181f1007a186c9f9857f109a161c30086431b2a1cf46db8c4104323fe485a4c4183e205d412d897f27821d4c62f8c4118da17542f58c6918de06cc6e0c30325ed36de224924e9b3715bc53b4d9580d60e0c0f8803d0c364fcc2bf884d0c02029c9e6915f1c42388c2b78ff9216a0ef410c88f31b4e4c42426c0a7248e04e42b687c9103e003c02f8ac7048a09bc9ff93028c370e0c0f8806b007a02041e28203103e2134514861b151e10f422b882f084a4d1c9524a8fa1da372c6e6829a8c3701ac101881f042e2a3c0358203007a02041e2843d08ae20bc416842507ae15fc30d917b12fe37144a990150d2a43a2426c06b070607c4101881f0c8621746ca8713265643742af84dd08f621326cac06b0406207c10b80a7151e365486d90b51b7e370c5154d958e7a1804101803d0ac2115c4178833084a221c41b83d714d61874116876d07520a4a547c0a721ca372c6e690b9145715bc1de88f3266e03cc988481f814e491c09c856d08a21f24007801d00be2b1c12281a105521e6e929818b0e770efc92d438387061c4c3cd873b103d28a670b90e0903f01ac05383830f36386401e8a8f103d1e6e1c1806b01020f1410a879b0c0228a482c8e4b105a4f2c82a4a29814e04e42b68a21077a) (q (ReplayFast.packedGroup 6 0x1c843138727272149560968934a41b013c92a496992d248329e5d313277710ac8ca52a780ce2a743c4519781a2465a8eec0f127f5121e2439210a37b106c9dd4aa7849a2a9a38dc6f50e364afc372430b836209748ee42c186160b02792c19523e132fe95391bd197e328a510ca211e494d1e23b8512a33700d40e9919aa0df41bc9e552a78e724d1a53fc207254d07860f08a7e828707940a14173878e05ca9f8c20f27e1224622688909317011c4c54c878276321a0b6c57b02d936ae10d8daa9c4b0f6c7124093888e024a512c44f14494ff63818430a7e71e449aa53ed876e05929f4c0450b5a07dc1f181a326f6240a620d189103231029f1c53121714f4620c8550a79b0f1ca1953cba2f242ea472c0572392028c47251af87ee46ba9dcc03d1cb1265e078840b2771166601a81d300d1002e2cc800a81cb0e3c18081b101ca265a9e2c7b902514ade0e992b6a47b116c91e91d8a777185462553b7905e141499053a980d601f2581c0370f06204458192b4965721f4595525588760fec92a4781a41e1e044495397930e093a46fc3a911bd486e226921aa2bb083c8ae503f821240fa894c20f22514e56154830b11854e3601d808a85d70bac9725385a03243fc0918fb8a6fb19641d2874ea6a7081c1079090a69b4cbc864427984f225b29a3d1bd268e32fe3ae8cbea68f1d546504cbf8ec632fa13ac27506220bda410c82111414ce67a880551dc94cbe10a820f20c14c6e8648f3904123c4a3eec7dd23314c461ca894484cb00cc132530b80fa02aa981c131155505060a08554a4bf0adc92f81daa4c31b442b99260a5ef4bdc105820720d14bde879821120c14a9e108909e9e973d2c0868efaa50b183c2be520d879610cc93851efa342490c22f4543808647bc03d453f8a8614fc21845b18b62011c0d240d988e6036405c5161809a483270dc03b2319207640e93aa9bef0e543854d4787b601ac3e48db28d431a841ed806b1b6635fc3e4c04703e2262a350c3db042a00ec8c68d4687b70f6c6d98dcf0d424a9c70d8d05055219c4413806d250a029c01e869d05be36148b0808b0f2220bc9758df70c1a114c12487c9276d4a9e1fe8a5f19ad4a16087811b1aba35ec6e34e1b85560aa41de821d06e9342e1fe8cc8973f13ec15582af1c351f2612487c8904f086c0f885a70345202e396851e8d43202c6e786a1233e169c2e1803f104e2e7a350c5c3007e342c3508b9e9a1733246858d17271a33f25cfc03d258236e2413c2a90406068c0e48b9f19ad202e413800f005e010c405919f1a8e461c22086a124712d16306843724e1202e051880b01e2102c9f682a9170e030c5a2480b8d42028c40581091ae239661fb92c0904f39644138d469cb3373c17082df05aa0b8c72c8e21250a1a848c391aea50b0aa44f8524981e2102c2684e599b5239648c3c3f71b71396694282e105be0b5417191af1c4138a621d92a7105e356a6d6ca5f00f931be15582a9077a08641ba4b8997262e241a18bca964f0aac15780fe8f0b10144e643db87b6373c21a85a5164d0f6e1ed8d471b5a467c6e78047008a00bc66b804d1afe31bc6d486a103a61e141fd8db898df31bc08b8dc69b5b36b48cf4e1b8262041a6d6c1151b590f6e1ed804519ad36be21a924892a70aac1578e5887b7373c1ed919e90170aac1578e2887b70f6c007804704061a8405385a519ca026c09681091ab91a866d482071afd0f6e4a98daf1c5a101424283db05aa01141708047040200bc0458791105e0044007869d0d420aac15792f71c36202c3068453230e140472cc12d01fd386e34f856d18b204e42a991751cb2196444592eb1c354bde34f82e10d420b8c25284ab18b217e42fe86550b95254e4a98daf87f6169498a8dae92a7003c053924712a600bc405c80b24714b560e485a51cb14b36417882d0f22462445352c99ba608d46a34ebf806e3afa943c4350b4a18da942d19f041636b24f8c21f0b4e27c2939ca3924c70cdc52e525ba31220b46ad51c58816239a8dcc3fd24f12e7e99e8db8970b2e145c78343173d46a61fb806ca33f0b7c16a82e305c238828c9c21b123d262e15682a9131546161fe806c923f07bc48f45c387fa170a8b0c2111b590c7612484530c1a19b433142cb85960c728a6c66b0e9d35ee27a8d7aa1eb08643968daa8017168c8c94007800e002c95650b7842e0e0a73dc433090a484473d92e0a0bf1b1c3514e39806238e2509c03114254106a04882ca02b168c96650138c024c6a800c21514253fe65178f309fcb11fc8c94fb58f06498a7d3c6d1261903be18680ee9f1325dc14a48b3884615a424e88b29dab20bc41884250f06358e6b193189d9316b498a4ec58b5a10142fe4ebf809e0fdc417882d1062109440c878307ae4eac034857f0b6e07242fa4dbd886e36f273dc57f26152bb65768e2c9ccb4f2c43b8d8e9cb310142fb4e3987f6111491c4e35a41e15fc98a4d87886a16943388e2d0902361a716c435080a4e12637c21d0b4a31ba715c30303b135660228d589c5304b404d8421020d389e82882151e4d388e4e0818113ad33e6858821120a128be51791a699ef33e467b82ee9c43342468282ee923f010c48f4e1f887e10f47be4e198212409a70bc12d02b909ee347827a9c271b6c2694dd18ade32da6e6c03d084a2c8a6e2c0d104e1) (ReplayFast.packedGroup 6 0xef40a583b50aae104c0f2917b01fe2dc45be8199189e083c30e8e9f220e0fe45d24c4fa6fe411a5bed13d041e43f25b8cb6f16ea2dac5b88b4907a603dc81841bd899a06f41de809e837b055425b84c90172027c1b78baf037a50fc0a583b50aa62d4471884128cf3083c87341bd861a027c1b6804901721324631836f175e0b940a581bd058a20e4766868d16fa149c3a841bd813e0dbc1b680b9099212dc0a580f100922ebc33c81e5037a38dca0a824b2866313a0dec527089e19cc0de4679861a027c1b680490172132425b8c6306de2ebc172814b01e20bb433c8e370a4e154c2a8870509ee1d3c1548ecd057a5062766c2c510721a945bd8b7916e61d844b74e3785ca0fd418680e318ce2d443a883790d1a0b140f285c917ea25fc8e34c679d9a3dcc8af8fed00624bea631c4c907ea02e4024809f06de038c0aa80f1175e3a7c8878033080a43f403e92fb1f7d318603e910097a70854873442f97a610bc6334bd38a22143c6304b7d96f62de45be8b4916e61d541c94839a6a63dd41048f18885f143463141b996f62dac5bc86a7270100b62168427005906665db8bd307a62eaa0c8d12923cd02e60ac80b882df17f42fc85c50ce502e6024809f06c20dbc18682a90a3e43dc23f84c5098612b40aa814b076a4f7c05c816f032206648be883905da10bc0dc857d27ad05be1b093df076a0dbc0b78839a87e104c2a98e3682df0db44bf83bd02de20e4a1985f8907317f441c86729e971a9c41041e383c63d2a38dcac71c6d171e2e38b5307162e4a2e3cb5317962f245c98bcd01ee1a9c3aa871a88e306dca1240d981b202e423884ce80930124a1f809f06de0db4663836102b205540a583b50206171c2098e378daa1b6c5a88d771c6e3f9666283e48093027c1b7836d009219c431c404982aa01226bec10d02123de2662c5b101ee1a3e5cd8761172516c65a9876116b50f965cc80f716b101c620b84290c7d01260788049013e0db40388f4b21ee16c421a83e48b63027c1b7836d0c720b9403880491e9619ac04f836d21ee31a4186814b06de056407182c50d1e1a3435e874f0b8e12942d8467980be026a2e3c2d116ba33142aa45b1899e154c5a883f508de2ebc766911504ce3dca237d099212e423c83b932b21110126172809f06de0db431c814b0cd6056403882ed05a20d8407182a90026003c008802f002a005c07f809b00920af42d8804304a6071c2db85c70cf212b47f2848b0d3611bc3a7855116a235f482291f7822e3d5a822c1171c9e3db47b18f7f0ac6500a6bed1f9208919e631c866b18d22ebc33c8ead225e207489b4679975e47dc86d8d7d07fa207491e8fde809343dc078804880e319e4038819921ee012671680488cf319e40f290f68cf307ac04f836f06da18e42f7809f06da19e463483e303924dd4862524f87fa493a9bacf2d007a436c868933d1d1d19e604f836f02b205545d741b9883a105c0dc442f885e10a40dc43938dde14cc1c98678863f0e2c18f5351a6ea22ba9a7c349270125be36f80ef92de159204fc09f01de0c348db5229883e4d42753c057013127ae84f89eb217539be35e87aa94170c0c0d881da92bb0c0c185482184ba48a2232d0b51d460fec88e43ff90420ffa077c15912ba0e64174943f28364dec18682a902aa4d3c3d5897701de1b1c5d78e6f0206282c94684651ee63de47aa8f6b16a2158425b8ba29cdf03bc1dc4baf975e505a5e0ce6f1c9a043c753429786920a5a5aec415083215525a8d44517822d742978b50936f26dc85c4f4fa17e42e42b090b4978314c42998bc092bb0c34a15841283870e5c0e184128bf73f6c0368ef2852f1d8485f409f813e17eca0d895d052e17840a58f4f077213240774f4f81fe45ec9a74f4b82de069214bc95d061a0a5c36387aa9c33105c213851c92bb07c49a742978bf60a5c26685f4852f027ca198155052d027e0ac80ef283617ec1fa828504de0a1c1db814b013e0ee64ae8357022e38621abc95d1e95027e101937b27be040c9468421083210ac4d9934f013e19940ce821b06ae51241dc8119216a42fc85d8e651e9d0ee67bb8f7307723de2a24c06d022a512a2fdc30d0bf61eaa914c1b11b8146460d88e2b06061aac9144ea58daa1b642fc45fb8bf61b1ca24828d04fa0a1c148941b26f64d3c0a5855712fe45ec07f919101322574a258ea500da3d2a752d44b1d4a42d2a25d11f022e3d1a752c3f707fa3a92a24c15901dd17ee2fd934ea88f14e497f45fb84e61af40aa81f10bfa17ec0ce9433052d51165e68bb90a722d4aa21c5a70bf9510610b90c8a3eb47d4766543f8dae0e6c2095433872e1b640e28412a8571a2c3d554298a22143c55e4baf8a22143c5d754258c8e45c2a11c05f04820262a0dc30d072a1eac346832ca82f2edc2868bcaa82b017c04c41bd97662d945ab8bbb17b203541818270837306f40dc495b81e2256a90ec0f12439504620a8662a81718a439b52ab810646243f7809109b64aaaa04c5df09b150162b090b8a8070fe4954d2a91099261e4c3926486a700dc1a98924a803110440688112312206441893fba4424b942988458a723065416041b9837200b28d2c7030e99459e0fb80f1114a459c4bf477b854a0a9c3bd418d810e114c8d241898026006c1ca89ff00f500160c680050311048e0918ae48c4f)))) (q (q (ReplayFast.packedGroup 6 0xab60f780a912b5085e2028ba68383054c04d40cd819a07046d440cd89fe03348cf820f1b9d07063388e250382033410182ad05c6085410b8d8485c733f41098d0e855b0ef427341c1819a080c15682a9123e19bc33887c903e238940d081a3005e15fc0e08cc900d6336a0e0cdbf18de07046998d131a76343c1fe83d70e2a38720e0c06b1b6503362a680cd0ce23892066c54d019a36fc52f8db907f6335a066c54d019a1a3c16f869d03821d3c1718dbe89cf0aac154837485c736e46ea83c71cca371c21f8a5f05c20b7c16a82e31af60a7c38d8a131a4e33dc2738561010a501a38dccc908d30424666429f88a215ac09c8940819b36fc2a6871b019a0f6c347829f08d2483c43f887d0f3220cc9c692eb1a16344a234c0cd0d1e0f6c300854d05560aa414f858b1a26383401d88e90e1a1c546c18de8853f0f6c17082df05aa0b8c3db806b1c41033638d868f07b618042a680cd0f9236846678cfd247600c4474857f0e264c546cb40cd8d1e0f6c066938d0f2e21f4907857f0a9a070434e82df0e9e4c541ed938d0f2220bc990879710fa00ec30088e905c20b7c16a82e3053e38cc38a87650eae278c1de8c5717410a7e1ed8d8f1ba9033638d868f07b60a7c6648cf31982345c809803525a6222c40e8083078e4cf41fd85890b0620bc0d981d502f249d497d877d2862003411c80cd283a1bcc2348a0e8fbb14149e647b79a26351c6c4471b94be1532347c1c11ba50afe01882bf011512b625683de8a6f08d422687dc857f279c15f43878c5e1d54546409587fa4cfa003c43f0c0221d44158c5d10fe1f8c8c482351122468404a826926ae0e1c003853726c61be498f461d8c3219ca2d8c6011ba5167602a8447046a1f722a6c1c10ce613fe30c842f87b636fa20ec90d06431d74482431b887a48e20e0c1c11b7e0b8416f82d505c6388466b89250f2220bc4458db8838307040fb898b1b7e36e417082df05aa0b8c6d993b91c410c365c6833717350706335866f038236fc8cf8225061a021c02b80a311a223b2186d22f0f2220bc1868d571aa210ec9dc845d1a9a158c1c48d54861b110422e8db9277236cc6ea85630712371a165c7970b7a21f423b94350c490706022802f233e36fc6d9807d230e46349dc8d50833f15341d380dd0ea21a6c252419987fa00dc026844108b649d497d933f105a06c41809189061602443e3809f871e033c757401982aa0062024c547136500b664d80f71879006604f814b003205640cc8049061a266c01686db095a0d841b7819f1fca0dbc1b68361077a4d940cf81c1175e0aa47968baf066a0c6c80e80ff020602dc16584ff0b5e445a18dc20f06422f7c5cd8b67176e2d6c1c5831b06061aac9cd86e28643107434787610d4e1bd419087b716c510765cc8bb50dea0c8435892bf0e3d07065bd842f16f1067e5d790ea805b01249b2809f029600640ac819906c20dbc19a802c83273a7c08b8e42805b00b45c98b9917362e445a6868f0a1e14c46be9049251a45b2016c02d16a62d1c5ac8b5b0b620c0c287861c805b03dc1c58193037e00b45e54193977e00b637a8b5e803305640cc80490d8e027c1b6836106de0cd4186851f21ee064c0cf84c3095a05540a593df01b200640168b57083900669ef80d90a3e11fc0cf819b0d8e0aa400c801f0e3607040ba859d0d461bb45a48b4b16bf03dc5b04b4b96d62e645af8b9b1e962dfa5a4cb49168e2d645a58f4b16b52d8618f87fd245a2d845e48bcb16c60c0c35386e296c30e2c0df8b61177a2efc181876102991076290841d24012dc6850820f1e4d16f601e85bd07b12d5e1e683cb082e148424548af9e6a433403590ee91531c2c4a4471b8dae1c6a401c5a70ce51ede3fe922d0cf30c0c371461d8d4e4d449c045c78d561b7a0e1cf2d214e081c82b41c1872e070c0e041998972132c2628049061a266c26685df013e0db41b0836f01c60ef40aa814b01e2169c2d68199251a147c5d78c4f174e06e45bb82cb841e429a0dcd1cd1ed60ff47aa4199877a0dbc0dc819883c73bf40868f5483732d5c5e385311775066628f819900fa2ebc8fa8c66833347dc89d40498332131404f83bd033243dc0ba809f06da0d841b7833502aa012425f84ad029606e20dfc0d50a6206fa0dcc1b917962e6c5ad8bbf0a6203dc1c580d5037f04a43dc87b7107e1fec24b867f063d06e62878bc316a62dcc5dc8b9317921aa430e80f707161b4c06a82a30dea171c372943f0ffa06b440187c10b220c0c2b98b63037e2f1205cc04303c5012605c8049059606e433c90a68373055404f836d16f22dd41b78b7b03320d8419a84bf037110be3b08b7288273dd47aa858b1e3106660aa809f06de05645d7819887cb479c1048f0c83330664165c0b91e5906660aa8198837b0e641cb8ea683330564209809f06da0d841b78335033210bc5bc8b7516f606e65b98761037a06e20ccc09f06de2ebc0cc41bda6ce19020ccc1bd0172066416583e321890b2e04f8361009202e40de819921ce0854107814b08260dbc00980ff059640c41f28cc5227d0b2e2ab83bd20c9066620981bd013e0d841b78335174606645b8861d17a22ec45ca87610d4e1bd49a788af115248b411e82cb25bd2dc605c804921cd104e0de80b90092027c1b6836106de0c3436a86bd01e2132c0aa8baf058a) (ReplayFast.packedGroup 6 0xb645dc86990e0a1c0c5e58ba30df650b429386730c6224ec218845104ae2e945e88bb0974b30cc5d28c4697a30d0485f80c3182e1d8460f493b9276030c51a4bcb8ca6172a5e4c6310ce52f168f486e2976f2edc6084bbf9852030c5f14bbd81aa301a5ddc04125292ee61cd914d0522089a5dbc76106b642fa5dac631044d0a5e14b8c369763030c60e4ba598e2324c5ff81b111792e8e64280c318192e86184836d0781071636c81c505dd2e7e32f81c50cc92e6e01d82110115278e389856313c52e66306866b0cbd1c2626c84d10dce1c225cac20b2175165e1038f268b27164c33b8596972708d48654191972206447984b9183220f925c6c5ed09b12cae36d943a95af158c5958ad696ff183421b845325722524501818c96fb002c0c64b7b843e18e25bac4411ae9278e98289a69273042449c89e31ccd0e866598cb50ec63272199c3a10665278e08489e3201d2dce0ab807a93c7297c4b0c10912c2120c4f1807d16e6083c9dc900c902b162c91188150c492dce01c8f9108822dcc3c8882f1ab640f25b9d355200a459c2bf813d2079278e216810913c52d9e3f3935494f710f42b089a78fce4c22241c109007210b44b084ff134e3e2c8108115213e1104241901916ce1e444178a7a96cf49bc7fd91670afe04f480d4a7b821210b44b089a71f1611046ad901a8907359c20484831432156c7fd87e724dd120e2198045081225941ef859b0b52120c50187250a410166078840b0ade47740b3839900b1269e6d689a6941f04cc9cf4961822a0424216896113c70e2480549a7871240624b0d009007229ec1fb900c9273035c4d3451fa7ae4f6423f8724885b045c084901085273b5444540d78212035c08b901081af042401c811501ae10b485d829320460ff44b0806b1f1a283c80b442d822a042406b842d270e408a216c1150212035c28f90b909de10b485f451f822a035c08489e31daa4092216c3fd086e15bc6b48d6b153a148441787210e4e051c4f192eb129242e45a2902a852735a46b58199951613c42798a6f2629035e0848199090a1d0c396870d151613cc27884ef085a10cc01c829301ae081c10783db1af2168480240d7821200e42168199151613bc24287430e1a1cb414984f309e210cc27f80d72042359c10a85a11ff50a4e91c843d1272412a06bc56f077a0a4c24287430e5a2a2c27984f10866080c06b8d431f22168410a8f86885b06641fa83fb02122a2c2b784f1090a4b8428f859b1ae235cc3924199821210b45b381090072066430c872d1a960f6c53d9019206615bc21e8b730ff2158481b4b73886e14846b78203040e331c7f18ffe94f718641ed8d4b0e5a10dc2b7851f0a4211dc95e8203198e4a5421e8d77203e3f8c1039002833315bc0cc4a0f841e46320cccb6700c6042401c8b730156283c53d8d651ac240647c5844114a610940cc83d694f700e4084820f206a3e444ad9319018a4bea507c06316e602ac0458791105e283c6a08f8b1f1e350c7c892eb257a46e47c9847714f63e1c45b93d896e701f480c9035041e4b048164b67821200e412d83bd09fe2d9c101808b0f261e0c216856f16e62dd4053933701c6019c027900c96eb01b47c74b7381161e3c8c48441009a45a49a4809096cf10b41de856f01ae01b47c78293888201349a540d78ade0ef405380d702c64cdc09b8b73052607245b381e896e709141208d5f24a52d9e99e8d72885b0ff4805400b89e210b4210800a96c70c2418881a696c32d3431e4b5f869e28e25adcb4d043e01c25acc8d3032d2d4e21484270e162a444a487550d7a2a225a6c7230e5225225a5c4dd0e2647525a4c03d0e5a48cc31b820323852d1e0db8647032d1b961c586e502521eec3ff4b0b836209840ec4099814e1a54096801b0131284e1d6820504d110364098811235620c42068512941f1104529487f8aba13749204875889e20349dd88908f33083c907887510fe46243cc91a100024c224f3c3fb1be9278e21e92ef0ac242fa4b0d3a92175256e22083fd258925061fe92ba923f1bd418f4201862206ec1004913812e3cda2abc5ad080a155a448c3f7101a204498988310ab6213243dc44b046a1cf4327482ba5d645c49d547e389ba2b5c389855f24a221ea003c23510ea21fc43e800710561f8c419889104d21d7c99048ed881228623ebd33f24ea116c97d81cd03aa20b48c48091071e033c3eb47c98ac2323a3dbc7230d4514660418d9287271d5c1c945158a32145238dc3050d4e4da21d9c39b13650956287825507651a863558463109d1a7e18786bd278647c2076c4f90a9d006607680188d1f1af49af46178d7a0c3c16240df81be4b2a2d8c36f078115368d289070c7901e621f93b280ef1cb46d3405980ee016c02c896080ef01dc03c81eb161513fe17181731b6511a61fc806c85c710bc6d4806b1a0905ce6d48a5f1b5236fc1ed8d050f9205cc10a8d7e82e736a468284691b7e1f2417189531aba022c6dc843b078e0f6c30c80871a0a020434f869d0f1e05cc22892370c2e16c43f784db09c24a0c6e341738f1e20641ed8cd71b964eac0b985b70bfe244c2d844699b5211a46df8b9f1af634146a382ab055e03fc08f84ff022e33a227fc11707b6365c6aa8e2f24de139e8c5916088d336a46828dbf0d4211a41fd81091ae10b8e018803b199d)) (q (ReplayFast.packedGroup 6 0x207494a85eb105a20c441a81d70da215cc35a890510321e0c3bd9377252e4b6c44b889901a22ce4350827109ca21c242ac3cb219916561e58b0710a905361e58ba3029a165442ac3b1226a0fec75a4595974a2e8c0a688e710aa23d447f85eb0baa17bc48288f9119a4de4354857303a6225c44f8b3910a24c9c1498594974b239c2f088fe90ab109c20b83cb1d6a3b0408b8ed30ade2a74935414d97460f2c89c8ecb076205322b3c5eb11fd05364738ba5118a109c20b802b002e007c01480e7022e458c2b788ef0ace2154916814d120a130428e4ba5a29e013c1e59139007a109c20b80e309924a9c6fc4ba3a38a2c1e00b801f160d2a1e1e590cd007a396486c4a3b94920d245464a379e0204347b549f582624a324ddc4370e421f4a4b7c56f0a3524ee449924325d524463a4922492070abc05b85ae91430b643d59332825704ac9f24457887a115a42bc34723d52126881883b97263f623f4cef31ed239548bb929e8fcb1b5426747a7a17e082c8574439841e14dc11a800108711e963be884b0ac61c4c5438aca8e371bec4fa470586de0c2413e82f689f728543b18a10828313ec22881408dc31aac37146578602492a318c3732721151e188828107810ade17d85730366060435b82b70fca1fa459c8851126221c42e0859103b22c2c300844504c628dc9ed8622837f13bc29040d3880e240a060c3e71d7100b61cd802d044a0ecc2a387050e9e194c0a7852706e2106441d84fb02b603041488155066a2e840698631037e2fac5f88bed17d2143c23e8d7d0ec22fbc49c80cb1ec22f9c1f384c117c906fe07b847d037e304c2878c14837f03dc1c580d50d5a1bd40df8c1a8c632ff45f080d50dc1034e06186311272031406980f708fa3c2c2b18f0081a730cc6178c37185a1bd428780d31ec230d41f384c1185518c66188c9101ee033c38d454b8da60b4c421849a844b08949138400844b0a44016814f07760894055839b0dae033433e8657268911f649c8f02844b0e6c016829117420cd41b183710182053c23e815b02aa0e6c1b883bb0f4a1b5c0668a3b114a152c31882248e071ecc328c9390239152e45285210a96194433582248ca30e6c3a786730d362aec245454b88160e6c26c84d10bda26ec328927b285a1c0c2a584308f4b1b5c066868d0ea21d3c32b866b27ba4e0c34c46e197c21b84600471b8dea1b92370c6f50d5b03dc372469993fe102c957467da3e60282200c29107362e84016833506c60dc4060814f08fa4df4381840088fb056c0aa847c8c3b03dc49d447d820611f42b2c0cb018a248223ec47d0aca25e4488895f0dea2d5c06986bb12e9159620b852101ee15949b889468acb030c5208a270dea2d5c06986bb147911f649980c3145903be061894281d31adc0c0925e8183053c016836305220e6c5d080c101de03a40618c8888030a4432c942d0ce618c49038252852f1b442b240e981de0a441cd802d06e20d8c19a8ba1052e03a4067840081d317ac2f685df0522056c1cd80c3188a322c6408c7d19060c0428780650d5e03a43d287a71672212443886430e9e1bb430e871e852f174c0618c8481df03040aa802d06c6303c07785d3181903be016836305220e6c0aa80c1181e056c6048ba117f62f8c14b8531180e12ac0774297805a0d8c148839b02aa2e845fd8be30182303c14b8c030cfa12ac5de847c8cfb03bc5fd447d8956177c2f68c0718162fcc1f3932723b6126a14bc4c101df032c60240c185220e6c0aa802d06e20d8c19a8ba101821d449be874f0a4e190c329815b01de2fec6088bf9181a302417c8761036e11f414b40ef860a030c6458c810d4e1d8428780ef0dc115960db809e88fb19f490c94130b7d0306016836305220e6c5d080c105f20c145fd40c182b60302200c0c318510306376802d06e20d8c19a829107362e840608297852e2fec60886ad0ec2143c9b442978186322c069c7610a1e1c6a060c02d06c60a441cd8ba1052d00b6148839b17420f043d6877f02b605540a782f1112a2ee438286fb020600b40698bbf01820a5e64080c3181103060608bb717f503060618c4519161a9c3b0850f0dc642fc450847d10ae4a2c2b38565018203140858065087a4a5463f9049090a40da069cc890186303a016cbb90df61c0c382868d0d360a441cd8ba10efe10040aa814f112a0f0416d815b0f5a034c016942d0cae2ed45d1402d8e0a1bec37685270e8e040c33986310a421a6414b8c3d005a306449dc0cf0dc91a661a4834119310a5e5d880f7186a030c5f740d392760a441cd877f174210041e082d917721a64382870317961bec376868d02aa053c16d815b0f5a2e94a168bc90a4e2254081852112de114433982570c5a17e41fa829717a242fc84f80d317d61d845f840d3a16a03dc372902b1f1a2ec406991ee97a30d241a08c00976342fc85a8563204d0a5e5d888bd052e030c618429781860a5a5d8c1b3036e030c621496f8a4e10c45ab86730c5a2ec44b78bd10366030c4c4496f926e251c3548761285225ba5e8c8bd018625525d8c967134224cc0d988bc974b1bec38187050d1a1a6c32b8bb50e8e2e8e21884a516ae134a49dc29107361dfc5d0840107820b645dc86990e0a1c0c5e581551746195c5da893b08612e8e148839b17421eb43bf815b02aa053c1e08401112a) (q (ReplayFast.packedGroup 6 0x242148427082e0f2c1e6829706220b644ec81bb07820bdc17482df07360e545de870b0ae218dc2f785ed160e08840fb81950156119448488dd068623620ddc91b079642843e2829705b2276410f831112360f2c6d983b50a6e06ec1278201239225b229bc3cb218227641018bbd1f5201542e88537219517462148417083e19ac33185d10c6d276621484170c7a178c03842d9852e0c4448d82d907820f2c3e2871e907710a420b85ed0bce18ea16cc91b003e107c17482df072e0e6c1cc8b4d014220ec16c81f7109302ac47f42d985be0ba45a6891b07360e5c00f8399083e028441d82210852105c31d85a705b2277241dc3cb0cd618bc2eb883b13b227a44de8647109120ee16c81f701560f2c46a88f914e6243216cc3cb16bd0a5e48d83cf079600ac00b829705b226b4066866b0c5e18ac4c089a5034a4dbc4c4818520c2362c5a683c105ca172c41d4bcb969a22c61ed8dfe8e3f36cc5a642d9852e246c16e82d506122d344d683cb0c5e26043428b5e852f246c00483cf136a26b4335871f13621d543b089b913420e6c3a7875325ba1bb438385270a8225344c6899d0546035445882d905e20c4c18485cb122a26244d49281112e0a5c128898491630e6c1e083350d591c7e48d89ad0cd626d430c8429082e0f2c2e985df062a26a431f89a50ae61abc2c7885111621c7c1e082f70f5a20ec4c289b90c8e440a38fc33506c6263437a871f0a1e14444d084bd13312f263b1876516012efe4a18763124d2ef600f841f177346cc0a780a0976f285450b875514212ed61d2896c907726a41e5801f083e0e5c1cd8399130a26e491480a10c8e20ea5d8c2d9236d2e964da875913712e8e0ad88fe96c31b5c37d89488eff0dec3bf4b5fa5ee3d1c79c82051e252d6e48489050ec62382583caad15621d5455a44fb89f627ca4efc9df13692a1e2f381a094e7191c86549bf937e2c924efc9910ec626c24dfcb210ec62a024b7ca6d155a1d8c558491b84b619c448d87c509fe20d24b0cb37165a1d74542491b8ce2002421484270796107c4b086d50dae4ae47058b37165a1cf43ad875d1c0a2bf45428153123525864b086710852105c3de8009079625bc7a389bf13be0a1447f49df966222bc54291f116bd26fe1e5896112de3d1c21484170f7a3c4c12d84ff0ce20f3c012841f205218cc0048b0f137e2a144ef8b2d0eba2cdc37d889523f649ca4efd1f10d7228e44a4870124c526fe140936f137726b40c08a3892df096c27f86710852105c3de83cd0c7618f42b8870112de277452e8339067e2a149b78a3892df0f2c7a34961822a0f2c858495b91ee109c20b8951897a148a47bc4271183105c29048af96622cb43b18a8491230f2c4488eac90ab215457e4891879644dc1fd912e90ab2cc43b08b2c90572cdc3ae8b2c8fd328b43af8a448f8b0f2c6da47a7966e1d64598477b80ca251a2e3c3470a45166659a85be8b2b292451d83412722287a2b3d20b14e10e761ce89c7067e287a1cec339066e2702133c26713860d645324267867e0d0c4f241878852107c36c82e905da1b5c47b400980123cd20a6c037267e073c0eb803712b60f541eb80550882222c9d7881d24ea20b441886d110e208c48c488190f060e7443789bf12a1027e04f87c703b1002642a814d001202340c380a9076201b20c3d0e304ce053442a8009030e159c04680ab07ee42bc213802912c2045406580c5020a42fc490892b06c20d9c03989271232098c48a456787ee111c01e929484cf002404691df0299061e004808d029a02ac0788187001202340a680ab003e22920c3d14f215e42141038a868013215401e814d0b2a171c8578567210a3f9c9aa820701461e5c3c983b11d821f143c192bd03a6099c2cc8009018e061a2b3c5c7215e165442a803d029a1dec051807d076218643f4908d1b4a3684741843b0ace080c3d38b4d00e215fc9e347e990aa05343bd80a30b8e42bc724820727723b2a3bdc5c7215e165442a803d1fd63e8c3bcc43b07ee17ee10392388b8f21540a683cb0b8d165642a814d079616542e3c0a9014e0ec42fd4595a1c63edc86c885500fa18641ed814d01460ec485781751d2e159c3d38dd70b4e2d6a2b3d2d90ef24af415f878f0f221ad40e78819105e20aa0a6c3cb219a438c2ca814d215e10a420b877b00da159c3de8ef31e4201043f485c707a91fa60a690af09fe159c33890e30b2a1dec036847708f61fa47bc48358852105c10e8b608fd334fc2148427082e0f3c012841f2246168c4ef896e8acf053485790e30b2a1dec03684ff1f06297c857806d1ed23bcc02a8d3f0056005c72a803711ce171c1ea939907ae159c790857f0dda07c40d38949106a23322e3cf69084e107ca0088911efd159e857858b1e4207c446685810b8e159c48245c79a7234f42e3919111321a843f448358d921af44758905232249d23bdc14d215e0f2c3bd88ae8633494c18c477b829a42bc3388429082e1ef400f9293083e026c0998a5f21c613fc3bd9085213a3c847418da51c7229cc10181fa8ef70534857801f252643c40a690af0ce2438c79a90af14be13fc3bd8429082e080c108863d217e375c5a6477ba1b238e474b43c3884e26ea0a6c14d1ee205341e18e550b2a47121e1c14d1ed2215401b859511ce23041e1843b009e23fc9e3888b267a) (ReplayFast.packedGroup 6 0x6ec335832b0bbe174c2f580cd0dae00241d583ad04c20bec1d4891b079e0f3496e83770d7a132c4a48ab7096215b425e86ed26da27bc48e89f9141228144fe82a301a21ac423186d125e50dde0e4801f083e0b041bb809b04a623521bbc1c9084e0f2c00b801f0052055c080807b059a2b7c1bb432b80120eb413083a9079e13ec8ba937d26da26fc37687070a4e06cc19584b317921d8c2ca854114c225d457380d50d5912ce59d890914ca2c140a8815712f222f44a3432b8eca1d9c59d429797922cec3b38b0484a306ec48d800907960a5c19582a90d86094425989490df61c042e8826321e60ce4530875d14d1174629b89e10c5e2cb229bc75d0ba227a2259cddf075a37aa128c2a9075207241e5841f06e62d3436c82e905da1b5c6ef8b9904c609444bd432b8376072448d82c1065612cc0e4846089670f2c2598b4d1bbe33740e98d8a865706ec0e482c112360f2c19582cd08c3005c00f88ca865706ec0e482c1052e246c00483cb075a418415a8a3d0ece1d745168a4508c228e214bc00912361b541e5829705522d344b690b0852f1ae436a81bb0392246c30c800907960b0414b84c7081622c45a68949059a1bec1d687e9056a418214bc1bb03920b04004891b0daa189c1e58017003e0a5c265807b06560b345a684b39bb6336c0e98d8886570f2c1d690fb1d3241841fd82b514450b368798ea303a641a2160c02b002e169c0d342978d721b540dd81c91236186400483cb002e007c4588b4d12921c7c37d87e90582478414b42c187961d7c5348b37066e18bc879826313d10a5e1e58a9b14aa0cdc23241bb9236186400483cb083e0a5c19581bb05821b5435c882b096612f425584c111622d344a4871f0df61fa40768537059a268229bc3cb083e17b42ed8b990a6e448485c873d166d12ce41584b3133217b4564482b8daa0aa45a691f10b4e20ac34f862f135920ae792883a89671b5431386b9079612cc2f685f10bb620ac48a89490df62cdc5548b1d0ebe0f9c57e84b115c524566ed83ad1bd120ae30c83cb1795189e1e58dfb169a261229bc335066e26145268a5907ce2942259c989059a268426580c712290b363af89ad24fe26e2160c1bb06560a5c00483cf059a0b0493f9175074a17cc9328527165a0bfc3b38afd22fe15044b88ae301aa09c425d8ac885830b340dd832b052e246c30c8009084e105c1e783cb004a107c41580cd0cd618bc55089a9136227845908b3f0bde1d7c5568b0114e6189c5a6898507ce2b9c25984a712862b340638a3d23f60b0438081f70a6e2982539c3cb0db637f41f38ae693530bfc3ae8b1916521aa42b992f10b1d20ae21484170c76174459642cd83760cac004862b10560cac30c83cb079a1b5c37d88b10ae106ee195829703760024214841707960f344c889a910760b3436b927f0df618ec6d98570859b2a2430c8a91150a1d6c31585ef0bae29e453e8a6d15021aa42b9858f10b6211c59c889905992766182924a859b1aa437182cd060a4c9449383e7096629d24d4c1bb0656223e3178a8486570a5c0dd86190012223c4ec832b115e19ac2f185ef0bae25bc4df89a915120e1c53e8a8d05564db435785730ec22564293858f14f2216c2a091d714ea0f9c06a849a93530024447832b13b226a42e88a17967e1d6459d49a992360a5c447800903760cac457866b176926161e590f9075a4472447c2970376186400483cf132226d44ef8ba50eca45d44d689a1135219ac2f585df25ba4db44ca89a5129a149c2a086af0ae626742c783e701aa216c8eb849a852f06ec48d80090796007c20f82971322261444789b5174a1d944d689a10cd64b74424488f852e26b4004891b03760a5c4c8888f0daa0f2c066862f0c562d344c0869f21620d2c4c4488f930a26441e5801f083e277c4d887670eba26844dc89ad22fe19ac424c0a105b11c7e36a8429082e0f3c012841f0e0240a46ca438795122a441c38a848ba31d8c3ae8b430c5e2cda14bc1bb00120a5c2e889f30e3e0cac27d471f80121c7c50b86d7169a0334506471f8eba28342f68a108ba30a5c0dd891b00120f2c2e8888f10921b5438f488f87961b5c38f4849879621245428a91019a19ac2eb8b4d1502191c70548498796223c3ae8b2d019a18bc5a6884913c1223e1e58b37019a18bc5a689e91093097c6ef45d18376246c00483cb003e107c2e8832b05b20284155859516761d9c3ae8b0525ba2d0a2cac00917921d8c3ac92dd167d0aae0048a8d15121d543b08a9125ba29e214bc1bb1236002414b82aa865710a420b85ed0bce18da16ccfa917264282155c3cb04422d7c41d89d9138e2784160875d13d222544e1839d21610a5e0dd891b052e169c0fa81e503ee00242148427082e007c20f8029055618dc2f682010142223c19542ab855610a420b83cf0056005c012801f083e217c38082e9073e40a405091fb035218bc42442978376246c004829703ea07940fb85a70c3210a420b82d90b2a18ea4b6c3ad214116561e5801f083e22c442480a11186377c6f583ad0b290b660fa81e503ee0f2c066862f0bde0b6405588e111a2237447385378672119216cc3cb003e107c0508db511850a5e0fa81e503ee169c2148417079618dc06685ef0bda25bc2328201003e107c05083cb118628ec1d68dde840302ac5ad41bb9236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7062a281bb00120f2c1558bbd038209f41cb827505ee0c2434282cd13c2274c3ad85d10cb227a2155c54503760f2c2d18291055517463ad876113d22acc4f245a38a8a06ec00483cb040a2784468814f02aa056c055894f1232274c0318305019e1d6c3b08bc513d2279435292308a8b10b414381bb044d10b61b6842d02b605642cb442d8052109c1b1810506e2105c1e5852103c510062a28864870f15bc0f142cda69a4c6a155c8d1040b3c9ca2090b084032dc486441e3885a078a0ddc1bb0ba20e1c155866b0402246c1668008837708142e88387040200241e783cd03760d8c03885a3156e18720ddc20504021744155866b070e06ec00484010c3b070429bc5370c3a2c243aa8b048c3b1d6c3b08b428a6f2cec59f87571601070600f841f02b60702200cbbd084e009400f942d248e10041bd41bb840a174410081bb03920db41848537133601c2187c96714aa187449942cd8796094c16c8a15142223543b0815b140108162e88387055619ac100891b00120f2c102830907820bdc1cd8bbd05b22eda102c91b04022ec42e882ab0cd603341e586270bc218cc1668257040a0b644fb42cd8852109c1e682e907360e543858570840b18cc15586270bc218b40dd81c90582246c1008bb10cd60c3c1e58017003e0f0412b831300f60b64166863f040a26f2319c2ab123608045d8866b0c6518fe1e5907320ea0fec73b46278376072416082ab0cd60f3c48d82011762172c2e88387061e00242fc83f50c4e18cea1b8bbc8c4f0f2c12982d9140a27b450a8a1103021d84839907520f63e6402a91ee8ba30aac10081bb039218bc315853726de11942e84387855603340dd81c907961b542ef83870c5e2d3429b869f08ca41421c3c2ab0daa03341c386e712910e1e15582010bbe10a420b863f0cd6246c21383cb003e18cc1b1870b005a50b4923825305b22352155c619079622c42148417055618dc2d183870402179436a863d0376072448d83cf083e2524319895708c2189c55493d7112219540aa84c5175d19560dd842716ae0f2c216942905f6391a313c36d0996189a319c3150852109c3d68df70781189e0ad859791b2030c46243878852105c155863704020f3431383870f8a15c21c3c597070d189e30c83cb1161165e21484170c7a0db4004885502b2164e51c83c3818624fa1c3c00910aa109c014815302020f0c1dc42ab8376072448d83cb055614dc1c382dd05aa2d345af89dc870f08049b7830f0376246c1e589dd147209740be8a0d1b12362c5a682f68557080448d84290796107c1b882ab062a1eb417b8bbd0cca0b6450642ab923608041b88bb10376072431980a50c3210a420b83cf004a107c2fa82ab0b9648941cb82f717420b541788313205228e458783cb079a060435b8593108e22641c38ac909671b042454387818e1b8c4a142ab8376072431980a504020dc448d8429082e0f3c012841f07361bec5d083c105aa0c4c8148af104a328e449f80c7159108061288a85037609441008a8906061b340048597070e246c30c862f0c5a19ac5468a7d05561d84353895914f2189c2ca937d26da2a043838541036615cc5248a750b1e0a8c25946278796007c20f884913e508061008597043e0cd412881bb0c32002436a8627019a18bc31685eb0ba62a3453e8a6d150206cc2b986550d5e163c50f885b06ce2d4c59c823d14924c9c48f83e712b2067c53a465587960bd4359818120e641d41fd925e8c4f09445424597861e09440dd89c7039214dc1e585970ba30f2c8284201861e09440dd81c9079608044e385372162081482845378056005c57f42019236080411044b38716214406a87ec8403094429b8a8d096606ec48d86190012007c20f8175033a29f42c988630fa2189c4f985d115121d845058a7900c64cc410045d1885214dc20b84b3033a18dc2e985d08c4f12cc0ce84290a6e105c31b85950ba30944259819d14fa06ec0ba86190b26216c59c8a81264e211c44c88630fa214dc54686af0852105c31b85d10c4e19e454446278bd629b41fd83e7252229d4180935a8ba30f2c8614595879e1954550453784a2223a259c1bb03920b0448d8220892303dc81144659c4605f40bf8a30861f0f2c48d90a084a30f2c48d825121410bee3bd8ab084a306ec13182510c32002418787a70a6e285c2f585d30bbe0bec1bbc32b16861d7c582432b8eca1d6458442fb8656054417d432b92121d6448642fb87560bec0e483cb002e007c195890916862ac4592897902ae1b3c0d9894700f601940678cd926c10cae1d582fb03920f2c00b801f0eb2243455a8b29163225f40ab86d103661abc2b9894b00f6163c03280cf108e33643df430f837609441d481c9001210a42138417079e0f2c00b83cd003e00a41878637115e2cc447f85a30bca1d9455b8aa915fa29740a88157020225c449f807b01ee0194734430f8e7206ec00483ad04c209440e483cb0cd60cac2f585d30bbe01c41bb8765142a2ac45928b1526fa0adc3468a41061e1184232821f05890dde12881bb0cd609841bb8a15160a15b49b6437783760944335832b0bbe174c00483ab04c20bec48d86190056005c00f802906ee28044778af715e64df436881b30d5e15cc37687070b1e295442d82a316723abc446932709222b6448984b912ce033c499437784a2) (ReplayFast.packedGroup 6 0x1f1c59c85bf0cee1b8a11ec3fd07f22424144910482fb098417f823d03ba2c2c1fe83f902ea05f43389104847b0bfc3e387d1047a228c37183cf079a19d43529183156e2992216c62d085a19ca359c8af036606c44df859509f518fe00485e3115d0e0607580090752178445740eb837203ac0dc805900122c541c087c5098e2ac41e984bd15a10e060dc8b430ba62c9458a8059079e0f342f685eb136a2ac41e98ad10d762adc53281b30da20e0415184c5128e0bf403284ab15d6034458d87ce8baf49845514593956a2c641e98ad48acb25ac1e9895e89232a8c2eb899484f309e43298659137e06dc27d4279835a002445783cf0b9626fc0db81b309f6277c1d2827886570f4c57941bb961e0f4c56441b980121d9402c8429082e107c19582a909221b544ad81bb0d7a1a3c4a48957127206e43e294290bda17ac7b0846115360fe472641b9882e10a420f868f0daa0aa435e894912ae24e430b80590796007c26584c7114a28dc0dc80c515260ff48e641b9879624bc495847b0371124600487630752124425f8acd018a2efc14b8157120912fe1e583cd0d92122a248c0090ade0a5a195c0090eca0cac0dd8273099628b40658abc86571d8c1d48297147a030c0658bbf097e2b32139c565144e030c49741c19592032c51c41bb897a0e5a02cc00900b209cc2c9832b03760ddc0e084bd0c7d070600481bb09220cac3ac8a41038209cc0048593037601642658376892309cc1958059143e030c0658927098a29c21bbc37715222a343ab8a788377164c13986d500b2002421383cf07960f3401486b90376124437289490e4a1aca30ec61d15091b96066861d0ef51ace3808105021512462b781ba821724e47a3810b1df906ee13986b9037610a420b841f0e6e1cbc4ab8490865706ec21383cb00520cac359810503c60cac13982a90daa0f3c1e687250d1d0cae13985930012109c20b86e510920cac4a887be909300242c986e504e61e9c2f68ba50ba617ac1e58017003e2d0c5588b250ebe2c1426584b100f60bec7558aea8f7f06ec1e580090b261b948648429084e09cc36a82a90d7a252438583550656272419387be8dcb09cc36a82a90d7a25242c98059037600242148427082e0f2c20f8a91151a1d5c53c87bf097a43244ab85230e2a27222c9c6e504e606ec21384170d721bec5b0872f05520b7c06692650ad2147426285929077032c56846e584e6256c372482b818629023e2cb310eca2bf2319c6c316c1100631989c484e7016413987c5151a0024544875515221d842008a788fd312fc49347c5801209cc14b833b08031efc1c3c4270052041420081008677285c3b1875d168509ce0dd8009084e0f2c014827306760aa436186b3020a2d843e283870c651f1602c800905521b0c5b08a910eb629e4014842703761acc08287bf87960e1a395c15711c11c7e36b86fb019a252219dc05907960f3419d8a1f0e3e032c2598a708e3f002402c877b0e562a443ad8a790a2e1c7a3bdc0cd15091cae37d86d712921b0438fc0cb14e10cee00483cf07960f343b3875d06761b0424585170c662bf436b86fb019a0d1a19dc33b0c7e1b96213802909220414353d3a710c912461e581e28677109c20b851d0d4e109c1e580290c7e45fc080832f0d620cec50d80cb149d0cee19d84908d632554065895e8d4f109c20b851d079e0f2c1e680290e5618fc36b917f156e1c9408080cd1ada25c407b8a5c8c7f2b540658a4484e701640048a890c7e1ac428b8acd0d4e002402c8a890c7e145c56681bb084e00a4359810504e61b1e062894284e71b0c15483cf07960f3413987251ade042468a46b38d861c041b487308d630f2c1e684b303761cdc21484170796107c358895703c51ac656681bb0e5e1b0c353463f8c662c0436b86fb0c7e03344a486c10d862b34353c0cb14791a7e0158017150e06a232acafd0c7f1d9c59646338c662c243ae8b008c671d9c3af8b3e8c4f26843b389b08c3b2cdc3af8afc8ba3031c265893e8b472b0406389368a8b2bcc3b38b1282fb0f3c1e5817d02fe290458a86c70b6910b6144890886cb031c56840eb8bbe2cc202cc0eb174601621adc75b165901661b280eb0376109c20b835b0e6e25dc28e86c10e621bb437d870100b2053c0aa80d795fa28e459b8a5d12e224fc1a080f7019e14cc37240598052109c1ad83650376105c39b851d0d821cc4380810501d60f2c34e869312ee005c02c8a3914ba0d0485a8ea301ae3d1a1adc36501d60024213841710aa148434783cb166228e41ad944a872f109c35d8b5686cb03ac0dd842d13ba0ef421383cf07960f34014839706ca04145b881e31c0e38243924397884e00a41cb8101029e23fa1cbc427082e0f2c0f18ba30a410b3671390c885570e5c5474275832227720e0c0c3128d03ae2a281c10bda177c2f586d5019a06ec1e5802b002e4a3c13a869f05560edc07582051302272c232863e855706ec0e086d50bd617b413a802b002e4a3c2e9831507960b343d682f7177a26f491482d884eb03342138417079e0f2c00b801f00520ef41558981139623440a7815502b6040448c807b00ca391c73381110a3e3ab20e0c1bb019a15140e083bd055609d40ad88d085570f2c1004275876a00241e783cb079a00a44f089d30eb61d844f489e50dae499439293a703c5)) (q (ReplayFast.packedGroup 6 0x2532272c5270a5e0e2c4ce44a78a0a1fca232c3f908c911f603e8f3888cb0fdc74e442d879e0f34154905e876f0f3c0158017079a06a49e9931c874b429411a8fac87170f3406e84a4860b0c1417e8a8881d703ac00c8a8c82fb00640be8b42870314c4577430f89e20c3a1bdc03725f10dde1cd85b086c700f41eb4361860a1b820f0c6ab0cf1017e02f81e08287092c0a1435987362aca00cc70d0031024e018809286870fdc97a432b83fe50f2058c2a701610c3e34d88b2850310249f4427980764002137c44909c908a61e394308373464c45f41ad9af629da0cfc0191211052e23289a5131206144c040ef91ea239c1e988ea81830cac55e4071836206cc504401982fa03ac213841701de0064548807114f22a142e98a810296249c0b085210a1e067c53a85ed0bd611844c88a6d00ca03020a5c5df14fa01642628a7107a613345364071803203ac07784bd0e5629c40628926803303bc2138417003212f40ad852300e206b40a5869d0ada2aba0d6c17d1219052e1de83b5005212f400b815902b6054c18a86d50056007c25880e105de09cc5d0861703ca4a3c47f40718052109c0a9810107710066077817d084e0f3420f801905ce0b7c1cd8399072a06e41da8b0914d225f42aa86bd094a2914577834327c5006611480ef062a0f0400c8071174203bc1cb802906c6109c08288f700b206b4287847d0bd624e41398f6b1ec2052c1fb86b101ee29320d6c02902fa00ac00b801f161200b4477407182fa03bc11485df00e206b418a802b002e0dec35e85ed034a0b120d6c02906761a7c0c889e90d4e06b200cc22901de09bc4ee8429082e18f40c8869f00320e5c56480c5127d09be077822917420e5c0e0422982fa0c3c59b805904b60b8c1de83b701de0c5436a82810e9e1d4c346835903d2281c13c8361062a00ac00b801f04de08a40e385cf13050d8621484170056007c31e863704de173c0e34359884e107c09a938285030c3c0778429082e107c1ac826f0cc6173c31b80ef061e10a420f835904de198c2e7802b05020ef418a8017045239bc0d34359877a03bc18a827984f203bc737869e86930ff475c4279877a05f42148417061e18f407791f106922254213852104f10c3e1de80ef02fa00ac00b85df050e0a3403881a5061d0d264f48a4506b22882187c427082e148413c889513d20d745104279884e00a408283b881df0024077876102fa03ac1878a9114f209e42b6886484f30024077876101d60c3c53c827902a2238213cc30f01de00a4213810701d6256452486f500121d8453c8a3b063e03dc3fe87ff0f6619442888a710fd20e2c151817d01d62a4400488af04f231ea187c00901de1d840be84270056005c00f8029069214dc42a88ef073600b40a7815513a6259c080893306ba06b452a82a30dea0e2c48f830f0ffa149c63d942d24fa196457b81b714010d26213802902a6056c0ac8101118e24344628349035a23721a4c0cf073623fc15186f506920e2c18f86ad0ffa149c63d942d24fa196447c81b711a90cee1ca830906c20f02077c17d01d62a2459f839b01de0c2419d83c1120a00a42138361020a298420b815b029e2c04290937312e90cee0758a8900120cec1bb885481df03ac5448a3d06ee03bc58080eb151205f459f8427082e00a40a589750202148428781ad14c203dc23e41ad87363ff20bec0eb00121ce40be8537035a1d54544837782b6241219dc29112090bee568823d818a251a0dcc429084e0ba41ca88a8835b05f40758a8d00121ce429b815b121105f639c817d03720aa40d641b9801206e411e84bd1592174451c423d96621d5c57e41b98bd6177c0dc8b150e7201642138017003e107c55883d315a208f42e985ed098a12ac5828b25136a01ec17d8aeb0a9e14bc1f38eba8373177c066817d0e7200243ab81b915e606b426585df146212f42d141b98bd600243ab87390d9e109c00b801f083e06e40ee823d157a131425589330bda2b642a785d3134201ec0688af700ca0c041f381b3264e337c75d886f0e7e1fd211ec0cd02fa1ce40d684cb097a289c11e8181067508f625e84b11572177c11e833b8bda266211ec92f0056005c00f81c900ca069c03d8e7907ce174c56241dd953612f454941b9819a05f439c805907a606b451180090eae01641e98a9b018e056449541ad8daa10a421386bd12921c2c1b0868e82fb1ce4075805900120ddc25e8a8514e2177c2638a7d07a629b2075c05900120ea407587390eb20ddc19d87a7098e12f42ef8ab115a20f4c58a40eb83722d0c00480eb07522cec17f817d162a1aa40d688d303b906b60dc8b43001203ac14b83a916760bfc0be8b15035a25bc2578aeb0d521b3496e921512f229941c282a301aa1fac00488af0d6617bc4ef41ad9676016400483d315a2492c44b88a31672475c0ee92dd12f2485453281ad094e2baa0d6c6cd01aa4ca400483cf035a172c4df81b707ce13ec24d852726d9077645786430cb2194c27d89bf036e065a0bec17d00120ea407581b9168622bc2e689bf052e2cec17f83810c7e277c359896f074a19649be875325ba1c1c293854112f22994575838505460f9c06a854a82fb00241d480eb03722d0c45785cd137e2cec17f83810c7e277c359896f00b213ec130817d13ca08f40ee862d0c8610b2316c7d11146) (ReplayFast.packedGroup 6 0xb9c1e042d588020022158c0c709f6067a074c2f501d10aa61548b09070225f2154c2a912ce14bc4b142a98a6614e456c429796322b7429c896a851f0f4c55c419f805a05f2063c1dd005a164c0cf80ef018e159c004875b02b60302063c75d001100b601680c701de056c075427f8b864fba016c02d018e03da0f0c1e107f20fdc76341e19d7a0ff48a540c787960f340f084b3018e00b40ddc1bb03b907860f083a9005a099e2cb800883c31b5c37d8275005a07841338a3884eb0f3c1e682a884cf031c01681dd04ce0d840dd426785f20b8c12d869105be0b5437d80c7005a1b5c21484170012099c1e083710c760edc13a40c7805a1b5c07780c70df610b451c827f150a05541e1427f818e00b41d4826d05be1bec00487510ada165a133c2df0df60f2c1e685970ea245fc2a0852712b229d406a827114e2145c24541e1805a2cb207bc8550011031e00c8b31005b1b5c0778429082e107c06681e107360a440aa80090032031c1368947167600b45208309067610b41e08a650dda056c0a7833512ae2c144bc80cf01ee0c7c35687ff0abe1c0a016c0ef02aa0064066826d128e0f3c1e6802d156e1b141b2402d856203bc016801913ca099c3bf92031369031e0f0801901de05540ee80c7128e2c541e98ad1105603bc21386c902b62d5a063c0ef03c2055401680cd03ba2d841b086c3033e1f7c13f828f07a618cc063862c851f289c56089cf030a0cfc3da41e1819a077407781e101d649fc5b0836104da45fc35286c30aca067c2b382ff070a0a3c14b8a27158227e417989cf051218bc33986430ca62b140db8b5885e7097c40282f2852f07741e980cb0c590a3e361828f07a60d34513428f869a18b213fca4f07a6295a0f0c0cd03c209b407541e184fe07740668a7d07a60784538427f819a0774004829716c20d8435f854507a62af43b38acc84db1afc5b041e186c203aa0eecaa9019a07840ee826d04fe148c075427f83ba07845368a9b0b462ab2136ca6d15362ad43af800883c3077407781e104da055455480cd16c21b0435c84d884db09b40f081dd15360f3c1e68ab515520334004875b155a1b542f683150bbe1ae42e986a30e0225dc5268a9f132a00ac00b8a23034e060413f8371169a06444e5427f95462ad417b89f724520d04323907084db03bc1488aa883bb077455441e180322ac20eec1e1132a0774556830301de002400c8ab106422a7c35486e3113e24c413f828f0c5e19cc2fc865304d90a3e5568995153e272c4ae89f70b2a17e213fc0ef04fe0a244fb830b139507764ca80ef019a156c1e783cd0daa132c2ef84b103ba00644958a9f152e1ad4558830101a21b4c23186b916c21a8c55a86ed0e022934151838d051e29b419c827f051227dc4e581b127c2460a19cc01915621b5406683cf079a1ae43518701149a10743178b4d1396098c19c909e883b006455886d5019a0f3c1e686b90d461c0452682a30dda177c54f86730c86174c2eb428f82b603ba0f0c1e10bda2ab20f0c0ef00322ac41908a9f03c21aa400c8ab10012072424880ef051e033417f875d0dc62ad444b889924fe2d8459c91d113ee1b0c0db8a23032e0bcc32189cb0c5e19ca190c0ef019a1afc0048b6104db2ad43ae81e182b629b20cfc26d159903be47f81e1064203bc47588ff019a067c3608b610a9610740044321897a1412136caad07a62c4a077c47700b2185c0f0826d09960c84077426d8c2e078431e84b104da0c8423b854b00b2002447a859307a61d74556426d83c2067c1e686fb04d90c862a58009064223fc0cf86bf0a1d18f630b847711fe078428284d48c6724ac1e989368c2f078426384c90c2d18b635f86c31461185e06586c70a9600243ae80c511fe03340cf89210c66252a1f3c3e71d6d0aa615485d18d861a8a2e6c34b138516d636a8e128b631bec6ca45a38ece002229bca8914fa36dc50f41e183c20022278c3cf079618ac2da41e183c214dc47084f111e1165e32a8a848a6f067c35c853711e1152e0f088e08a6f0784470819f0ebe23fc287c71f121913c63b3890489cb29d42978a90850f13944dc41e1833e25dc278819f03c223ac3608287082e005c21483cf0056009400f841f00522364146851711de143c17482df072a40a446e8227068227ac468450f89e2067c0f088eb0d820a1c00483c105aa0c545b089050eb62432278c19f03c223ac3608287066a0dbc1b888d911a20a34396819102ea1a7c3da8904851b0f2c1e6848a850f096c0cf805905c613c43608b61121a143c47f828d050e067c2788009002e00ac3ad8905098a4a3c9b785968a1f143c478435b86b62bf2291c6b916c1143e0f088eb033e13ee1e583cd0967145c25944f183c223aa1b0c6c116c10d668eb886083c313c40cf81e106b223fc321819f0df61b5c1e783cd019a194c35188f90d7e1ae436188f5120a236443894132501078648688ff08ee13ec47884f1033e0f3c1e58505120a0c0c1b086bf0c5616d42f085cd02ea239c47c81e10366227c49881db00ca148a1b0c47709f623c402c88f501de143c46a8361168e175447c436188ee14144828b39112e0d84291c1591189143e0cf870502b2236406388c48a0b01642ef84c701dd13ee02c80090eb6241447f85df0bd603ba278c477119a23fc2f180590bde03ba272c4e50a66))) (q (q (ReplayFast.packedGroup 6 0xac00b8025083e1304254854f00fe053c4bb82a900120be406685ef0bc20a440d3930b0c5e40a40a58d9c80ff01c400f82d4805301c400f806501de00240148155099a1002014c00900e2007c03283f50852109c1e5802b002e107c01480c10aaa04040b0807f05f217c42ec85e5096a197c1548977034e11bc0a58371077101fe03280d700e2007c03f80c102c203bc14880ab177a1c14146827281830024077814f0c3a17ac200407f80e2007c00480ef084e107c35c8401029e15540778071003e002435c82f908020a443608065079a134c25282db05ce0f0439480c080e3019400f807f018e132425d8977098e002403880e90eba1b1a074c0c51295031e03f8065099212ec4bb801f1522249c53884c7060a12bc53a80d112ee2a2407782710a7205444ac407f80ca132403284bb04e501c656a8acd0eba29c200fc0ef00e2056c038917f033e01fc36b86fb04ea00a400f8335018e1cdc555832e803f01c437d819f0dae09d400f838701d1007e03f86fb003e1b5c13a873121761afc38d8b0f165a28e42c587b4818f0e7452485cd143501c603280710be203bc039801f00fe06ec145826680e301fc03280ef00e21ae45b082e304b60306205930a80e301c4004819f0dae1bec13a807f0d0a007c2cb89dd077a0642038c0c70d4a067c1e7801f00fe1c6c36b86fb04ea1a1406085f522ea22540a589dd00e22cb451c833f13de20844c640c780fe48c2060c3cf07961a5a038c6d70df609d43428d8504da031a00fc07f084e105c066836100e2007c28e8736803f01c40cf927f0dae1bec13a80650bde17840a580090d0a03342f583f5079e0f3419a872501824154213801f083e158c2b0908f20fe31646a293591f3d03064e98a2d1342480c5804071833e1b5c37d827500ca17bc2f0814b0d0a03341fa870d079e0f3403887250ab6002439c83870182117c41988370eda0ea4074c33306e901c620f927f003e45fc050819f0dae1bec13a80650bde17840a586850baa01fc1fa80ef112a01c4148806d068a3c42038c68501de064498589811382275c4e1806302b601c41ce80e8833f01fc36b86fb04ea0194077802b002e067c2f785d50bc217ac14481a704461b5c37d827501de0a240048427044a1ce4386833506d607748bf82510a6e078451e876714590946313899083c314dc2a282b703021ed459041dd8e1a1ce436b86fb04ea03341b0833524fe07741288427005204141e783cd0e4a07840658a1f131209844f641e183c21ac2128ca2714e22b0415b899883c3032c23d878b1435077656280cb1469070601f83d71682104a0cfc065081601fc0cf81bb80fa02ac07740c7965a28e406387b4833f1b5c37d827504b60b8c1b081c080ff1b5c0778429084e105c1e78025083e00a403f825b0ce20b8c41a826d205216c431d8009050a22542cb917f020e0ee203fc06500fe17bc2f881bb03ba13240cf41dd8dae1bec13a82508377019403f85ef0852105c2f4863b040618641fa847706c24af41ed8d1a833f03bc00481550b2d01fe30c807f085e09b203fc07f0dae1bec13a814b0c5e031e4dd8b0e80ff1b5c37d82750582186439c806507ea1c342148417079e009420f807f169a40a400480d7018e421c0a4c119216903b641b876c818f00fc063906d20fe39f483283ad0876013c22d9295267a20cc416883103ae20dc40c87830ed61db494b80670ac2371206bc40b00c9031e23d8b410ac61032060c8791e2d01fe1ed8d9080cb067c01681dd01de031c03f856d099612f40a884b102fa01942ef85650b260a5c29c828e80cb077401684bd0ada05f42b783b10852107c0dd85cf0bce197c59b893f135a2b2439e8065184901fe01686b90daa07844a4870103ba031c1d886ed01de01fc060861d02aa053c4bb80d6818307740be83b1005a03bc2f685df0ba603b40a782a9095615942c98533018103b6076816109720aa2076c0ef02920e2c076893315b2295457b89a11612019418086d301a21f3c151838d03662c6a076c561050e13943af894b15de2ca403283e680ff00b40ee80ef084e107c07685550956053c30e85df00fd031e0168017003e03c403d85ed0bce095c063802c84af00b400b801f01e201ec2f680ef0d721b540f089490e021bb40fb80090c3a053c9b780d683c300b40ee80ef05c609fc05180f104b6033417082df0852005c00f841f00f6176c32f8257259228320cfc02d030e1ae40ee80ef0852107c5b082df05c20334171827f1566096c05184610bb6093c331407f818201fc2b3418781d6109c077841702b614840aa802d07960f3400c81870d7a122c00c82fa830f00b45208397107505f640f83f707fa3aea063c4bd037501fe3af8592805b00b4077800900fe25840ad82f880ff031c016817d0d7e00240ee80ef0852105c1e5841f0c5613c42f18187062e1cdc181840112ae067c0ab807f03c201ac8e683fd146d067e0778017003e2dcc98541878ade031c016817d0d7e18ac278800901de1004148880300fa061c0cf43038e6e4c8c1b7868485e708d4158c03d2375067e0168009080205f407782f302aa135a063c02d018e0ac416a40c781de056c0778155018e067c36083cb079a122c59584d7033e00b4179c00905e60be61ad8b3685e703bc21383cf079a107c06682910e4a053c2aa84a505b6) (ReplayFast.packedGroup 6 0x13965258708881b103449240bb811a02ac05d8e4109c3045c7474445903201541e3852d0a62049428c844507e512d608b8e7c81770fec21d80330176137c2438215081a49ba243c11720c902ee1fd80830c8602ec9c784871e7d02ee01983fb1e1e12d405d92fa89bf083c91c440d8ff21e4420644d1804e0e1225fc389218d12d621d805508b620b48c4809110324b9406a92a310621e0c4179275045e08c41e3938f01cf1b44041803323b203dc00680e70af622721f5c3eb1fdd12ce05d800c895f1d2c332449187ee0fec21d882f08ba158c75a448b94be3a22243c2850dd242ba237d189103210ba232c5c50c2615f2230c273109905de006817702f2404a22fc27325d5103e6308fc282db4e3c0b6412383a6048a0b6c033009e02bc042843b078e222c417882d1062207400688190f064a5c03380d102d906d62078fd282db15ec0da8085078e05b43ba884110de16fc3008229194a13a424b44458c061662218d18910322afc951822f0af216fc4348824885f488455f92a325ca0e3c0db80d50252499c3dc442d8ac243aa214ca5f1d1d109e2b190cc883f3f0c73180651f410fbe1f78732883b396c03e8e98882f428403e8fa488274e2c93643ef889e0fba207d1cb227510362ad8a52879f00dc40e933d03a60f3a058c451016110061fb8f2687df13e430a832e87d701f489e43e78f0a3cc21e5cf810796394a1e7c03707f610ec99e81b303b90d962198485080a4c541ef85a9002600448f589688017114c21b860d0cd6061c0c692b9001640541b2429985321d321e6d3871eb50f2e55d8f5a83073bbc9c38ee4816315a42778917086e0cbc21b81830161067e01b819f2679027e148860108760fdc9758833110e31745178037275e027a1e1c3f708762eec6a282a3188220b2151c43b07ee0a8a187c75917b9060e393848681630c3c8da402d8e2605fc30f40079e32180468e8d2100aa020c1e38839234208d4003802d0b3a50743ce93430b0616240c181790dde08a4058800c876f43246d68fb2873b3e846d69078872f1b4436983ea813f0154975882d24ea462404f9220871b004c915438b90621e0c0278037230220bc416842510320f5c52183ee86fb113c19c837c870f00dc11243858b8a4a121c0d09320ca0a447cf437d889e4ae48d1832e86eb3d54726840507f62e9a1b5c085224d0a064bf828086cb1cb431b423d8c020154041843b078e4bac160927510fe20bc41682390452462440c84df244208f41f64361823e08b4512435ba762146a004c0090a290d66004837c81bf002406f418d801206321aac009159d0d36004853e868b00245a2434180124f5219cc0090df90cce0049270865f0024218418f8012063a190c601010200ec10a926f11d21e3c3c893b727990c7e30080810876269c98488e90fba1e3a18eca4b0e921c2a18bcd8f10ee01e2185c40713990c1639682fb85f60c0e10193b885f7373417cc82f1a890b8610f930085bf10dc3de4223a4b24792005c0090cd610dc0c6800b04450b768ca8563105a213216ac60d07ee10ec6a293c7105a15fc59e919485834104975429188820a420bdc3f708760f1c6a293c7105e05ec00642b7846a49d2154c56114260a9e491845c854b0fdc21d9426854701049e3429787ee38a2148d25b11250a3e15a8b8a851b11ec5dd428b930e2e62144c405147d0a1e38a935d11150a1601a804f078e20b407b882d04da206436893aa84ff1b6420741878c1a19c4229831d257217140c3427590ea485c9084273806a20bc4168831084a1e0c1eb83d500d205e413242718a624a5a133c083006a10ec1fd83c7105e20b48c48819157e48849d59297267a08dc322823901aa07543f98e4b04cd09b60418035009e10ec1fd83c7105e20b4418918910321e0c55f922127564a5c03481b7071e03540ea87c10fea1ee443785bf0af21fcc95284e10251099e3e084e12789095e1cd926484ab013c8c4881925ae31549d5409f903a06dc1fd933d25f60c0404f42518436209c6d5867103e209247c4423d81aa04a43dc883f092d089621d83fb278e4a546a2881d267a15cc35a883103661e0c92e830106f5088e110925883c313442f584d283bb4f1ca069294838f11642b190ae837700dc21d83fb08f64a520cfc43b07f635149e39295103a20b441886b50ae606cc40c87830b2245c46f8837b10b603441ac4187801218342298087086e2df48914155809a110401a87d68297028c75340f7854a0a9c3b940ef87123f52075c477265903a6232910507fa3a6a06bc38920a1031e5cb8341171503063ed823a80ff174c3344071801226cc9fe875080cb0fec8cd405980b6071a01fc09701c100b630080070c4100ae1fd91cc805310ec98992d0802f1b6c3f2400980b2002400b80ea804b10ec75f845880330d5412a4017803200940048017167613040048186802f002401284770dba00b401485ef098626d44a380650bc22c5432b8897113e2ce442889310baa2c940d98573264a21c422284bf001226d458a86a90dba00b41fa802b002e29040d381810f6a38ac2c8803f135e4a5484340658012109c03288c080531b740148065804a12f425d802c8053002407b40258012006456880ef02aa08f2004c02900e2386406b8008803f0b7417483c0801301c400f806501de10a42138417079e)) (q (ReplayFast.packedGroup 6 0x3c45958db301ad032e0908e771b12034c00580ca82d700bc8508059015e00bc0b5843b0312114c92a81e283133f4c7cc93550f2220bc9d98fda82d74284828812193ce3a22065d07913ce3ac2017c0af019600bc6d48122805f1014219848507be00bc98a859b0b5215fc1c4812107b6048e2028017890a4c542cd85a90ade005c501892c824310ec98489a7041e034c09140cb815e016409083db02d6045c2028de51f7e032c88b416b80b202bc090843b02d606249aa8791105e2aec6ac8fef27663fda0c4cabb022e42420b5c059015e048408b83db080a05ac4f38ecf19d6032c730416b880a42446cc8f9f019718343358e2d086a1694943808708a6032a090c121022e429a090c1211ab23ebc2028d59041e10ec0758fb682430484069803b1d1e278c74b41219ce6034e21d83fb0062137a057c059015e3b947898d131e72345406980d7814647240ff921c815f02bc79140cb86720f845258015070902ee55d8d591ddd02be786938f1c82356476f4059819602ec1c483dd00b20f6c05780d71bbe43fc8808345215e077c64389fb13fd035e05783db08160e2421d80f10ade2cac864860d0cd60f9406b93550f1e0df486340d796be41dc1a2822113b502be1ed840b071203c42b78b2b2192183433583e5219a0e245af856f0ac208846324059819602ec1c490a107ba10ec0c480bb01960e2420580550106190c1e380f10ade2cac06b935500761e3c8c4881901ee4664910822d045e08c408f84bf09de113c64381f914664e0c3a3848d07e616dc36881c706fa03344ff838d2606402c09080af0ee605a40b580590b7e0bbc43782f10fe9071e59586131b660d1c384418987ba02ec0658389265e102c0468527038e36a46ef906124de1e3c8c49221023e4e1427a8aab27be4cd4078856f03121f320e3c0550106190c21d83c70ade035c9aa803b0f2e1e3c4d387e12312206407b9199244208bc118811f0a620fcc36881c708890f7605d83dd01950f9621b856f0e5a401c31b43dd87123c9a1bec44f00aa462440c9199244208b408f86630b6628ca0c9c72d0441032e05d80cb03260d6c74c83fb20c237746ec864302a90d6e9c489388567280c1ad4193832613a47444193886612149c39315080a15fc2d4859b07be00bc0c982b313ce04249c48e70856704249c49004832710ec10789a7261213a4091c55b0f2e005c43e86250e1a335c98340cb81763c8c0658f1301a74e3c72340cb8ade10cc2429387262a10149c483df002e16a42cd8013002200bc06980cb23d634144b440cb9c9e032c7bd40d3a71210ec06983fb01963c740918f0681974e3c06540d39992280c54540cb9c7e3bd41fd816c8177064c06580bb218a2aec159911720ca085401d926f0f1e10ec6d4837d222a2dd42ad80d286fb42bc1b0c56116e90ace55d90e720ae4d543c7843b1b8e00ec4d3855b06fa034e07891892442047c563844f00aa46641168045237a0d84159874b0e8e12041478a4b14de4e0c069437d86fa4392159c40905650df655d883920ae00ec2168b7485674cb4a0482b286eb081c01d83078ac62dd2069c5c50afa27fc00e80d285671024022932d07be13642e794108327045c065cf231e5a02ec0c98f2701932aec79840058aba137402a808308760f1c22c8413105e20cc416883110961f0c41b91891032466491092a325ca08bc118812508621b442bc85390cea1a0437885bf0a26219c4378b39108e1fd444b858f0192031406580bf0ee611ac0e8800504be1db436f8306832702ec159819286c301548c4881923320d8491042b387ea10ec79a8f270c320f94075c56308ba20bc56b87a50afe03aa147c41909ee29bc4b241938876116c41691892442206497280d525461b4408f88330fc220bc02a9275046208bc05d8643078e3c3410481930ab61574217836b0c0616fc436886f1086125c34387f5038f074413583a90f99064e21d845b105e212c4198837105a4624910881925ca3c3410480d525461b443e1877d00aa49d4118822f051e3444078840b1eba1e9456b8acb03264bfc23185830c0a20f40e38844851f10ec22d882d23122064321828f021a10ba147c4090876116c41691892442206497280d525461b444198837105e1f0c425805524ea08c411780830c86104c24786030c0a16fc433886f038e34e40788192838f082442787f5056616240e8800483271c4c2468b4b0a7211dc3b486dd09a902ee0e38193038e3a3c05d81c7051e10341ba843b08ba158c1fa83db011a02ac76c866b11fa0df473b93f309210df6335860d086a169494383dd07c21b0400a838506fa3632206d2c706eb20bc3c893551ce50a3e0e380bb07b602340558e471ca238fc66584350c1a1694335928706ea0fd41ee83e10902122400a83850d461c8c72282c7051d0dd6723866b011a02ac10b41c786ea00c41fd80bb011a02ac321843b038e13a488b90fd1b5e080c20641c787f610ec27481c700620fec02a808308760f1c417882d10620a143c8918901ee1e0c6c0852489d300c41fd843b2676222c91c882d04ba4ac21bac0bb011a02ac2748f750cd60dd20e9c3fb00aa020c21d83c7256e00d40e982850f121e1c572926d231220642379199261a4a5c090836b045e15e421885bf0cfe50bc43644e987f6020c321888b050a3c74789866b042d) (q (ReplayFast.packedGroup 6 0xbec396909f042248e20c4c00707ee220400c83d1081e06448d7401983120064786419380b23bca0c4c0190326001c0c483f724f20f3c72041998ade2f1a0c9c007054606640c282030382064c6a2882d10324624419883708760fdc02092950b1a16142bf818900320f1c0e18edf010601541e18abf24424a8c97280f7045e097c36884630b7e219c436884f1086071c7bb8f850e1e511c3b641c78cd60b520e1c3f7036906660038d45105a20648c488330fc20fdc02082a30b0a062400c83c7038e07040c980070032351441987e108760fdc02092951dbe028c0e181988383064c0038d45105e10941fb801907a207020c9c007054615fc0c480190326080c0c88437162e3cca0c9c0071a8a20b440c918910661f841fb8041054616140c48019078e064c0e3c08300aa2afc91092a325ca03dc11782310da216fc06a886f0fea074413583af1e69064e003818900320fdc21d8041252a11dc0b582a30afe0fdc93c80c9086e3bc4306866b162e064c31b4189800e0fdc93c801905220a8c9c7857f0192062410181851c820fdc76f81b58146102c90e8b8703fe07ac16289ab0d160b449ca8934831300649c78e41000e00641fb9279052203240c4843b1ab620cc3f083f700824a541488199036a028c0e1c40b243a2e9c5b781c90bda18bc1358ba90ec62eaa0dad32b1dd5066623d8f788313001c00c843b07ee010494a847702d60a4476f416b814615bc078840b243a2e345d340c980fa3bba00cc0c902d6006421d800707ee00f426f83cf1ce505ae00c8007031205ac21d83f7007a137c0a5416b8876001c1fb803d09be00640b5818901020f1c09e8d45252a20bc4198425106e066435a83db038606d42888507248215d42c8885b108e182c44c86f70ed21db417f86e2836b424c6cc81b4838703c423b855b0a1a16d484981b581ae3e7a0cccb412129062601e877882d7006400383f7019205ac21b82fb0e5a4ee409e8203041615fc58b907082d710ec1fb803d09be416a0a5c3f708763514416918910322afc951822f03b9032621d800707ee00f42fd40198876001c1fb803d09be02041488d5b247204f494a88310406081c1058783003203243bb816b03121ad41fb843b078e06ec23c850d0a0e33440a541899daa39f20b5c43b07ee00f494a8477027a15fc6348ed51ce9032603e841e803310ec00383f7007a48e41038d5b106620dc94a820b040604f414884df01020f441ce8777003203220a5c6072481032635a800707ee10ec1e3840b019211e428685110a0e490430386cf0d9a1da46d140c98c860fdc1c0906d212a472c0518bad211d0066148843b07ee00f426f83d12472081c1ce929508ee04f42bf820b040631a48274007800e0064791402fa54a330a00cc007005e00640648121822e446200cc0070192121c00380c9003200ec08b8e9f07f610ec0e192388033001c82680190192001c55d90ab0642429a077c5290fdd03261ad8019a142001e090800700324d543c8882f03124c84103843b007648e41fa878f2312224c06480ef07b6156c0788b2b02963ea2077c007003203240c4812103324d543c8882f2642081c21d803b24720fd43c7918911261e5c44387e110fa00bc30c8601241e50742bf81b502d6156c0788fdb1656472c70180ef0297028c90e81c903fe07ac8d888c3029506d600c8007040e4d543cb887d0312483c2c48583283a0f1c3c78081255a1bcc21d88870c02317430c80c9024206642818791105e4c8401d92392312224c2b084ed09c60fa407b888d0e3a225c19a864104563f6c051921d16ee17b45bc4199a6aa1e4441793210f1e46244498199036a01e48a291cb1fb506662ae8561227d052e116814a8243001c00c80c902410626064802f219503260038019005e03240c4838903124d54103879710fa279c71a93871d2506269aa8207087600ec91c83f50f1e4624449818903322aec02288cf1f650666103843b007648e41fa93550f2e21f4907857f283a1e3c443860106422aec0228791105e4c848c488930fc2081c467816b1fe506264f384e082d719cc3b2875704d6291c32440c9800e006401793550f2e21f410389e7007603241c4816b270e3b5a0b5ccef19da10cc21d89a70ab6121498a857f0b52166c15940c9a1d210ec9aa8791105e4ecc8784019a0a2001c017905d00320d6c0648d59007212d421d83fb2472032e08b81c28193032425a8abb1f4242444499189105a01e484d40c989d2045c7cf401986b600646ac80d3041e39f401c831e803300641078f9f062e3e8a00cc601041e020421d8055112608d43c0879d0f424d0c966877d04521f8422e941d0df209a49ab87570d5e0062003c0071e4d02be300843b1dca4ce444982350f4246249a187e1105a09a422e875f1eb9001e0038f0d07124e3c6648ccb0331001e79380071e1a4e3c032cd591c81001e786802f000e02bc7bb8f751dd6224c55d879f1c9a1e0c03240af9e1a00bc06480af271e38ea057c055015e224c15b918907f620b403c8e54815f074c1e540078c3202bc7bb8eeb0c02224c11a808300aa001c3ce9189268608a4416852b264102be76f843b04120f1c04180551e6618048d0879d23121df44168623094e4c8202cc61907b6002a017c02f015e01640b580cb1f7236a4005841681973ea42b780cb0816) (ReplayFast.packedGroup 6 0x4c3494b884d024e049436881b70a6a20bc41887f30f061914034819703aa2cd205ec3fb006a50041eb93190106013c1e3800d8f0e4eb4034817905f202f40064059804a020c09183fb002e10ec02c81291ee605dc14284590ac63dfa0bbcd291a4a099c03c8f7e8253048c003802d0251016602c802502ab048c003812984b6020c01a804f07f60f1c40e888b0da220b407b815481fb462440c8271244101660128017000e0164797808d0c86115421b86710c864e1c2b78f5d0ac21cf457d8cb70e9a4694279832e80b300940418123006a013c1fd801708760f1c02c8f7b1a4a34a404792eb24ea4cfc417882d047208dc0ea91891032488494b80d505a61eec09480fd02ed01660128123005b020c1fd843b078e2074445882d2312206455f9221252e191429885352481009609183fb002e001c0168059030e00940e0868903d500960c98f2f0ce2029c1fd843b1e6a158497580250716131c5e3419387f628bc696418787f63bb43448eea80b300b4091804f07f6001c12d801709fe0f1c0c980590382074c0c38d370ade06b40e38f090ac2021423041d3800e005c02c81c102460fec12d84ff038e1584426882f084a469c7c081c39a5e0a6a02cc123009e0fec0038017078e074c02c8d2b0ade06b40e18f0480b3001c3388017014e15bc02c8f3483a7048c1fd8a2f002e001c02783c71a5e15bc0d68f070387021422f4193805a048c02783fb000e005c21d83c71dda15bc0e18ef10cde0a9477784370326158442680250716130492b8edb010a09ca0e1c3fb1dda15bc3218a2f1dde19c477985610e7a009465b8ca9098217940c0c90723a500b609183fb002e001c0168edf0302070c7ab418187f606040e941eb84b613fc691829b1eed074e0cc81c3814e19c410b419984b613fc0e14181806a029c33883fb042e190c7ae873d17ba4cf49b6942d15c100b600b8f31024600d41fd800704b6005c27f802d0302066476f80a7174e10140e1cd1505363d6a0e0c25b09fe074a0ccc66f11163ddc7be8f85105e157438984dd109648340628512830300b40918035000e096c00b84ff030207040e181c70332074e695829b1ef906662b08198838f096c27f8f851a7e0a6a0e1c007002e048c01a802d03020fec10b8ee48383001c00b80a71dbd06061fd843b0cde222c7c28f5b1efa20b42b08819241a4a5c071856f090a12340f0402d8246005c003818107f610ec975882d10324a5c417877d006a4cf40da80a703823dcc0168f7e83831804975882d078e503c417877d038200b47aa8f03080a04b44718b4f0a6a023a016c02d1b1d07067ae8f79080a238c20941b59de63bac01683168303001c00b8123009e00d41fd92eb10621e0c03380e3087620b440c9297091a0604053804f006a0fec97588310f06019c071843b105a206494b848d0c0215bc14493371eba3d1c109828683033b942b7828882f7113c16e8e5482e7096c27f850a8247001c00b801994be390200bc00704b6005c035803d02e608940b98007002e0fdc52f8cd304b60b8c036829b1d0202340bd8019022e048a00cc56f00323a0a0b9c01702e606045cd8007002e0fdc03680a71daa24e4426812d10b2156c0b183bd280a4efa0c0c791105e25020b9c007002e297c08b817317363a3c0358e9303123a1a0b9c0170f220be2091ca5f1cf9005e0b98007002e048a0bdce7f0a16395a091c25b09fe048c08b905682e7005c8284077843a4a8200bc00702e601dc00b843b02f60fec8628181084e11620c0c3fb00aa00ec040843b078e20b4142881901ee3e9c133417b8916001a03bc00700ee05ce00b817b022e0fec12d8173087606d43388181124a080c6e48aec836b0fec01d843b17a648e20c0c04f0f1e1e4c40c8783261a242c2db92d482f7001c00b8117085105ae337818080ef005c01d800700ee122c0b582030ce23ea40538cf9077a508414e416b89160fec0e04077859a297c03b83fb04b613fc01d808b0f2220bc0b58fd7227a142c936914082d7096c27f827921963ea46da829a80ef096c27f8ead1cba3ac466e832102d5005e00b938702f6005c00386710382080c21b856f00ee33e20bdc017270e06d40034017800e005c12d84ff0245005e003801702f5070601d92c0802f0fd40da825b09fe005a0dac3fb09150606124827f053505ee01d843b059a48e20b5c29b1d6501662b08bc68033029c39e8561179a1b5c0d68938800f001c00c817b1e1e01640b581811dc106463068333028e09d20c0cf0f00aa020c1fb843b078e35145dd882d08ee2064972848d02fe09cc721417f8ade492202cc007003205ec787805902d73cfc21d83f705190166787817f00b2021c0208da907ee10ec6a282a3177620b4418847710321e0c857816b1c864cf494b93ad03021234071856f0162134c0f0880b1e8247c43e4416b87ee05aa0bfc2a51e8505ee0bf801902f6001c2438189030b045484f417f82f6001c00c906700fa3e5c9f891ae82f7001c00c817b277204f40bf933b1d0905ee0038185235e015401e808107ee10ec5dd80bf02f506261fb8304830b062400c800703220fdc21d81c1215e04840da856310122134101882f084a06141b141b59b52379406b8fbe830b15fc0c281b51f4907060c883f7277204f4101857f030a06d4857932b1f7d064601e83f70876))))) (q (q (q (ReplayFast.packedGroup 6 0x297c720802d013e3c9a016c81908764a5c246881d0b7616e40038175078e33c4772803726324eb49e3933d08ee1ad423180e3060203440f081d90f8e475c4468eaf10c21bb43a0837f04de1d3c599402b81fa01a412d84ff00063cc452f802d005602140478eeb013e3d52047d2eb105e109411e8b411dc900b652f800703e202bc00385ad008e10141f084150aae180421d83c725d620b440c8085009e207494b85b7091a17e425e802d011e4aac94e8eeb021a3b6a047ceed047a3dca016c02d1dbd0216726823d1c75000e0018187024610ec3008a5f00564bac419888718ba20c43c1882d103220bc2128003078e15bc2858129103a4a5c2dc8193010a32940478f571a4a119c275803726324eb49e386b5232d064e52f802b25d615bc4188783105e10943be80a703264c649d6847701c6243c99b8efb1e16314c1c141939a2a06b477e412994be332c72781ad0251061e001805f800e297c12d81751ca2048c1c38f5880073cc421d800703e2061c02f80a714be096c0ba83c70a16390440e85bb1e5e3cb4300802f0006238c47d88c91e4e4f1c2f585871b8224020c3ca5f015f0fec720405f8c02029c975882f000e16b40238a5f03e20f1c20285570a160f844718ea5082a02bc40e85b700be17e425e86eb098a062c46193ec815f39349528e4e80d303f40348193033e048c0c38f230246067c0e083f7040202ba0e0c43b08b620b48c4881911263b94003843b01e2229402583ed091a05fe961847702fd061e015818703823b8404f8f38838310ec22d8187105e20c402784250f060adc0dacd631dc9067e0038f431dde0a440cccec91eb1064e034800708760f1c0c983f507f60fdc0cc8601033e47347728f551e7207dc041889301e200bc3ce838d1eae0dac9d38efc833f01a40c983fb0332001c2d68e4103ee067c79f80f1114a25fc1018317215d067e003806903260fec1fa81991c8207dc2d6819f036a3baa0cfc00700d2064c1fd83f5033239040fb85ad033e06d644982350f42221c9fb864a833f001c2d681f701e222944bf8203062e3bca0ccc43b1eea3d0c7778893231220b49d98f82832701a40c981991e7e08f47704199a5d620b48c488931dbd064e77780551e860adc77741879c7624ec721406980fa3c9c03481239d92001a034c00700d20fd41fd8d011c8101a603e8f27000e055400385ad008e3cc4975882d1032180421d83c71c824a5c24680691e7e0b0477c812d080a0f840c3841502463d02034d2eb105a206421d80071c824a5c24685ad008e01a42288139024501a61e380071e62390402792eb10621e0c30081931a4e347c4c5802f0392000c03441939e620f1c0038e41103a16dc79685ad008e10142ab83e10832106ca0f92eb105e1df430082c10e32061c6958f052172292c0c8c12d064e040a0c3c76f005d05562048d00824710142b693d107c103f6799812301fa061c0038155163e39020aac0071d92064a07ec007024618640ba8155033203f412d83871e4d03f60918199009e0fec0aa819101fa3b920ccc1550032064e2008edf00aa064615b8f2282ab1e140034123800e048c9a0815503223d1430c83cf079906460aa8123030f0fec97580070b4e3b241fd843b105e20b4418842510321e0c98692970b6e12340bc8f270ade001c2d3804f07f618641ed803726324eb4034847701c607242da880b03c2134c8e986eb0dce1c8450186a308ea060e57a817780264ba20aacf33024605dc0aa41798c1e507a0aac0070c3205d40cf815482ef048c30c8155006e0fec00381750876222c0dd881d044a4cf494a93c7106620b468e8d210b7216ec0eb86b5110e20642c8929710b6124c247888d1d5e181c3a082330c99055600387851e4d04a66528e3c82473904a1c8006819f0bac91040bd88761e7440d882f27f50166096929a804b0e9c5534017a6aa4282006c56f213e00341c4848510163a82006c56f1d3244046de8482800f001c00b8f0c800f048c00b8007004a01640bb8035019e055405e80830ce2013c1fd83c70ada00340944177804a001c00b812300b2033c21b803502aa02f433883fb1e6a064479940bd82ee096c27f850b1de633d405e8ef082ef096c27f850b01fb3bac07e940282ab013c1fd83c702aa020c22f415584b613fc2858ede819f033c1528f752806158c7c140cf82aa00d402783fb078e15ac0bb8083054a3e04337800d90ea033c98c800d07ad05de12d84ff0a160a94777415587f63fe2094c3fb087634c469a8f8502523dda05ecc87068a27ec0f481de80b302f40aa8058825309b493440cf889e4f2a05ec059004a048c0418527006a013c1fd843b078e3ed4033806903aa0734445881d105e20b43689189103203dc55f9221252e08e432280cf0fe6119c8f64059804a048c1fd8007002e016405e812904b613fc285856d080a3bac778866f154a3bca094c1991dc902f612d84ff0a1633d477283651de10166012812307f6001c00b8059017a096c27f850b0ada33d47728eeb080a38b46c384891dc60b1c15a8c8d01fb158c77940bd806a0fec12d84ff0a163bbc975933d105e1df40da4059804a048c1fd8017000e096c27f850b03063b9430092eb080a20bc3be8e7a804b005c091802500b23cbc0418035009e0fec21d83c728020f5c05e9189103203dc07e8abf2442) (ReplayFast.packedGroup 6 0x48bc3c78791231220bc05640b98086080c8bd897f017242c40f393a0824715bc6de40fd8006001c21d92eb247220b41019189112607dc2d3917b0d2a3ea207cc003127213d421b843b07ee356c417856f153902b6003802b11264bac1fa80ac81cf001c015864300d2001c18583db0006001c08a8939022e039c700911f03ee169c07c40e780560f6c00381f70b4e039c84f8de501f3087c8bd81e700b5039e003829128723eba034c21b03de010c2d38671274500ae52f802b0712000c015806901b7045c87340698616001a015c069219201a401590cb015e001a064c115224102ee08a8fc680d300ac00180bb019246bc034906f000e379c00183db1272033e192805b83ee010c20580f1114a4abc02d83bb05720c62064c3b7017700ac00380bb015e42b205dc0030312032405d93b88193000c00385a7086e0c0c58b402b805602fe86280bd822e000a056cd011f5102760fb866b288622dc2d38ea50086087c4f882e112fe45ec92c82bd0e4601ec35184b9098a11d2032c20b216100ae0158065000600f40038175029600ac001811707d500ae001803d07ee001c0ba843b005601a404e918910322afc95181b703b9027600183f7101a20b498b884d0a1a429a015c02b013a02b205dc20b217902b6001800728723fc408d8fcc813b001c2d381f70006087c4bf8f4d011f045c7f8402b87b600aa042c003007a0fdc040800708760f1c95d9295068620bc05f924c80d3000c01e800702ea052a032c0030067045c88b402b805606bc001402b8006001c03a845324aa357c0888dc88053215c35140198e5a2dea002c21f19cd000e03280050ade00cc00c83fb00063cbc22784ef00510016032803300320fec015800504b613fc00380031e5a3424797844f0ada3cd42b186e90e2600a4a01882f0832136c27c84f71e4e212c9a385a0806700cc00c804f07f6001c0ba83c700ca02f4042882d1062462440c8783157e48846f992a3036e047c09281271dee01a4555408591160062032cedf0006001412d84ff1a120a6a019c03300ca3b7a019c019009e0fec0158003000a096c321843b078e020c05e884b00661fcc7968d071a06180c302855d24da3cd4419882d16961c4c41b9189103249d440e922125ca06dc093853904761da435087d480d302b40734065800a096c27f80070006029c456809d025a34241ab8219246900ce01992e3105a462440c92210a6a4b92019c52d0a52033a00cc019000900ae019802b006e001c0ba800504b60892015c0050056297c728402b8006001c002806900660fdc0158f751f06158c954402b80660fdc01580050006001c306866d010a3934032817b1c9d021610d866d0c1a06e405481ef0d161a4c95c90810e664562032c02b00660fdca008b411c9900ce0038003000a00cc0328199000a000c00380698c1a0b7a019c3fb0065019601580651e62001400180070876478c306866d04363d540348f571eba113c2b19195247d01a668a860d00aa001c936882d231209548ca92211be610848ac8b3d023e3bf437d8903020101960028003000e00ce03291e31a2a00ca032cf59055a3942019d1e30372391a015c00700060014015821b01b63b7a015c00504b613fc00181c31ddd001679180030c8600ac019800507ee0532002c005005600cc6a2882d07ee2064972848d087605fc720403380ca3c9a015c06500d21864015847d1dc100ae015888b10621e0c417842500ca06d4002856f00d2186403e800308a600ac44588310f0620cc3f0804f07f60194002803302da019c77e80e3025a1a540b0801b07524594100897280d30194002800300d202141ed80071a1a463c770406980d201940428005000610dc30683db0c86001c45b85a70cd618dc390872716fe023a034c00700060194042800500d202be07884370b4e07dc58b866b0816510c10f809f8d1e150a034c005000e000c032808507b6332c8c78e3a80cb048c002402d8aba03e2002cf2d000a01a4016400580ca00b400383d1008e1e142d684050aae0f8423b8f231e5a106420a800307f6190c002888b105e20b4425816d1e6a2d2c23740058006190c0028f7b0ada00a2016cf2d005a100404f402d9e5a02bc20280070b5a011c21d8e4103ee03c403d897f005a3cd2057c3e7000d027e21d845b105e10945a08f2680cb3b7c032861900fa3c9c032802b07f6000c00388b70c8610ec02385ad080a155c1f08419013e348c68e8d1f1e7e292c445803302da1bb402f8833105a207499e8f031ee620dc40c85b7039204b494b85f9091e3de436e84bd0ac2329c61c92610a721c443b4409f9e4620742db888b106620dc41780070aae11dc20285ad00664cf40e485f90dba3cd42b187130f4a098c3b840658056000c003864300ca3b847778785011f0f3c77240658056000c003806500d23cb2042c0c91eb101a60dd8f2680cb0f6c45b80470f0a16b4202855707c234bc7ba8a4b08324dfc08c8f07032242ea015c02b1dbd00b610180ea8057000c003802d0c320194015405f8ada1d1c586402d8006114c00383db005a00ac306866b257201d4720402d8f0a02ec728402b80fa344c68a80751c8d000e79980fd000e01a412d84ff000600ac01683f507f6286452f91cc805b017c21d860125d620cc4438c5d10621e0c416882f084a096c0038ec90ade)) (q (ReplayFast.packedGroup 6 0x16bc0f68ce311e624420d6c2230c71067e3368247244a0e6c14a410b821649b20b6c89526d60cb20aac13b0e96154a02cc3a724c9002e0058154806b2da45b5833716d9002e02c804f0c1a18641ed819f006a3c5473c866b001605b49c3907282db3e6c2208031086e0ff48c28b4902f648e201ac035009e01647454035809e3ca40cf804f006a4e1c86040358c320f6c005866b006a10dc30683fd230a2d2453f89250f2620440b6419f833e013c868419f809e045c794419980da065e1fe81111cd5035e1fe83c5009a020c139926c80b301640aa4085822e441a02cc0590c320f6c042804f01ae045c00581092075035e02780850c320f6c68c80d683270e247b04191a20e045c79d405980b202120c4c38921a104f609e8f2881a3046c887408594be02140c4804f1c22383c0684189810a297c30c83db081603c42b78b2b01a1061e08a8fc882ff0d8481f417b94fe418c105906a82db0f5c2bf939c810b02140aac04f219d02160279053009e2aec52f8f2902aa045c7ef910722ae385430c83db040e00f45ba856122a2021449c41559f9e41cc89790f906ea44d20a6c20716e904f610390a2825310f42208fe0821720bc425802c81fb087c33d40f9827a3ba2069c66b0c1a13d406984d123c9034e21b84f501a618da042c40b01090276205809c80cb01940834071800601c4088902e80e30234001811101f1013e038810b009e08746d7800321861834027866d04b613fc07e81fd000604a20a5d13708d23b0a085c10b00e104f67e8806d07f2397a094d3eb00d9042e0018a2a81fb114c95c829a81f301b41fc8a5f1cd9039e0898f0081a319ac21b860d0ade0342027c04f00e1034e39387210fe24792027c04f01ce02bc06940ef88420ecc33240e78006013c069840b0ade03c4595866b086e18346df80d187ca08848038b16817f463c005404f80064294001804f01ce03ba027c003009e3a3205dc72d2169013e07780bf01760fe402784370102000c1e3860d0c32190c3358b49216a082c96c82bf06a64af43c78793039e1ad440c878322e20dec1f880d108c647f4420826510a215dc2c840ef817e02ec00193872185039e7248e8c81c704ec43940db80ae07dc021814327e9034e00180bf21b5030600190a4817f045c03840bd8cba482437585f2810b0d542b68131010902ee00190da810b113c335841916ba21cc2a893830e8e12744ff85710bee17f42e48c3a80e3000c7954065912a4892024c20720a9011e3a586fb0092152428485b115e2134a006c34d00e1001e9cb86628007001c03285ad00060034018804f07f6001c0328047010210ec1e3933b08b648e40e4882f1062080c0d2878302d2036a006c00700ca3b2400680bd1d1d019e10f8b1680cb02fc1fd8065010a02ea032c003017e01940698031009e0fec040800702ea10ec1e3878f0f261e4440c8783105e4a5c986890b00ce4bac22c8301036603440ec87c71672475c2df86830c0603bc24b40bb817e0fec21d92770006019405f89250c3203041028003017e0304032892507f6013c018806701c62dc47d483bd014e385c49c4065817e02ec03240db8966019a05dc3fb25f9019603280bf07f6021621d845b00062494018804f07f60204003817508760f1c41688312312206407b8783072e4a62032c0bf07f610ec96780c1017e000c492806501b6081405f83fb0876116c10188310f0602fc1fd804f000600c403380e3121607240608085000e042c05d8695025a029c009802702ba0efc8ce40db80ca036c06090c881b7021487a800680cb000c06d8185017e000c49280c100c9036e05f8003124a030410080850006048c49c40c1852602fe07380bf000602348d4805507ee003406d8003007a0fdc00381750876351494a813d105a1ad48c48819157e4884951838f036e45c40cb84df0181036e15b8e84817f000c1fb800d087603e466a803d01b602fa07cc3f70006001c07c934100d903e60018085031206140018189001a4ee41058e8681cf003474440db89be107205fc07d1cc5021604280be819f0d6433e4085852e0a4c747800d94be001c0018085001a36a420481f70b5a3a9449c8115213e02e60fb80f100b60e340f3400d810a00340018007041e23b420485ad12ca106408b8939022a48bc3c78155231207dc07888a5071a150c4bf8101020a047c1b392211f9502160018007010a033c6d48ddf022e24e408a80b921f9033e04280cf001a000c003843b041e07dc01c81171272045491784df0f1e0fd48c49221023e036c88f80f1071a2aaa06dcb27218a36d40564085819e0154003804303ee0212067c0070086000c06d80cf1b523ee46ef81171272045402b90fd09ea427c99a8325014607cc58840cf81b6000c00380f901ce0fd46808d4f1a9a24e408a80cf1f8d03e6001800701ce0fd468081171fa5039e0068003087600e426f40db801a1864001800708760fdc01e807d09be36a46a48117127204547df80b9819e427a056c0f10ade016c034c3b502c100ae2d68280801b297c034800d07b6000c003802b1bce02b2015c00700d223b400683db000600ac70480ad9272045406790ba80d3003406d8002805700340158291076d0036003802b0c8601a455d80e700c6000c08a893901f20034001803900560f6c00380fd07ea07dc2d38ea50172) (q (ReplayFast.packedGroup 6 0x2cf403282d7073209bc0068183020d019613d8bb10fbe08845d09253078205dc16d8065094a057426941b7866206da0ecc4f9051d0756106835e8383114412341af80260862033c5a700cd017e27c805e805707dc0154075868201d2094c43b025106b6184837682f3167c0bc412f8db61a62077c6191721039e00380a5001619ac2d38147031e013c11080290fbe018430683150f5a0bdc07786610bb206b4078838d020a3ca412a92d90f2220bc09780e704c611720d6c0ab040a2e9c0cac1d504f1063e306821f0e462cf455781fc828f0294003800b0b4e19ac30c804f04be183417093010c6e105420c81fd05564ae40a3415d88ee430495e8f28828f22543d6820317420f042a38bb1155e4bb40bb82db062617f434d83f5094a01940a3804327e9051e1fa80ab040a09c40148b8909a64e4c10940658ab6041403240a5800e002c6d58977104d027e176818e800f001c04ec78500150196030800d21810186094914908963f72006c2211e5220240d440078016169c335800703ee00349fc4029844a4472006c00b0b4e1864027825f000e027420581f701e2027a003c00b116e169c3358619009e097c3068061089e4ae40038437068a18dc0108028800f0574030804f00160194055844f014a09c40d687470cd606540e18af10c32097c30692b90e9606ac0f28221000e17745bb8635028e128400684ce835b19ac5cc85db039d0296030844f02ba002c03280ab009e19ac30680a50e961d1c0ca82710386051c39985ab0c6a00340f64195809e16c444a80d38d1e06b410240a580ca02ac027866b014a073c13840a580c2113c33592250c1a2e7c0ae800b00ca02ac2d381af0506029431b86b911fa0fba052c44f08322d7425881f280c3057400580650156013c45b85a70cd6186412f860d01a6076421b8b170c6e080c393872121b2073c93280a50dae21941728195028e01840e788650381029600585a70c1a19ac21b86370c32013c12f80a50bea051c32d9172831f0ba4127827e80c31a8c05b818f00c20a820ecc1d9009e01940ae820501a602ac3358271039e219437d91fb18990766027806501a602ac33581c304e10706626817f9e9242d47e4911d217200f40bf41b584f2076410240d3809e01940ae866b0dce06d40e0800b0c32013c12f86d50156169c33580d30ade47043478bc7189a3d3a0e0c7330e02081405581c083b343040ead3e702363d7a0e0c68f189906d6005804f00ca02ac0ae85a70cd6183431b8437040a183433585a70c6e105437581d903aa06dc17381c0833f08845bb415d8cd6002c10f88b70b4e1864027825f167a07e430692b924b20194055815d093a07cc0cf81b503ca06ac2b69253026a05920dac66b0b4e087c8bd85fd23d612ec2618166833f1834335800b0b4e087c59e8065033e07942ed8006833f19ac00585a7043e2cf445b8619009e097c0fc815d00ca02ac8bd91eb098a12f40b3415d8cd6002c10f88b70b4e1864027825f167a07e4306800505c20194055815d04e2073c9328199016e079a0ccc9390445065e335860d05150576335800b0b4e087c59e860d05c2042c02c81b482170574265816280cb042c027800b0c1a1ef421b866b0b4e086c92c8ce50c32097c03283b88217013c00581f10b4e19ac10d8295014a186412f8ce5033e090c929897f22f636ac92c88b70c3607e4403810b05dd044e12a811b0225042e24f847501c211dc09a860d00161ef421b804f032e0664085912f00da3d820cccf5f00da44b2085c00b1b561c340858198832f183400587bd086e013c0cb8279a28e0d248974197809e065c0869038832f002c30687bd086e013c0f1819704450666027913103323d8a089c1131dfd09d62b780f1068e136211bcc590cba08da138d157022e3da2137d0d904db098c86742678ade3272131c5630ac2454212fc3db1c1d09567a4902502224492124c171034d091e09c8a62847b010c4bf91e084773d7c2b18f60847302d407042378ada2c32102c2051e9108ce24f80e0845744142b09108842f05dc10b42259ea2046c89742239ec2043477f4221a166428c1058f28843311cc06f421781fe0ee2109cf630ac23d7a102c1172249037e06f84a48403056c29040298e4e1c8401441fd855606ba0fcc60d257218e439487b683e706843a5855883df0c4407e41ed978e2f643b38b9c83d724e451b41e9825a04020f0c1e10abe158c88841e1a22a158488741dd96ca2ddc12e8b8083b32e745cb833d17b5075644a81ae83a72e741878bda839f071c5ce41cd931e42d20e3cbd90eba2f720e1cbdb17b21d8c5ce408981120ee20e0c16d0e0e0ca45cf8a06836b2e7c1418664806b06d401a40d181a23cf20ddc12d279203fc27e86ff055e17440bb41b9a16a427c85c826b087a0a9a0dbc89526d646fa0dac1b5067e4b9a0dacb8306962e3a0d9c20b1e5506be5cf824f0cc906b65c2830d067a0d3c5c141a981ce42d20d0c3a707461992097d0bf034204bc7bc41a18236043c82440e78e76039c7b5419b996e32cc3ae8c9c825f044c78540658c1a19b495c821b0c7201940cd812f035245ea0cdc21b0cda0b5c0cf8af5033618e2097c21b035901960d0860d0cda4ae410d863924b2068c0d48247025e01920d4cce310be04aa0d0c60d0cda4ae410d8013004e02cc05b81a10352) (ReplayFast.packedGroup 6 0x2dba01ac7df000e094c055872301421a8a005c0650d7201c4055809d0d1e1ccc38080350016081204ec5a700ca1bac35c86d524b201c4003825301561c8c04e81e50bb605e4351809f0143203c0cc8003012d027e36a810b073e484c177409d8d7207740d1917b03c202740828bc7098e078c0748ba680e30194003882700e225dc10d85a70e5a07c42d5829504b24f0a038c78500e1027638083690e6501c6032882712ee019410d81f10b56169c003829504b24f0c0f8821b0b4e496452f8065100e026c51b819901f201c40a5409b80060662033c5630ac244ea032c00d000e169c03284370c6e46943078611085636ac170806703ee016403a809b0402487204dc3ad1942328c3ab826680eb0304851406780ce007c2e340678156074a032c7852602001c6d5820305c201d4006805910ba094c0328067012f43841d28b8080cf094c001826308ba2f6c0338b8080cb2174a16825302b6053c03290e1074a31dc63a8c79184e1c5c1c940658006098c22e8cb5105e01941124029a15e00a45c082351f6d01d6980820305c236ac0038075001b003486c407580b22174129803f075a01d487083a518e501d61d682530006098c22e8c731942019e41782d900cb1c5c3c892d91ec1016685a804f800642ca01fd09f01a2000c883811b1e7500a67c2811722dd00965b28b9d04c22e02006c00321c5002e00190b4800f002c3068619009e097c00680070cd600fc31a8453257202fc01283550771002e003800d0c1a19ac014800b08a61864027825f2572169c31b84190272050c22988b70ada017c00c93830d46199c17781ab05764bb411b403f800e00340058619009e097c012860d0cd600a422992b9017e169c98092590272114c2b6805f270647ec0d581a28053114c12684ae804b002c03384190b4e22dc30c804f04be19ac10f800708a607e40068019893a0702006c66b0c1a001c229800d0556002c45b8619009e097c04392b9017e09442d3802507820c44184831525da068c5dc8bf500321f7c13d8635031a0ce40dd850080330094335860d000e114c00682ab00161864027825f257202fc12883c10612169c18881770c6e10640f491bf062a510c1fa82210f0a4bb400c80290136054c0234029829e085a012c619009e097c00585a7001a001c335860d08a60aac45b92b90286087c17081ef03f20dbc17788c32512004605a925304650036003866b0c1a114c95c800b00ea003400384530016183430c804f04be19ac95c80bf0f0a09442d380110052088413d81b5003200fc37d9265112a01648fd802500364a2431a818d01fe140201fc04f000e186412f866b0c1a114c95c80bf001a002c04388b70b4e48940e7824d012e217c01f8635031a0ce428081bb01fe02cc0d5403f8016001c006866b08a64894126885f039e1864027825f04a2183495c80bf012e08842d39259020626dc0898bc103523d84018831a8053003400384530c1a1864027825f0cd64ae405f802924ca009400d81e7033100a600585a7116e1864027825f0cd6087c003845303f200340cb860d2572050c912824d0b4e494c01481f50356230c02e849f047100a6929821f01fa45ec4bf81c5118608ca008c00d000e114c0cb800b0c1a1864027825f010e19ac95c80bf0f0a094435c85d90022088439981b5067218d462d4011801a001c22981970bb61864027825f0cd6183495c800b028622dc2d38067043e07e407e841922f625fc00882ef03422a9a008c49f08ea131409980e0801b002c003866b001a114c3068619009e097c95c801100ae009406d40118016001c33582e1001a225430685a70c6e1064980820308a61864027825f257202fc3c281b5003200440e1826d0742054408183b88033453c7b4913522ae410c8ad4011912a114c95c80110be2176c33180bd02560ee2008c4532572050c37588c30dce004426384cd02c1004622992b90286230c2fb865d01421eac976400d801619ac9808203000e114c3068619009e097c95c80bf0f0a4894126800d197e453c7b4913522ae456c21e855d1012036c1d8400d800e114c5cc85db0cd64894306800b0b4e18dc20c930105c21864027825f257202fc12684532572050c45b86eb0dce0bbc02e800d0d3602d424f816d08ea131401f80d2801b114c95c86a30e160b0c0db8177027e0402003c09d000e19ac00585a70c1a003421b80190f7a00a46438345078200440118b628053002c00680af009e19ac00585a70c1a003421b87bd013e186412f86370032001c86082570e4e1c8445b86a301564364014856f008f2f1c5ec875b17b900a612b83150ade11fc1e082f7073219842ec8ba702fa00a41e98bb280532d545e1853317a90036335860d001a113c95c80070556002c02780a50c32097c45b85a703fa1d1c03282210f5a0f0418883090626510c0d180290c6a113c044856d008e0cba014c17725da22941fa80ab04e200a42b68bc704764af423b86cb1b610196335860d089e4ae415588b70b4e019c10f82e103f210640d681a3251206ac25180b5026a15440ac80e0801b002c335800d03ee039c030c40b28850036003814704ae013c00580a50b4e19ac0c78029015608140ca800d11ae19842ee8ba6801b002c33580e70b4e013c0528007028e063c0148205032a1f7c04f80610c32097c30681fd0842)))) (q (q (ReplayFast.packedGroup 6 0x436a008c065002e15840008007008e241c0188067089200dc1fe8003278e15fc31c820300223ca2023c065002e158439e800100c2011c033c0031d150186224803707fa018494a406580064302030ccb7195a13240628c2280b3000c87c4031814600c2023c0a317b900c63a9936d026e3a9a00bc017005900be0de83c080230ff44044009831601748ac8b3d0e4600442b840018002437400080091f59002e5cd91ad14250026000802f001600c400480411e55007e105801e808308d4224873d0eee081c9aa93a505621e5c3c781d103961f84443918904d221ec326921b07561b442bc85c1024a2cd2004d0551b7e0022018c0012185002e0058001214900be000802d800e438200bc0070006435a000c0171e5e002c30c83db0012000400b800721da42a47d8843f000e08d482c820726aa2d9c3cb87e1142609a47a787650e5a094c63b401f93464b6200bc0010c320f6c004800b000e158421e8017005e00b400f8561087a2d9c281823500060aa422e8833105a221c8c4887b14d646848e7857900a6170443387b1023900b6003800b0c320f6c0048001002e10dc0168ee10e7a10f42b0845d105a20a429e8ef90ade32dc48393bc805b00bc003800b0c320f6c0048001002e1cf42b08fa5007610dc016402f800e002c30c83db0012000400b802f0062000c78a40319f2a10f42b0845d105a46244198887105e1e440018235114e29ac10185ff246605ea017c0170e7a158421b90611e1e3e5c01e802d805e2dd200bc43d0ac241740238561002e3ccc01d814c802f000c88640018c320f6c004800b000e000400b843f20b200b47e08eed1fda158c5b3402da1523cbc1ba90e4802f446c84b8f7d22d60dd47fa40018ac210f40058001002e3e9400fcb671dbd005e00080170082002c30c83db0012007c39e843d0ac200c411a814d000611744178833105a212c21287e1110e4624414887b14d6486c8d086d10af21044093812500a614ec2e0886d10de210c796800304ee126401683d90d0e1c342bf87f50c72080c9ab40318002005c020800b0c320f6c004801f0e7a15840038f2316ea080c1088a7f06f232dc5ee815102b602ac0ab8c3f1946018c6118127024a0bf43d440018c320f6c0048f95001618641ed8009002e007c21e856100621174416918923420004786856101962dd2018d065022e3c3a00fc0070062007a023cfc516ce3bc2018c0070062023c77840319e6601042b0814d0241007e78f81172125005e03380070c320f6c004914308ba20bc3c890510016005c793400b803e3cac00f800b00623c9c797800704b613fc004804714be1cf42b080410052016422b882f084a0f541eb84770afe15bc0c08cb680b30ff4722856f056a32dc14c8c8e808f158470f8ef1008e297c729404781060f141fe92ef009a09ca018c01f04b613fc0048f0c803f002c00f80291455008e2738924803f002c00f91850046297c7484023a30a00f400380290ac2008c39e803116ea4552018c437005f080c2a68dd08047461452f8007022a3aa200fd0c7000e002c014825b09fe0024011801f0191008e2b0914301921cf4011802f1f8e1f9c5cd402f8076158467c8b74804741a47cc8e770062008c22e401f8e7a007a014c4370e5a08749e787d280472dd4419835d06a203b200fc0a9003e2f72005ca5f0015007ea16936d14b5002e0058f2b18be002e12d84ff0012001c0058023003e00a401780471c8a046472640479e5e3cb406b8ede805f10fc8c28d8d08ba20bc3c88a6725b100a601491851d52046c768401f878a007c21f80471dba38fc78d8f1919fe33ec041803707fa00bc94a8d9b278d011e8c28e75023639f2011c00b04b613fc004821d0046011c02c8e41008210fc001800707fa4f1c2bf8639120e3d8c1fe92eb1062000c39e8c6d16063b9a02cd18509c1011e78691851ce5008e12d84ff0012001c00f802300533bc47298f7701ae3df2011c007230a3a5200fcf1f230a3a02005cf27022e4312004c00d0016265c03280290e5a1c840058071000e241c011800900e601bc02387df02b6053c00f894527be226c173804304ea036457c40478ade011a004c02900460194393872d086e002c0218071000e241c2d385f508aa0184314805900ea0eb40048bb112ee09242e54009808e2a0c0044061914218ec30785ca808f066c02387670ebe32f2023c19b19461d6c64f402380ca1cb4005868f03ee1b54005804300ca001c2d38035034e18a4011817108aa448a014c00b0052002c0218065000e1ae42d381f7006a087ca0586350d1e1ccc0d386ff00461154197403583ee102c11e402983ee0182005c00b0019009600190d8801701940058071004a25dc3ef872d0156031c02c40258052169c0328071000e094c055890702ea18640e7802500e201d2014c06500161cb40388007015600d4001819e804b00945e78bdd170218c42ed8b8b17ae1adc238400b80ca002c10f86350406169c038800704a602ac01480ab120e022402381c7039e156c0a989770fbe085c0e480c70371022604486b90e66115419c400b8f0a01c40038253015600a42d3925900e202ac0038065120e002c0e780470fbe054c081809b006b094c05580968017169c92c807100ca1b5435c800b12ee068c2f885db02f200d404e80030399027605581b50442) (ReplayFast.packedGroup 6 0x2462b780f1003e03348ee8167076a487420580b501ba1cd2047c0031f5501ee001915720fe098c5b34079809e01ce00190d1022e002402740538ce6007a020c88520de3cc2018c04121b900b683e8f9d05e6422a00fc0311576007c0528031005a0034000801f21f6441401891cb000e444c1d28fbd00aa111c79e91990f3a1e4496c8203022e045498080bb221d00b6018800d0002007c003802d000643e488680531a96061479d40538006418c8838079105e1e4479d813d25b100b6852801f80622aec00f4029a6aa21e200fc031000e00340008029005a472c0018fab0006007c79482350006352c8598051875a082c9598268807308d4220800300723d2478a8a130fc220cc22d83f5011e24f201cc2350882000c0bd92cd08ba00e404587970f1e1f84443918904d24d5c8d083ad07561d7c02980511bda37bc057401f8006352c7b3912b22660eb4030801e805b0034018800123963eb40068031000200a46a590b5075a00b411a807b00e644b203dc23511261e843f081b304d101ce00f8f5e8053003402780310002472c00180291dce045c7ef40298062001c00680012396013c001806f1ece08ec11a856d005101be001811721a1018611a90d6806b081c70d83f500f500c6018838900c200d40018f65022e454a01ac031071201cc01a8003032100d6039800d000600d438990d0806b01cc018840701e201bc04b80350006101c04886d503ee262c05c81988123101c65580f118420cd400183d100c632ec0488cb9013631ac1078f28813705d40ce87b51929025e39b8885132502461ff89d880e7024403981cd0062101c078806f006b07dc2d6803506e6150a048c0bf001901ce0378031080e03c41e88063184232ac0fb855708063b1462484ab10460c0465787af0f9d01be018838900dd00ee2438215007649bc5ba87911f7e330c7e0406f80e601bc050807300de00440188d59001a01cc03782150076000c7dd8307220d01ce03790a480e301140018f611a2e346418b807311ca3d9a037c061001a00c46ac8407071201c40378edd1e32110407780ea80df082400680710062101c6ac806100de01ce00180eb08823b9a038c0310712101c6ac8061001a083c038800320fe3e6c22080ea80e300ec4f18003031101860188389009f436c08b8f2a8063018401880ab006201c4018804f00e60044030407380c201cc6d680031f7501ce01e8003001a36a420581f7145201cc5ba91790172487a039c0f1114a006c00185630456441c981921e809f00c4027807180b20182027c061006200446d68061001a00c40018fbb000600f40278b75042a418a027c0030ab6158c8839063042a162c04f4031806201c4030403180c20194018800900c100c60068061007a29ec10792d90f2620443cb887d0006025c6d68031009e3f7c7f08d511aa620547cd80ad0276016a027c40b01e2083c03092d90f1e4624001800d012e00f4018844116ea156c595804f008622940fb804b0122047c86880ad013e15fc9ff404f841e018400692d90f2620443cb887d0006025c868881520a500c6030803100e60184001809d00630184018820d22f2000c7a4403180c200242058dad001a000c0188fc925b21e5c41b87e110fa00f41d68715216e09ac13493051b3e23a40e481b1134e15fc30285610bfa1b743b58391047e1f643a24031800600f4205800d00c600c48c68b750ac2013c96c8797106e20043f08795007a0eb438a801f04d6367c47481b1046207242bf85810b16161c1e984110c0a17f436e876b0d9e1d1445c88bb0ff61f2c41f81db05920b3c17a884f093607541e480fb0645025e01e89e280c3429403090c31b5a3eb2030d0df1e5602f4030856d01e2317c059870d037e1d0c20a8939041e15b40788131253a026c25487970fc2025a059c20f013602cc3c781612312047c09892210c1102fe38990da817b018485a81cd1456102c4cf808f8ada03c4098808f02bd018603090de816b03c4195921c816702cc1b8897717ee030c62840b3984231ac061836d1929018654c806121b602cc8618f2b1af615bc078820f013e162c2058b2b01724152059d0b5022a3caa030c50303d6052400680b5081601840fb8a290172045c68d406180c2045c7a98f6d1e2e11ec05940b5822e3dba059c58b0fc501ee11a935523621e3c0e4918900f6012c8d040af8c9e19343f6857910d61702055c0032215029600190a28143000c831409f85964b6204ec1152239026e107922e812b00dc04a40979556058446f838c811f03c42b78aab27be1f34988838c8113000c868407789b2135c23680de80e7000c7a8407180064352037c0030325019e1078f2a804f009c0d740618412083c78b4047895617ca018c439039208d410787990afe17dc2db864b110622243c887a3114d00a61298c74802f00f41078495261100460018f3a8013000c794400180024374000800321a500060188029002e002412d80110e7a00040038443242a048c85a83ad19460cec1ca83c1192e0c4c0618c228063004454c40298052004479540298022317a004c00900224292004c0111e5600040088009005242d421b8adb021e403a017c0a30ade487407881ff141e00bc0b2400980223cac0088031000213fc00890a5014e01dc1228241043a07ec6e188c300120bba018d0b50236)) (q (ReplayFast.packedGroup 6 0x4e45638007002a2c3427c84f7001f003c00e4007800e48dc014c07d0049006e49c8a94802b48dc003807d004a04e42b68ac700be00640248a6f0272006402f80490ada2b1c0a28c590496494c00a8451080a312c02983e308322d742e2855126fa011a00ac56d158e0054537846500a5003e02e800f003604e42b68ac708a203cc0148049006d00a62b6874b02aa2d7425b84ac803b00740078a6f237a22d40294011802200a2013c60114d5004600880028047044401c4011804e00c4011844d0022023401e879f115600941fc806d009d00f60088783102200941bd83f9018a4c5a013c117004e24e2011c023002d00de04380ce806b24e40014023800624e400181170046009e9c480328047001c01280450022000c011806b089e15b401883f9006a009c440803f007a010404984ef084a4c4c98b8787018a0dea013c3f91682203440c8447072e205c3c68037009a020c1e280f72312149c0869221157e476407292b4804700b40118011158600cc23d8b41102646ac5a5800c80470044001802700c6096c9858023005900d601b93090f261e0c3c788192312083c0268083088e0ac4910929f046208bc06a80348047083c0848023023e00e42b784f527be2aac99a8865016e12945a84035806e0f1407b8819041e0fe472482bf06a64af41cb826503ae2b4a013c02700d60022013c08d07f201b403a4011806a297c00840058022001200fc953003d006627b8018804300840134053880a1392028ca9d1035000600081cc809f00041d2404b800228aa024c0011b7d011600090de8087000488940418002443a01fc0011bc500f60008de0807700046e140398002403a01ac0011d1900ce00090da80630004867402d80024372014c0011f59005e00090e080130004882400580023a72001cf2b0003000400b80050152000400b8a1d0009000601480031d160004018802d001100c6000803104b601f4047403180063a2c00180311e5100b6220802d249d00c60008003000e01bc01890d70406000c12d83fd25d620bc6e6872d044100c6003803110ba493a018c3fd257a11dc0378437276900b61fe8441258e0254416825d19c100ae053879a800302940168073005213fc015803100060f44338800121b100c6003802f810e02c2015c003005200ac86a402d80520ff403680088057000c0358f288053019400bc009002e022400193890212403200fc3bd014e04b470b942324a64f0400d81e6802f045c0044011800a0e2400b801f00223cf200fc02d000a102455d802b003e033401481f70b5a3a940ec802f0ce500a60148017006100a679580178052005c01490a4805f15b4071805a805301bc867802d000a1024015801f019a03c42b68b2b0052016c1da813b0f9900a601691cb005e00b402a844700521e3c8c4881911262afc910822d023e438400f80cd000a1024078856d1656076455d8045089e038c8de8a250aa24e0c3a3849d025e27fc2728a6f0dd605ba018c00508122aec018402d800a102455d802b003e0334078802d03ee22942d691ff1d4a25fc976896500b60dcc1b38419083619cc45b831c805b013c0028d59157600b4008800515763564027802d081200c60018f651e2a0824018402d825200b4857803303c200ea016c07b005a000c2b1855d22b500be08b8fe8805b000c08b8b6720fd00ae0028389007e00bc0028abb0712101c016803515760e24203802b040600c201ac8530063000c7b480711ec900be0168003000a2aec01a89290712101c08a9125217e03ac85d402d800a0e240e6400b80b243ea002c005014a002a00bc0030109002e8528005800a01948618005800a00247958005800a015c0518ae90015001600b808f005a005c0058079003e03340fb8003008601840178203041e088486a8dbb0e5a27c42d3930f057a4914002402f807a463404583f50f1e462496b804b23c100b6016808f002d00b600b800b00f2007c0188003019a00b40178325207d00c6003803d044e01040188b7507ea156c0fb801f01e208f42bf85df13a216f201ac20b13a900c622084df172a463200bcfad002e00f4005807921c2433c17988930406082c018879d216a10943968b2307ea07dc2d3823c8063019c86f40179f5a001c005804300f2007c0fb90e3002e00be45b81f700860334078856f0816077c01688a516560b946438069003a147c14183a700ee105420d807e805b03c42b7840b1656016a00bc03d21be4c243c7918901020f1411390b50e2a433c00b8055244215fc08f81a522f605a4555877301ea403a005c00b004b0194861400b80160024795800b80f2002c0518091003e0334017400b80f2002c0128003005a352c829812900062d9c86c856121a500b6029807900160094001905300f2002c012803d0006001c8ae808b0f2620443cb887d21aa205403c40258092415401280071a96438487180311f59009686f858b0ade027a005c00b00060884012803d01161e5c43e8003000e414c85990d5006a4362005c049216a00e4870802d074a002c8714039800e438c024803d01161e5c43e90df20aa00d62c587f6805f03c42b7802f08162caa012c003007a00947cd908520d6420c11a8050804b000c0c3807901e2000c0bd808b0f1e462404b8235006a486c009811f1556009401c800b02fd025e00181152255) (q (ReplayFast.packedGroup 3 0x1634a80108003000c49c8011000a000401d801e800b000c008800b000e026411680050d2a00842218865025a096c27f816b0011002e0088007014e2cbc2119205005500260188017008a0034016873d0102009c61f8cb1110614d411440078022026409680a704fa15bc0b140058022000c0038005001e48544fa8022800b00140198433090a4ed2002c003002a00140b98040800b001400391cb09de15ac46d848d02e6010c004800b00fa03a400c40058092142c0024015802a00ca00cc43700a237c200ac25b0052001c024802e801f0a7c2b681410035001e024856d003a1d1c09c8ac7000e005400c800e803b) (ReplayFast.packedGroup 1 0x6045c01980010866000c242840507be004c002893880030094000856f000e13d401a4007886e1484001872d00950006008800100f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35115 : (runProg 6 (evenMask 217) (s35115,get4 s35115 0) p35115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h14 h21 h38 h52 h56 h70 h74 h80 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R Z7312 u104 104),(R u1 Z3 1)⟩,⟨Z1036,Z4396,Z1036,Z1036⟩,⟨(R (R Z1843 u44 44) u52 52),Z4989,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u37 Z2703 37),Z6548,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3818,(R Z7536 u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1238,Z4536,Z1238,Z1238⟩,⟨(R u108 Z2145 108),Z5591,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2925 57),Z6804,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4037 u8 8),Z7649,(R Z666 u78 78)⟩,⟨(R u27 Z1402 27),Z4664,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R Z6048 u70 70),Z2325,Z2325⟩,⟨(R u121 Z3138 121),(R (R Z6924 u70 70) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z898,Z4256,Z898,Z898⟩,⟨(R u27 Z1554 27),(R (R Z4822 u8 8) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,Z6355,Z2547,Z2547⟩,⟨Z3335,(R Z7034 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3658,Z7340,(R u65 Z28 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4430,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1895 101),(R Z5052 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6610 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z352,Z3863,(R (R Z7568 u21 21) u85 85),Z352⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4570,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2203 108),(R Z5748 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2944 121),Z6826,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z735,Z4072,Z7695,Z735⟩,⟨(R Z1472 u21 21),Z4700,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R Z2379 u78 78),(R Z6079 u70 70),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3192,(R (R Z6958 u70 70) u128 128),Z3192,Z3192⟩⟩,⟨⟨Z930,Z4288,Z930,Z930⟩,⟨(R u91 Z1592 91),(R Z4858 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2577,(R Z6398 u128 128),Z2577,Z2577⟩,⟨Z3388,Z7092,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R Z7371 u104 104),(R u1 Z45 1)⟩,⟨Z1180,Z4464,Z1180,Z1180⟩,⟨(R u37 Z1962 37),Z5326,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2805,(R (R (R Z6718 u21 21) u70 70) u85 85),Z2805,Z2805⟩⟩,⟨⟨(R u14 (R u10 Z470 10) 14),(R Z3894 u8 8),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u14 (R u10 Z470 10) 14)⟩,⟨Z1355,Z4600,Z1355,Z1355⟩,⟨(R u108 Z2263 108),(R Z5879 u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2978 121),(R (R Z6855 u99 99) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z765,Z4110,Z7760,Z765⟩,⟨(R u14 Z1506 14),Z4730,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2414,Z6106,Z2414,Z2414⟩,⟨Z3225,(R Z6977 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u91 Z973 91),Z4320,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1654 u128 128),(R Z4882 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2618 u52 52),(R (R (R Z6419 u21 21) u85 85) u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3486,Z7113,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3780,Z7502,(R Z139 u99 99)⟩,⟨Z1206,Z4504,Z1206,Z1206⟩,⟨Z2064,Z5474,Z2064,Z2064⟩,⟨Z2854,Z6742,Z2854,Z2854⟩⟩,⟨⟨Z560,(R Z4008 u8 8),(R (R (R Z7610 u21 21) u85 85) u104 104),Z560⟩,⟨(R u91 Z1384 91),(R Z4634 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),(R Z5994 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3074 u52 52),(R Z6889 u70 70),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4222,(R Z7806 u104 104),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1527,(R Z4791 u8 8),Z1527,Z1527⟩,⟨Z2443,Z6245,Z2443,Z2443⟩,⟨Z3276,(R (R Z7003 u70 70) u99 99),Z3276,Z3276⟩⟩,⟨⟨Z1016,Z4360,Z1016,Z1016⟩,⟨Z1761,Z4924,Z1761,Z1761⟩,⟨(R u116 Z2685 116),(R Z6461 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3550,(R Z7140 u99 99),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R (R Z7321 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z1108,Z4404,Z1108,Z1108⟩,⟨(R u116 Z1860 116),Z4995,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2714 37),Z6560,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3825,(R Z7541 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1243,Z4544,Z1243,Z1243⟩,⟨(R u108 Z2157 108),Z5595,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2929 57),(R (R Z6808 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 (R u10 Z676 10) 14),(R Z4044 u8 8),(R Z7655 u99 99),(R u14 (R u10 Z676 10) 14)⟩,⟨(R u91 Z1421 91),Z4672,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u14 Z2339 14),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨(R u121 Z3149 121),(R Z6930 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z905,Z4264,Z905,Z905⟩,⟨(R u27 Z1564 27),(R Z4831 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2559,Z6362,Z2559,Z2559⟩,⟨Z3352,(R (R Z7055 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,Z7348,(R u65 Z32 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4438,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1899 101),Z5235,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,(R (R Z6625 u104 104) u128 128),Z2788,Z2788⟩⟩,⟨⟨(R u80 Z396 80),Z3873,(R (R Z7573 u21 21) u85 85),(R u80 Z396 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4576 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2251 108),(R Z5770 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2948 57),Z6837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4082,(R Z7702 u99 99),(R Z747 u16 16)⟩,⟨Z1489,Z4708,Z1489,Z1489⟩,⟨Z2383,(R Z6083 u70 70),Z2383,Z2383⟩,⟨Z3202,(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),Z3202,Z3202⟩⟩,⟨⟨Z934,Z4296,Z934,Z934⟩,⟨Z1606,(R Z4865 u8 8),Z1606,Z1606⟩,⟨(R u116 Z2581 116),(R (R Z6402 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3434,(R (R Z7097 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3739,(R Z7387 u128 128),(R (R Z87 u70 70) u74 74)⟩,⟨Z1184,Z4472,Z1184,Z1184⟩,⟨(R u37 Z1972 37),(R Z5413 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),(R (R Z6722 u70 70) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u14 (R u10 Z477 10) 14),(R Z3985 u8 8),(R (R Z7594 u21 21) u85 85),(R u14 (R u10 Z477 10) 14)⟩,⟨(R u27 Z1362 27),(R Z4608 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2267 108),(R Z5954 u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2982 121),(R Z6861 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z808 80),Z4118,(R (R Z7771 u99 99) u104 104),(R u80 Z808 80)⟩,⟨(R u14 Z1510 14),(R Z4769 u8 8),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2424,Z6124,Z2424,Z2424⟩,⟨Z3252,(R (R Z6983 u70 70) u99 99),Z3252,Z3252⟩⟩,⟨⟨Z989,Z4330,Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4886 u8 8),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2627 116),(R (R Z6428 u21 21) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3509,(R Z7119 u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3787,Z7512,(R Z164 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4512,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2083 57),Z5502,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2858,Z6769,Z2858,Z2858⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4014 u8 8),(R (R Z7621 u21 21) u85 85),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1389 91),Z4642,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2294 37),Z6006,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u116 Z3093 116),(R (R Z6893 u70 70) u104 104),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z830,Z4230,(R (R Z7817 u104 104) u128 128),Z830⟩,⟨Z1533,(R Z4800 u8 8),Z1533,Z1533⟩,⟨(R u108 Z2462 108),Z6250,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3285 u56 56),(R (R (R Z7008 u70 70) u99 99) u128 128),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u116 Z1022 116),Z4368,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1775,Z4929,Z1775,Z1775⟩,⟨(R u116 Z2689 116),Z6494,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3568,(R Z7146 u104 104),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7326 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z1112,Z4412,Z1112,Z1112⟩,⟨(R u37 Z1885 37),Z5000,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),(R (R Z6572 u99 99) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3839,Z7554,(R Z322 u8 8)⟩,⟨Z1247,Z4552,Z1247,Z1247⟩,⟨Z2185,Z5636,Z2185,Z2185⟩,⟨(R u121 Z2934 121),(R (R Z6813 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z680 14),Z4056,(R Z7662 u104 104),(R u14 Z680 14)⟩,⟨(R u91 Z1425 91),Z4682,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u14 Z2348 14),(R Z6061 u70 70),(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3169,(R Z6948 u70 70),Z3169,Z3169⟩⟩,⟨⟨Z911,Z4272,Z911,Z911⟩,⟨(R u27 Z1571 27),(R Z4841 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2563 u52 52),(R Z6370 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3373,Z7065,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7356,(R u1 Z36 1)⟩,⟨Z1156,Z4448,Z1156,Z1156⟩,⟨(R u101 Z1904 101),Z5240,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2795,Z6656,Z2795,Z2795⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3877,(R (R Z7578 u21 21) u85 85),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1307,Z4584,Z1307,Z1307⟩,⟨(R u108 Z2255 108),(R Z5834 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2952 57),Z6845,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4094,(R Z7736 u99 99),(R u80 Z754 80)⟩,⟨(R Z1498 u85 85),(R Z4716 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R Z6093 u70 70),Z2389,Z2389⟩,⟨(R Z3206 u128 128),(R (R (R Z6968 u21 21) u70 70) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u27 Z941 27),Z4304,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1627 u16 16),(R Z4870 u8 8),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2586,(R (R Z6408 u21 21) u85 85),Z2586,Z2586⟩,⟨Z3452,(R (R Z7102 u21 21) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R (R Z7491 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R Z1196 u85 85),Z4484,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1999 101),(R Z5439 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2834,(R Z6728 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u27 Z522 27),(R Z3992 u8 8),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u27 Z522 27)⟩,⟨(R u27 Z1368 27),Z4616,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2271 108),Z5975,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6872,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z812 80),Z4198,(R Z7782 u99 99),(R u80 Z812 80)⟩,⟨(R u14 Z1514 14),(R Z4776 u8 8),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2430,(R Z6134 u99 99),Z2430,Z2430⟩,⟨(R Z3260 u128 128),(R (R Z6992 u70 70) u99 99),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1000,Z4342,Z1000,Z1000⟩,⟨Z1712,(R Z4891 u8 8),Z1712,Z1712⟩,⟨(R u116 Z2677 116),(R (R Z6441 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3515,(R Z7129 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z181,Z3801,Z7520,Z181⟩,⟨Z1230,Z4520,Z1230,Z1230⟩,⟨(R u121 Z2100 121),Z5516,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u116 Z2898 116),Z6776,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4024 u8 8),(R (R (R Z7632 u21 21) u85 85) u128 128),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1394,Z4650,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R Z6029 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3110 57),(R Z6899 u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4240 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1541,(R Z4804 u8 8),Z1541,Z1541⟩,⟨Z2488,(R Z6258 u99 99),Z2488,Z2488⟩,⟨(R Z3290 u56 56),(R (R (R Z7015 u70 70) u104 104) u128 128),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u116 Z1028 116),Z4378,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1789,Z4935,Z1789,Z1789⟩,⟨(R u116 Z2693 116),Z6509,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3577,Z7161,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7333,(R u65 Z24 65)⟩,⟨Z1132,Z4422,Z1132,Z1132⟩,⟨(R u101 Z1891 101),Z5039,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,(R Z6592 u99 99),Z2753,Z2753⟩⟩,⟨⟨Z347,Z3859,(R Z7560 u128 128),Z347⟩,⟨Z1251,Z4562,Z1251,Z1251⟩,⟨(R Z2194 u44 44),Z5650,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2939 121),Z6819,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 (R u10 Z690 10) 14),Z4064,Z7676,(R u14 (R u10 Z690 10) 14)⟩,⟨Z1446,Z4692,Z1446,Z1446⟩,⟨Z2369,(R (R Z6068 u70 70) u99 99),Z2369,Z2369⟩,⟨Z3178,(R Z6953 u70 70),Z3178,Z3178⟩⟩,⟨⟨Z923,Z4280,Z923,Z923⟩,⟨(R u91 Z1585 91),(R Z4846 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2568 116),Z6380,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3380,Z7085,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3708,(R (R Z7362 u99 99) u104 104),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1168,(R Z4456 u56 56),Z1168,Z1168⟩,⟨Z1958,Z5270,Z1958,Z1958⟩,⟨Z2801,(R Z6711 u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z455 u74 74),Z3882,(R (R Z7583 u21 21) u85 85),(R Z455 u74 74)⟩,⟨Z1344,Z4592,Z1344,Z1344⟩,⟨(R u108 Z2259 108),(R Z5858 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2973 121),(R Z6850 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4102,(R (R Z7747 u104 104) u128 128),(R u80 Z759 80)⟩,⟨Z1502,Z4722,Z1502,Z1502⟩,⟨Z2401,(R (R Z6097 u70 70) u128 128),Z2401,Z2401⟩,⟨Z3211,(R Z6972 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z964 91),Z4312,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,(R Z4876 u8 8),Z1643,Z1643⟩,⟨Z2606,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2606,Z2606⟩,⟨Z3463,Z7108,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R Z7496 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R Z1200 u85 85),Z4496,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5467,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2841,(R (R Z6735 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z554 91),(R Z4000 u8 8),(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z4624,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2275 108),Z5989,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6882 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4212,(R Z7789 u99 99),(R u80 Z822 80)⟩,⟨Z1518,(R Z4781 u8 8),Z1518,Z1518⟩,⟨Z2434,Z6238,Z2434,Z2434⟩,⟨Z3268,(R Z6998 u70 70),Z3268,Z3268⟩⟩,⟨⟨(R Z1011 u52 52),Z4352,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1737 u38 38),(R (R Z4898 u8 8) u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2681 116),Z6453,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3540,Z7135,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z190,Z3813,Z7528,Z190⟩,⟨Z1234,Z4528,Z1234,Z1234⟩,⟨Z2122,(R Z5583 u56 56),Z2122,Z2122⟩,⟨(R u57 Z2917 57),(R Z6797 u99 99),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z622 14),(R Z4032 u8 8),(R Z7643 u99 99),(R u14 Z622 14)⟩,⟨(R u27 Z1398 27),(R Z4657 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z6040 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3117 57),(R Z6920 u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z887,Z4248,Z887,Z887⟩,⟨(R Z1550 u78 78),(R Z4810 u8 8),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u57 Z2499 57),Z6284,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3322,(R (R Z7026 u70 70) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1032,Z4388,Z1032,Z1032⟩,⟨Z1822,Z4967,Z1822,Z1822⟩,⟨(R u116 Z2697 116),Z6527,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3589,(R Z7172 u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7315,(R u1 Z4 1)⟩,⟨Z1095,Z4398,Z1095,Z1095⟩,⟨(R (R Z1844 u44 44) u52 52),Z4992,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u37 Z2706 37),Z6550,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3820,(R Z7537 u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1240,(R Z4538 u56 56),Z1240,Z1240⟩,⟨Z2148,Z5592,Z2148,Z2148⟩,⟨(R u57 Z2926 57),(R Z6805 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4038 u8 8),Z7650,(R Z668 u78 78)⟩,⟨(R u27 Z1403 27),Z4666,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R (R (R Z6049 u21 21) u70 70) u85 85),Z2329,Z2329⟩,⟨(R u121 Z3142 121),(R Z6926 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z899,Z4258,Z899,Z899⟩,⟨(R u27 Z1558 27),(R Z4826 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2548,Z6357,Z2548,Z2548⟩,⟨Z3337,(R (R Z7035 u70 70) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3660,Z7343,(R u65 Z29 65)⟩,⟨(R Z1143 u85 85),Z4432,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1896 101),(R Z5053 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6612 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u80 Z384 80),Z3864,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u80 Z384 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4572,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2209,(R Z5749 u56 56),Z2209,Z2209⟩,⟨(R u121 Z2945 121),Z6829,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z739,Z4074,(R Z7696 u128 128),Z739⟩,⟨(R Z1473 u21 21),Z4702,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2380 u78 78),(R Z6080 u70 70),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3193,(R (R (R Z6959 u21 21) u70 70) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z931,Z4290,Z931,Z931⟩,⟨(R u91 Z1596 91),(R Z4861 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2578 116),(R Z6399 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3390,(R Z7094 u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R Z7375 u104 104),(R u65 Z64 65)⟩,⟨Z1181,Z4466,Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z5327,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R Z6719 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u14 (R u10 Z471 10) 14),(R Z3974 u8 8),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u14 (R u10 Z471 10) 14)⟩,⟨(R Z1356 u74 74),Z4602,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2264 108),Z5890,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2979 121),(R Z6857 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z768,Z4112,Z7761,Z768⟩,⟨Z1507,Z4732,Z1507,Z1507⟩,⟨Z2416,Z6108,Z2416,Z2416⟩,⟨Z3234,(R Z6979 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z979 91),Z4324,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1659,(R Z4883 u8 8),Z1659,Z1659⟩,⟨(R Z2619 u52 52),(R (R (R Z6420 u21 21) u85 85) u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3489,Z7115,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3783,(R Z7503 u99 99),Z141⟩,⟨Z1212,Z4506,Z1212,Z1212⟩,⟨(R u57 Z2067 57),Z5479,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2855,Z6745,Z2855,Z2855⟩⟩,⟨⟨Z565,(R Z4009 u8 8),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z565⟩,⟨(R u91 Z1385 91),(R Z4636 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2287 37),(R Z5996 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6890 u70 70),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4224,(R (R Z7807 u104 104) u128 128),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1528,(R Z4792 u8 8),Z1528,Z1528⟩,⟨Z2449,Z6246,Z2449,Z2449⟩,⟨Z3277,(R (R Z7004 u70 70) u99 99),Z3277,Z3277⟩⟩,⟨⟨Z1018,Z4362,Z1018,Z1018⟩,⟨Z1762,Z4925,Z1762,Z1762⟩,⟨(R u116 Z2686 116),(R Z6463 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3551,(R Z7142 u99 99),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R (R Z7322 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z1109,(R Z4406 u56 56),Z1109,Z1109⟩,⟨(R u116 (R u108 Z1864 108) 116),Z4996,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2722 u21 21),Z6564,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3830,(R Z7544 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1244,Z4546,Z1244,Z1244⟩,⟨(R Z2168 u74 74),Z5596,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2930 121),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 (R u10 Z677 10) 14),(R Z4046 u8 8),(R Z7657 u99 99),(R u14 (R u10 Z677 10) 14)⟩,⟨(R u91 Z1422 91),Z4674,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,(R Z6054 u70 70),Z2341,Z2341⟩,⟨Z3155,(R (R Z6931 u70 70) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z908,Z4266,Z908,Z908⟩,⟨(R u27 Z1565 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2560,Z6364,Z2560,Z2560⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7351,(R u65 Z33 65)⟩,⟨(R Z1147 u70 70),Z4442,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1901 101),Z5237,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2790,(R (R Z6626 u104 104) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3874,(R (R Z7575 u21 21) u85 85),(R (R Z402 u70 70) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4578,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2252 108),(R Z5784 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2949 57),(R Z6839 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4084,(R Z7703 u99 99),(R u80 Z751 80)⟩,⟨(R Z1494 u85 85),(R Z4710 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2385,(R Z6084 u70 70),Z2385,Z2385⟩,⟨Z3203,(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z935,(R Z4298 u56 56),Z935,Z935⟩,⟨Z1615,(R Z4866 u8 8),Z1615,Z1615⟩,⟨(R u116 Z2582 116),(R (R Z6405 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3436,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z7389,Z88⟩,⟨Z1193,Z4474,Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z5431,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),(R (R Z6723 u70 70) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u14 (R u10 Z478 10) 14),(R Z3986 u8 8),(R (R Z7595 u21 21) u85 85),(R u14 (R u10 Z478 10) 14)⟩,⟨(R u27 Z1363 27),Z4610,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2268 108),(R Z5956 u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2998,(R (R Z6862 u104 104) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z809 80),Z4120,(R (R Z7773 u99 99) u104 104),(R u80 Z809 80)⟩,⟨Z1511,(R Z4770 u8 8),Z1511,Z1511⟩,⟨Z2425,Z6125,Z2425,Z2425⟩,⟨Z3257,(R Z6986 u70 70),Z3257,Z3257⟩⟩,⟨⟨Z990,Z4332,Z990,Z990⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4887 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2646 u99 99),(R (R Z6430 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3510,Z7122,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3789,(R Z7513 u99 99),(R Z166 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4514,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2086,(R Z5504 u56 56),Z2086,Z2086⟩,⟨(R u116 Z2886 116),(R Z6770 u99 99),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4016 u8 8),(R (R (R Z7622 u21 21) u85 85) u128 128),(R u80 Z596 80)⟩,⟨(R u91 Z1390 91),Z4644,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2296 37),Z6008,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6895 u70 70),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u1 Z840 1),Z4232,Z7835,(R u1 Z840 1)⟩,⟨Z1535,(R Z4801 u8 8),Z1535,Z1535⟩,⟨(R u80 Z2465 80),Z6252,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R Z3286 u56 56),(R (R Z7010 u70 70) u104 104),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u116 Z1025 116),Z4370,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1786,Z4930,Z1786,Z1786⟩,⟨(R u116 Z2690 116),Z6496,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3572,(R (R Z7151 u104 104) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7329 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1113,Z4414,Z1113,Z1113⟩,⟨(R (R u37 Z1888 37) u38 38),Z5029,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2738 101),(R Z6578 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3840,Z7555,(R Z323 u8 8)⟩,⟨Z1248,Z4556,Z1248,Z1248⟩,⟨Z2188,Z5644,Z2188,Z2188⟩,⟨(R u121 Z2935 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z681 14),Z4058,(R Z7665 u104 104),(R u14 Z681 14)⟩,⟨(R u91 Z1426 91),Z4684,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2350 u38 38),(R Z6062 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,(R Z6949 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z918,Z4274,Z918,Z918⟩,⟨(R u27 Z1572 27),(R Z4842 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2564 u52 52),(R Z6371 u104 104),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3694,Z7357,(R u10 (R u1 Z37 1) 10)⟩,⟨Z1157,Z4450,Z1157,Z1157⟩,⟨(R u101 Z1936 101),Z5242,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2797,(R Z6670 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R (R (R Z7579 u21 21) u85 85) u99 99),(R u65 Z443 65)⟩,⟨Z1322,Z4586,Z1322,Z1322⟩,⟨(R u108 Z2256 108),(R Z5847 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2953 57),Z6846,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z755 80),Z4096,(R Z7739 u99 99),(R u80 Z755 80)⟩,⟨(R Z1499 u85 85),(R Z4717 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R Z6094 u70 70),Z2392,Z2392⟩,⟨(R Z3207 u128 128),(R (R (R Z6969 u21 21) u70 70) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u27 Z945 27),Z4306,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u16 16),(R (R Z4872 u8 8) u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2587,(R (R Z6410 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3456,(R (R Z7104 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R (R (R Z7492 u21 21) u85 85) u99 99),(R u1 Z100 1)⟩,⟨(R Z1197 u85 85),Z4486,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2000 101),Z5443,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,(R Z6729 u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z529 27),(R Z3994 u8 8),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u27 Z529 27)⟩,⟨(R u27 Z1377 27),Z4618,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2272 108),Z5976,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6873 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z813 80),Z4202,(R Z7784 u99 99),(R u80 Z813 80)⟩,⟨Z1515,(R Z4777 u8 8),Z1515,Z1515⟩,⟨Z2431,(R Z6136 u99 99),Z2431,Z2431⟩,⟨(R Z3262 u128 128),(R (R Z6993 u70 70) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1001,Z4344,Z1001,Z1001⟩,⟨Z1726,(R Z4892 u8 8),Z1726,Z1726⟩,⟨(R u116 Z2678 116),(R (R Z6442 u21 21) u85 85),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3536,Z7131,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z186,Z3805,(R Z7522 u99 99),Z186⟩,⟨Z1231,Z4522,Z1231,Z1231⟩,⟨(R u121 Z2106 121),(R Z5538 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6793 u21 21) u85 85),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4026 u8 8),Z7633,(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1395 27),Z4652,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R Z6030 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3111 57),(R (R Z6900 u70 70) u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4242,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1544,(R Z4806 u8 8),Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R Z6260 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3317,(R Z7022 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z1029,Z4380,Z1029,Z1029⟩,⟨Z1791,Z4940,Z1791,Z1791⟩,⟨(R u116 Z2694 116),Z6510,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3578,(R Z7162 u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7334 u99 99),(R u65 Z25 65)⟩,⟨Z1134,Z4424,Z1134,Z1134⟩,⟨(R u101 Z1892 101),Z5040,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2760,(R Z6594 u99 99),Z2760,Z2760⟩⟩,⟨⟨Z348,Z3860,(R Z7565 u128 128),Z348⟩,⟨Z1252,Z4564,Z1252,Z1252⟩,⟨(R Z2195 u44 44),Z5690,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2940 121),(R Z6820 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z691 14),Z4066,Z7680,(R u14 Z691 14)⟩,⟨(R Z1468 u21 21),(R Z4694 u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2376,(R (R Z6070 u70 70) u104 104),Z2376,Z2376⟩,⟨Z3180,(R Z6954 u70 70),Z3180,Z3180⟩⟩,⟨⟨Z924,Z4282,Z924,Z924⟩,⟨(R u91 Z1586 91),(R Z4847 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2570 116),Z6382,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3382,(R Z7086 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7364 u99 99),(R u1 Z41 1)⟩,⟨(R Z1170 u21 21),Z4458,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1959 37),(R Z5273 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2802,(R Z6713 u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u14 (R u10 Z460 10) 14),Z3883,(R (R Z7585 u21 21) u85 85),(R u14 (R u10 Z460 10) 14)⟩,⟨Z1348,Z4594,Z1348,Z1348⟩,⟨(R u108 Z2260 108),(R Z5869 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2975 121),(R Z6851 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4104,Z7754,(R u80 Z760 80)⟩,⟨(R u14 Z1503 14),Z4724,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2403,(R (R Z6098 u70 70) u128 128),Z2403,Z2403⟩,⟨Z3213,(R (R Z6973 u70 70) u99 99),Z3213,Z3213⟩⟩,⟨⟨(R u91 Z967 91),Z4314,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1644 80),(R (R Z4879 u8 8) u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2613,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2613,Z2613⟩,⟨Z3465,(R Z7109 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R (R Z7498 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1201,(R Z4498 u56 56),Z1201,Z1201⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5469 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2849,Z6736,Z2849,Z2849⟩⟩,⟨⟨(R u91 Z555 91),(R Z4002 u8 8),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),Z4626,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z5990,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6885 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z823 80),Z4214,(R (R Z7790 u99 99) u128 128),(R u80 Z823 80)⟩,⟨(R u14 Z1519 14),(R Z4782 u8 8),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2435,(R (R Z6241 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3270,(R Z6999 u70 70),Z3270,Z3270⟩⟩,⟨⟨(R Z1013 u52 52),(R Z4354 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1758,(R (R Z4899 u8 8) u56 56),Z1758,Z1758⟩,⟨(R u116 Z2682 116),Z6454,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3543,(R Z7136 u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z191,Z3814,Z7529,Z191⟩,⟨Z1235,Z4530,Z1235,Z1235⟩,⟨(R u10 Z2135 10),Z5587,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2918 57),(R Z6798 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z624 14),(R (R Z4033 u8 8) u56 56),(R Z7644 u104 104),(R u14 Z624 14)⟩,⟨(R u27 Z1399 27),(R Z4658 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R Z6045 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),(R Z6921 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z890,Z4250,Z890,Z890⟩,⟨(R Z1551 u78 78),(R Z4811 u8 8),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 Z2503 57),(R Z6289 u128 128),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3327,(R Z7028 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u116 Z1033 116),Z4390,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1825,Z4979,Z1825,Z1825⟩,⟨(R u116 Z2698 116),(R Z6534 u99 99),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3591,Z7308,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7317,(R u1 Z6 1)⟩,⟨Z1106,Z4400,Z1106,Z1106⟩,⟨(R u116 (R u108 Z1858 108) 116),Z4993,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 Z2708 37),Z6552,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3823,(R (R Z7538 u99 99) u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1241,(R Z4540 u56 56),Z1241,Z1241⟩,⟨(R u108 Z2154 108),Z5593,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2927 57),(R (R Z6806 u21 21) u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4040 u8 8),(R (R Z7652 u99 99) u104 104),(R Z669 u78 78)⟩,⟨(R u27 Z1404 27),Z4668,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,(R (R (R Z6050 u21 21) u70 70) u85 85),Z2332,Z2332⟩,⟨(R u121 Z3143 121),(R Z6927 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z901,Z4260,Z901,Z901⟩,⟨(R u27 Z1559 27),(R Z4827 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2551,Z6358,Z2551,Z2551⟩,⟨Z3341,(R (R Z7036 u70 70) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7344 u99 99),(R u65 Z30 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4434,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1897 101),Z5212,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6618 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z385,Z3866,(R (R (R Z7570 u21 21) u85 85) u104 104),Z385⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4573 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2222 u99 99),Z5755,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z2946,(R Z6830 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z742,Z4078,(R Z7699 u99 99),Z742⟩,⟨Z1476,Z4704,Z1476,Z1476⟩,⟨(R Z2381 u78 78),(R Z6081 u70 70),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3194,(R (R (R Z6960 u21 21) u70 70) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z932,Z4292,Z932,Z932⟩,⟨(R u91 Z1597 91),(R Z4862 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2579 116),(R Z6400 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3432,(R (R Z7095 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z7383,(R u65 Z65 65)⟩,⟨Z1182,Z4468,Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z5340,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2819,(R Z6720 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u14 (R u10 Z472 10) 14),(R Z3976 u8 8),(R (R Z7591 u21 21) u85 85),(R u14 (R u10 Z472 10) 14)⟩,⟨(R Z1357 u74 74),Z4604,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2265 108),(R (R Z5902 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2980 121),(R Z6858 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z770,Z4114,(R Z7762 u128 128),Z770⟩,⟨(R u14 Z1508 14),(R Z4741 u8 8),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2418,(R (R Z6117 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3237,(R Z6980 u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z980 91),Z4326,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4884 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2621 116),(R (R Z6425 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3495,Z7116,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3784,Z7506,Z161⟩,⟨(R Z1223 u56 56),Z4508,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u57 Z2070 57),(R Z5490 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2856,(R Z6747 u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z567 10),(R Z4010 u8 8),(R (R Z7618 u21 21) u85 85),(R u10 Z567 10)⟩,⟨(R u91 Z1387 91),Z4638,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R Z5998 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6891 u70 70),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z828 80),Z4226,(R Z7810 u104 104),(R u80 Z828 80)⟩,⟨Z1530,(R (R Z4795 u8 8) u56 56),Z1530,Z1530⟩,⟨(R (R Z2458 u16 16) u44 44),Z6247,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3280,(R (R Z7006 u70 70) u99 99),Z3280,Z3280⟩⟩,⟨⟨(R u116 Z1019 116),Z4364,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1763,Z4927,Z1763,Z1763⟩,⟨(R u116 Z2687 116),Z6472,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3563,(R Z7143 u99 99),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u1 Z18 1)⟩,⟨Z1110,(R Z4408 u56 56),Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z4997,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),(R Z6566 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3833,(R (R Z7545 u104 104) u128 128),Z300⟩,⟨Z1245,Z4548,Z1245,Z1245⟩,⟨Z2170,Z5610,Z2170,Z2170⟩,⟨(R u121 Z2931 121),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 (R u10 Z678 10) 14),(R Z4048 u8 8),(R Z7658 u99 99),(R u14 (R u10 Z678 10) 14)⟩,⟨(R u91 Z1423 91),(R Z4678 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u14 Z2342 14),(R Z6056 u70 70),(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3158,(R (R (R Z6946 u21 21) u70 70) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z909,Z4268,Z909,Z909⟩,⟨(R u27 Z1566 27),(R Z4836 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2561,(R Z6366 u99 99),Z2561,Z2561⟩,⟨Z3359,Z7057,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R Z7353 u99 99),(R u65 Z34 65)⟩,⟨Z1148,Z4444,Z1148,Z1148⟩,⟨(R u101 Z1902 101),Z5238,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2792,(R (R Z6627 u104 104) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z406,Z3875,(R (R Z7576 u21 21) u85 85),Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4580,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2253 108),(R Z5785 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2950 57),Z6842,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4086,(R (R Z7733 u99 99) u104 104),(R u80 Z752 80)⟩,⟨(R Z1495 u85 85),(R Z4712 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2386,(R Z6090 u70 70),Z2386,Z2386⟩,⟨Z3204,(R (R (R Z6965 u21 21) u70 70) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z936,(R Z4300 u56 56),Z936,Z936⟩,⟨Z1621,(R Z4867 u8 8),Z1621,Z1621⟩,⟨(R u116 Z2583 116),(R (R Z6406 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3437,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R (R Z7489 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1194,Z4476,Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z5432,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),(R Z6725 u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z515 27),(R Z3988 u8 8),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u27 Z515 27)⟩,⟨(R u27 Z1364 27),Z4612,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2269 108),Z5966,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6869,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z810 80),Z4192,(R (R Z7774 u99 99) u104 104),(R u80 Z810 80)⟩,⟨(R u14 Z1512 14),(R Z4772 u8 8),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2427,Z6130,Z2427,Z2427⟩,⟨(R Z3258 u128 128),(R Z6989 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z992,Z4334,Z992,Z992⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4888 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2674 116),(R (R Z6432 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3512,Z7126,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3791,Z7516,(R Z167 u8 8)⟩,⟨Z1228,Z4516,Z1228,Z1228⟩,⟨(R u121 Z2093 121),(R Z5505 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,(R Z6771 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4018 u8 8),(R (R Z7625 u21 21) u85 85),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1391 91),Z4646,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2299,Z6022,Z2299,Z2299⟩,⟨Z3105,(R Z6896 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z852 u21 21),Z4234,(R Z7836 u128 128),(R Z852 u21 21)⟩,⟨Z1537,(R Z4802 u8 8),Z1537,Z1537⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6254,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R Z3288 u56 56),(R (R Z7011 u70 70) u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z1026,Z4372,Z1026,Z1026⟩,⟨Z1787,Z4932,Z1787,Z1787⟩,⟨(R u116 Z2691 116),(R Z6497 u99 99),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3574,Z7158,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R Z7330 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1114,Z4416,Z1114,Z1114⟩,⟨(R u101 Z1889 101),Z5034,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2740 101),(R Z6580 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3854,(R Z7556 u128 128),(R Z324 u8 8)⟩,⟨Z1249,Z4558,Z1249,Z1249⟩,⟨(R Z2191 u44 44),(R Z5648 u56 56),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 (R u10 Z688 10) 14),Z4060,Z7673,(R u14 (R u10 Z688 10) 14)⟩,⟨(R u91 Z1427 91),Z4688,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,(R Z6064 u70 70),Z2358,Z2358⟩,⟨Z3173,(R (R Z6950 u70 70) u99 99),Z3173,Z3173⟩⟩,⟨⟨Z920,Z4276,Z920,Z920⟩,⟨(R u91 Z1580 91),(R Z4843 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2565 u52 52),(R Z6372 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3376,(R (R Z7082 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7359,(R u1 Z38 1)⟩,⟨Z1158,Z4452,Z1158,Z1158⟩,⟨(R u101 Z1937 101),Z5244,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2799,(R Z6686 u128 128),Z2799,Z2799⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R (R Z7580 u21 21) u85 85) u104 104),(R u65 Z447 65)⟩,⟨(R u10 Z1324 10),Z4588,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2257 108),(R Z5848 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2954 57),(R Z6847 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4098,(R (R Z7740 u99 99) u128 128),(R u80 Z757 80)⟩,⟨Z1500,(R Z4718 u56 56),Z1500,Z1500⟩,⟨Z2395,(R Z6095 u70 70),Z2395,Z2395⟩,⟨(R Z3208 u128 128),(R (R (R (R Z6970 u21 21) u70 70) u85 85) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u27 Z951 27),Z4308,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u80 Z1635 80),(R Z4873 u8 8),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2592,(R (R Z6412 u21 21) u85 85),Z2592,Z2592⟩,⟨Z3460,(R (R Z7105 u21 21) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u1 Z101 1)⟩,⟨(R Z1198 u85 85),Z4488,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z5460 u56 56),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2839,(R (R Z6730 u70 70) u128 128),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z531 27),(R Z3996 u8 8),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z4620,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2273 108),(R (R Z5977 u21 21) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6877 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z820 80),Z4204,(R Z7785 u99 99),(R u80 Z820 80)⟩,⟨(R u14 Z1516 14),(R Z4778 u8 8),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2432,Z6146,Z2432,Z2432⟩,⟨Z3265,(R Z6995 u70 70),Z3265,Z3265⟩⟩,⟨⟨Z1003,Z4346,Z1003,Z1003⟩,⟨(R Z1734 u38 38),(R Z4893 u8 8),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2679 116),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3538,Z7132,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z188,Z3810,(R Z7523 u104 104),Z188⟩,⟨Z1232,Z4524,Z1232,Z1232⟩,⟨Z2112,(R Z5568 u56 56),Z2112,Z2112⟩,⟨(R u57 Z2915 57),Z6795,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u14 Z619 14),(R Z4028 u8 8),(R Z7634 u99 99),(R u14 Z619 14)⟩,⟨(R u27 Z1396 27),Z4654,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R Z6032 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),(R Z6918 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z883,Z4244,Z883,Z883⟩,⟨(R Z1547 u78 78),(R Z4807 u8 8),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u57 Z2493 57),(R Z6262 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3319,(R Z7024 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u116 Z1030 116),Z4382,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z4956,Z1818,Z1818⟩,⟨(R u116 Z2695 116),Z6512,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3579,Z7165,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,Z7337,(R u65 Z26 65)⟩,⟨Z1136,Z4426,Z1136,Z1136⟩,⟨(R u101 Z1893 101),Z5048,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2771,(R Z6605 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z349,Z3861,(R Z7566 u128 128),Z349⟩,⟨Z1253,Z4566,Z1253,Z1253⟩,⟨(R u108 Z2197 108),(R Z5734 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2941 121),(R Z6821 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4068,(R Z7688 u99 99),(R (R u14 Z695 14) u16 16)⟩,⟨(R Z1469 u21 21),(R Z4696 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2377 u78 78),(R Z6077 u70 70),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3181,(R Z6956 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z927,Z4284,Z927,Z927⟩,⟨(R u91 Z1590 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2571 116),Z6384,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3384,(R Z7087 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7367 u99 99),(R u1 Z42 1)⟩,⟨Z1173,Z4460,Z1173,Z1173⟩,⟨(R u37 Z1960 37),Z5295,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2803,(R Z6715 u70 70),Z2803,Z2803⟩⟩,⟨⟨(R u10 Z463 10),Z3884,(R (R Z7586 u21 21) u85 85),(R u10 Z463 10)⟩,⟨Z1351,Z4596,Z1351,Z1351⟩,⟨(R u108 Z2261 108),(R Z5870 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2976 121),(R Z6853 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z761,(R Z4106 u56 56),Z7756,Z761⟩,⟨Z1504,Z4726,Z1504,Z1504⟩,⟨Z2406,(R (R Z6099 u70 70) u128 128),Z2406,Z2406⟩,⟨Z3219,(R (R Z6974 u70 70) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z970 91),Z4316,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u80 Z1646 80),(R Z4880 u8 8),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2615 u52 52),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3479,(R Z7110 u104 104),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3776,(R (R Z7499 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1202,(R Z4500 u56 56),Z1202,Z1202⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5470,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2850,Z6738,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z557 91),(R Z4004 u8 8),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z4628,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z5992,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,(R Z6887 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z4218,(R Z7794 u99 99),(R u80 (R Z824 u78 78) 80)⟩,⟨(R u14 Z1520 14),(R Z4783 u8 8),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2437,(R (R Z6242 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3271,(R (R Z7000 u70 70) u128 128),Z3271,Z3271⟩⟩,⟨⟨(R Z1014 u52 52),(R Z4356 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1759,(R (R Z4900 u8 8) u56 56),Z1759,Z1759⟩,⟨(R u116 Z2683 116),Z6455,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3545,(R (R Z7137 u99 99) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z192,Z3816,(R (R Z7531 u99 99) u104 104),Z192⟩,⟨Z1236,Z4532,Z1236,Z1236⟩,⟨(R Z2138 u44 44),Z5588,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2923 57),Z6800,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z631,(R (R Z4034 u8 8) u56 56),Z7646,Z631⟩,⟨(R u27 Z1400 27),(R Z4660 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R Z6046 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R Z6922 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z894,Z4252,Z894,Z894⟩,⟨(R Z1552 u78 78),(R Z4812 u8 8),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2537,(R (R Z6349 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3331,(R Z7029 u70 70),Z3331,Z3331⟩⟩,⟨⟨(R u116 Z1034 116),Z4392,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1831,Z4983,Z1831,Z1831⟩,⟨(R u116 Z2699 116),(R Z6536 u99 99),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3593,Z7309,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R (R Z7320 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z1107,Z4402,Z1107,Z1107⟩,⟨(R u108 Z1859 108),Z4994,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2712 37),Z6558,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3824,(R Z7540 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1242,Z4542,Z1242,Z1242⟩,⟨(R u108 Z2155 108),(R Z5594 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2928 57),(R (R Z6807 u21 21) u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z670,(R Z4042 u8 8),(R Z7654 u99 99),Z670⟩,⟨Z1420,Z4670,Z1420,Z1420⟩,⟨(R u14 Z2336 14),(R (R (R Z6051 u21 21) u70 70) u85 85),(R u14 Z2336 14),(R u14 Z2336 14)⟩,⟨(R u121 Z3144 121),(R Z6929 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z904,Z4262,Z904,Z904⟩,⟨(R u27 Z1560 27),(R Z4828 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,Z6359,Z2558,Z2558⟩,⟨Z3351,Z7054,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z7347,(R u65 Z31 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4436,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1898 101),(R Z5231 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2781,(R Z6622 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u80 Z387 80),Z3868,(R (R Z7572 u21 21) u85 85),(R u80 Z387 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4574 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2250 108),Z5768,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z744,Z4080,(R Z7700 u99 99),Z744⟩,⟨Z1483,Z4706,Z1483,Z1483⟩,⟨Z2382,(R Z6082 u70 70),Z2382,Z2382⟩,⟨Z3201,(R (R (R Z6961 u21 21) u70 70) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z933,Z4294,Z933,Z933⟩,⟨(R u91 Z1598 91),(R (R Z4864 u8 8) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2580 116),(R (R Z6401 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3433,(R (R Z7096 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7385,(R u65 Z71 65)⟩,⟨Z1183,Z4470,Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z5347,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,(R Z6721 u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z475 10),(R Z3984 u8 8),(R (R Z7592 u21 21) u85 85),(R u10 Z475 10)⟩,⟨(R Z1358 u74 74),(R Z4606 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2266 108),Z5930,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2981 121),(R Z6860 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,Z4116,(R (R Z7770 u99 99) u104 104),Z776⟩,⟨Z1509,(R Z4768 u8 8),Z1509,Z1509⟩,⟨Z2420,(R (R Z6118 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3251,(R Z6982 u70 70),Z3251,Z3251⟩⟩,⟨⟨Z985,Z4328,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4885 u8 8) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2624 116),(R (R Z6426 u21 21) u85 85),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3508,Z7118,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3786,Z7509,(R Z163 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4510,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u57 Z2076 57),Z5492,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2857,(R (R Z6766 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z579 10),(R Z4012 u8 8),(R (R Z7620 u21 21) u85 85),(R u10 Z579 10)⟩,⟨(R u91 Z1388 91),Z4640,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R Z6000 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6892 u70 70) u99 99),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 (R Z829 u78 78) 80),Z4228,(R (R Z7816 u104 104) u128 128),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1531,(R Z4797 u8 8),Z1531,Z1531⟩,⟨(R (R Z2461 u16 16) u44 44),Z6248,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3283,(R (R Z7007 u70 70) u99 99),Z3283,Z3283⟩⟩,⟨⟨Z1021,Z4366,Z1021,Z1021⟩,⟨Z1773,Z4928,Z1773,Z1773⟩,⟨(R u116 Z2688 116),Z6484,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3564,(R (R Z7144 u99 99) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u65 Z19 65)⟩,⟨Z1111,Z4410,Z1111,Z1111⟩,⟨(R u37 Z1880 37),Z4999,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),(R (R Z6570 u99 99) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3835,Z7552,(R Z321 u8 8)⟩,⟨Z1246,Z4550,Z1246,Z1246⟩,⟨Z2181,(R Z5634 u56 56),Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R (R Z6812 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z679 14),Z4054,(R Z7661 u104 104),(R u14 Z679 14)⟩,⟨(R u91 Z1424 91),(R Z4680 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u14 Z2345 14),(R Z6058 u70 70),(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3161,(R Z6947 u70 70),Z3161,Z3161⟩⟩,⟨⟨Z910,Z4270,Z910,Z910⟩,⟨(R u27 Z1570 27),(R Z4838 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2562 u52 52),(R Z6369 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3372,Z7058,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z7354 u104 104),Z35⟩,⟨Z1154,Z4446,Z1154,Z1154⟩,⟨(R u101 Z1903 101),Z5239,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2794,Z6654,Z2794,Z2794⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3876,(R (R (R Z7577 u21 21) u85 85) u128 128),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4582,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2254 108),(R Z5833 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2951 57),Z6843,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4088,(R Z7735 u99 99),(R u80 Z753 80)⟩,⟨Z1496,(R Z4714 u56 56),Z1496,Z1496⟩,⟨Z2388,(R Z6092 u70 70),Z2388,Z2388⟩,⟨(R Z3205 u128 128),(R (R (R Z6966 u21 21) u70 70) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u27 Z938 27),Z4302,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1624,(R Z4869 u8 8),Z1624,Z1624⟩,⟨Z2585,(R (R Z6407 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3439,(R (R Z7101 u21 21) u85 85),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R (R Z7490 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R Z1195 u85 85),Z4480,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1998 101),Z5433,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2831 u56 56),(R Z6726 u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3990 u8 8),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u27 Z518 27)⟩,⟨(R u27 Z1365 27),Z4614,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2270 108),Z5974,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6871,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z811 80),Z4196,(R (R (R Z7775 u99 99) u104 104) u128 128),(R u80 Z811 80)⟩,⟨Z1513,(R Z4774 u8 8),Z1513,Z1513⟩,⟨Z2429,Z6132,Z2429,Z2429⟩,⟨(R Z3259 u128 128),(R Z6990 u70 70),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z995,Z4336,Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4890 u8 8) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2675 116),(R (R Z6438 u21 21) u85 85),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3514,(R Z7128 u99 99),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z173,Z3792,Z7519,Z173⟩,⟨Z1229,Z4518,Z1229,Z1229⟩,⟨(R u121 Z2096 121),Z5507,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2892 116),Z6773,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4022 u8 8),(R (R (R Z7631 u21 21) u85 85) u128 128),(R u80 Z608 80)⟩,⟨(R u91 Z1393 91),Z4648,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z6024,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),(R Z6898 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4238 u56 56),(R Z7842 u128 128),(R u65 Z859 65)⟩,⟨Z1539,(R Z4803 u8 8),Z1539,Z1539⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6256,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3289 u56 56),(R (R Z7013 u70 70) u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1027,Z4376,Z1027,Z1027⟩,⟨Z1788,Z4934,Z1788,Z1788⟩,⟨(R u116 Z2692 116),(R Z6499 u99 99),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3575,Z7160,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7332,(R u65 Z23 65)⟩,⟨Z1115,Z4420,Z1115,Z1115⟩,⟨(R u101 Z1890 101),Z5037,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2748 u85 85),(R Z6590 u99 99),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z334,Z3858,Z7559,Z334⟩,⟨Z1250,Z4560,Z1250,Z1250⟩,⟨(R Z2193 u44 44),(R Z5649 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2937 121),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 (R u10 Z689 10) 14),Z4062,Z7675,(R u14 (R u10 Z689 10) 14)⟩,⟨(R u91 Z1428 91),Z4690,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R (R Z6066 u70 70) u99 99),Z2367,Z2367⟩,⟨Z3174,(R (R Z6951 u70 70) u104 104),Z3174,Z3174⟩⟩,⟨⟨Z921,Z4278,Z921,Z921⟩,⟨(R u91 Z1584 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2567 u52 52),Z6378,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R Z7361 u128 128),(R u1 Z39 1)⟩,⟨Z1167,(R Z4454 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1939 101),Z5245,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,(R Z6688 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R (R Z7582 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1329,Z4590,Z1329,Z1329⟩,⟨(R u108 Z2258 108),(R Z5849 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2955 57),(R (R Z6848 u99 99) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4100,(R Z7742 u104 104),(R u80 Z758 80)⟩,⟨Z1501,(R Z4720 u56 56),Z1501,Z1501⟩,⟨Z2398,(R Z6096 u70 70),Z2398,Z2398⟩,⟨(R Z3210 u128 128),(R Z6971 u70 70),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u27 Z954 27),Z4310,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u80 Z1640 80),(R Z4874 u8 8),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2594,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2594,Z2594⟩,⟨Z3462,(R (R (R Z7106 u21 21) u85 85) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7495 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z1199,Z4492,Z1199,Z1199⟩,⟨(R (R Z2032 u38 38) u56 56),Z5463,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2840,Z6734,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),(R Z3998 u8 8),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z4622,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2274 108),(R (R Z5978 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6881,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z821 80),Z4210,(R (R Z7786 u99 99) u128 128),(R u80 Z821 80)⟩,⟨(R u14 Z1517 14),(R (R Z4780 u8 8) u56 56),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2433,(R Z6166 u128 128),Z2433,Z2433⟩,⟨Z3267,(R Z6996 u70 70),Z3267,Z3267⟩⟩,⟨⟨Z1006,Z4348,Z1006,Z1006⟩,⟨(R Z1735 u38 38),(R (R Z4894 u8 8) u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2680 116),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3539,Z7134,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z189,Z3811,Z7526,Z189⟩,⟨Z1233,Z4526,Z1233,Z1233⟩,⟨Z2117,(R Z5582 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2916 57),Z6796,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z621 14),(R Z4030 u8 8),Z7640,(R u14 Z621 14)⟩,⟨(R u27 Z1397 27),Z4656,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R Z6038 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3116 57),(R (R (R Z6919 u21 21) u70 70) u85 85),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z884,Z4246,Z884,Z884⟩,⟨(R Z1549 u78 78),(R (R Z4809 u8 8) u56 56),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u57 Z2497 57),Z6276,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3321,(R Z7025 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u116 Z1031 116),Z4384,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1819,(R Z4962 u56 56),Z1819,Z1819⟩,⟨(R u116 Z2696 116),Z6526,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3583,(R Z7171 u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7338,(R u65 Z27 65)⟩,⟨Z1139,Z4428,Z1139,Z1139⟩,⟨(R u101 Z1894 101),Z5049,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6607 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z350,Z3862,(R (R Z7567 u21 21) u85 85),Z350⟩,⟨Z1254,Z4568,Z1254,Z1254⟩,⟨(R u108 Z2200 108),(R Z5747 u56 56),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2943 121),Z6823,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z724,Z4070,Z7691,Z724⟩,⟨Z1470,Z4698,Z1470,Z1470⟩,⟨(R Z2378 u78 78),(R Z6078 u70 70),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3183,(R Z6957 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z929,Z4286,Z929,Z929⟩,⟨(R u91 Z1591 91),(R Z4857 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,Z6395,Z2574,Z2574⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3719,(R (R Z7369 u99 99) u128 128),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1174 u21 21),Z4462,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1961 37),(R Z5309 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,(R Z6717 u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u14 (R u10 Z466 10) 14),Z3891,(R (R (R Z7587 u21 21) u85 85) u128 128),(R u14 (R u10 Z466 10) 14)⟩,⟨(R Z1354 u74 74),Z4598,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2262 108),(R Z5871 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2977 121),(R Z6854 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z764,(R Z4108 u56 56),(R Z7758 u128 128),Z764⟩,⟨Z1505,Z4728,Z1505,Z1505⟩,⟨Z2411,(R (R Z6100 u70 70) u128 128),Z2411,Z2411⟩,⟨Z3221,(R Z6976 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u91 Z971 91),Z4318,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u80 Z1649 80),(R Z4881 u8 8),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2616 u52 52),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3483,Z7112,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3778,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u65 Z126 65)⟩,⟨Z1203,Z4502,Z1203,Z1203⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5472,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2853,(R Z6740 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),(R Z4006 u8 8),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z4630,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2281 37),(R Z5993 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R Z6888 u21 21) u70 70) u85 85),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z4220,(R Z7803 u104 104),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1522,(R Z4787 u8 8),Z1522,Z1522⟩,⟨Z2438,(R (R Z6244 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3274,(R (R (R Z7001 u70 70) u99 99) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R Z1015 u52 52),Z4358,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1760,(R Z4901 u8 8),Z1760,Z1760⟩,⟨(R u116 Z2684 116),Z6456,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3546,(R Z7139 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z193,Z3817,(R Z7533 u99 99),Z193⟩,⟨Z1237,Z4534,Z1237,Z1237⟩,⟨(R u108 Z2144 108),Z5589,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2924 57),Z6801,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4036 u8 8) u56 56),Z7647,(R Z665 u78 78)⟩,⟨(R u27 Z1401 27),Z4662,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R Z6047 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R (R Z6923 u70 70) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z896,Z4254,Z896,Z896⟩,⟨Z1553,(R Z4814 u8 8),Z1553,Z1553⟩,⟨Z2541,(R (R Z6350 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3333,(R (R Z7030 u70 70) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1035 116),Z4394,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z4986,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2700,(R Z6538 u104 104),Z2700,Z2700⟩,⟨Z3595,Z7310,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35115 ok35115)
