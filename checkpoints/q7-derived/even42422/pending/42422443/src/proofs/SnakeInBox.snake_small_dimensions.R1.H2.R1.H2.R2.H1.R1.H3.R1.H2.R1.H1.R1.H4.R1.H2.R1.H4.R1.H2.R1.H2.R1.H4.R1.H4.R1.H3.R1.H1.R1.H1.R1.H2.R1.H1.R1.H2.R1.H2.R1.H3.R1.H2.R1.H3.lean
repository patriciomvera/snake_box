import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s38064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904033) (lf 8707800029585975410702) (lf 57349)) (node (lf 10773348927598900822020) (lf 963877533110681628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 70922862567473) (lf 131951999451166) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143286557491204) (lf 3244331) (lf 9445615759235775758368) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 123158389948512) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 138554572243056) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255434215622) (lf 9932529684) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 5838675991) (lf 3457381) (lf 8707755023276515573828) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 900827140743299136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906966728) (lf 963864888861179934) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 13289021510) (lf 974931) (lf 974931))) (node (node (lf 6375612447) (lf 14228217940) (lf 6375612447) (lf 6375612447)) (node (lf 1548349) (lf 1026943873429831776) (lf 1548349) (lf 1548349)) (node (lf 15101239449) (lf 1144024268058640456) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 9445471630853560107016) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 7231862348601457147924) (lf 1335431)) (node (lf 8412490009117514285188) (lf 878307491057238046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557105825) (lf 14228488276) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490641) (lf 806234502379896840) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 17985404932) (lf 3506487) (lf 7231970443788607258660) (lf 17985404932)) (node (lf 516143) (lf 963865987097739310) (lf 516143) (lf 516143)) (node (lf 1695949) (lf 9371657643955939688476) (lf 1695949) (lf 1695949)) (node (lf 139104396091627) (lf 10737836064) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 31338296188949) (lf 3482023) (lf 8707863110767084290118) (lf 31338296188949)) (node (lf 974871) (lf 1144019867797536832) (lf 974871) (lf 974871)) (node (lf 8043744303020015894674) (lf 9297942731852075089960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 14899142750) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619609750) (lf 17047249022) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557187757) (lf 1080990367493259366) (lf 106115557187757) (lf 106115557187757)) (node (lf 8255168603) (lf 1135043457082949752) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180221) (lf 9445624753240890982408) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 565253) (lf 3244301) (lf 107762072190996) (lf 565253)) (node (lf 15503515783) (lf 107213927809064) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 138550143057966) (lf 680003) (lf 680003)) (node (lf 15504023779) (lf 9127780360) (lf 15504023779) (lf 15504023779))) (node (node (lf 7600842271574514024582) (lf 3162439) (lf 9445669804630327558180) (lf 7600842271574514024582)) (node (lf 11216124835161333678120) (lf 963869285632622644) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1712333) (lf 9371756723147742019612) (lf 1712333) (lf 1712333)) (node (lf 9298226494919463764140) (lf 1112518861339328548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876937) (lf 3375485) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361316282518) (lf 1135017070347386952) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1745045) (lf 9372080988917983051816) (lf 1745045) (lf 1745045)) (node (lf 16980549861) (lf 6936615357632695353352) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756967207516225564) (lf 954846693215076376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 1144050654123114616) (lf 139100905906333) (lf 139100905906333)) (node (lf 16980385997) (lf 9371954891426951331886) (lf 16980385997) (lf 16980385997)) (node (lf 1153061709118619870) (lf 8707529813608332689422) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1543626759) (lf 3195163) (lf 7231862355198526914592) (lf 1543626759)) (node (lf 101716705222821) (lf 1080971124227833896) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172895966150788) (lf 131954281152576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681061) (lf 12013649934) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 99516071190675) (lf 3391829) (lf 129754184122416) (lf 99516071190675)) (node (lf 1080961229026328744) (lf 900822189384204346) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448519) (lf 9371909845535072895004) (lf 14027448519) (lf 14027448519)) (node (lf 8657969201) (lf 891820490371940420) (lf 8657969201) (lf 8657969201))) (node (node (lf 270365) (lf 13087522846) (lf 270365) (lf 270365)) (node (lf 12953526441) (lf 1135023667417153620) (lf 12953526441) (lf 12953526441)) (node (lf 14967038103) (lf 954865387127341114) (lf 14967038103) (lf 14967038103)) (node (lf 1693423836756623476) (lf 8707529810309797806088) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1008911880453062808) (lf 1144021517937393688) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341871) (lf 116558702215196) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701855) (lf 9298167925027583557696) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590897) (lf 96766553096206) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 286727) (lf 141304224751809) (lf 140747018862606) (lf 286727)) (node (lf 99517413499043) (lf 1035935127148740636) (lf 99517413499043) (lf 99517413499043)) (node (lf 96716463925156082222497824) (lf 11544100904) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010214945) (lf 9372081019704308629600) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 92919001325703) (lf 3211569) (lf 9445624766435030515744) (lf 92919001325703)) (node (lf 129754989985965) (lf 131952939196528) (lf 129754989985965) (lf 129754989985965)) (node (lf 13490512069) (lf 8855139800492854706200) (lf 13490512069) (lf 13490512069)) (node (lf 1108012517094375590) (lf 1062947928283119636) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10671562903) (lf 3408231) (lf 8707800059272789360708) (lf 10671562903)) (node (lf 103915996881045) (lf 1008911878976176192) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898670280) (lf 810742502201393192) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007267) (lf 1153030368271532102) (lf 2007267) (lf 2007267))) (node (node (lf 4228112399) (lf 15033524320) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504349) (lf 1080987068958376032) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711950537) (lf 1144031964640034902) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 96766150443016) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597579) (lf 3293443) (lf 90169885884436) (lf 1597579)) (node (lf 1368103) (lf 963857191004717086) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 16107536496) (lf 141300197695665) (lf 141300197695665)) (node (lf 2105569) (lf 891787497708085256) (lf 2105569) (lf 2105569))) (node (node (lf 1171471) (lf 3309885) (lf 7674728330355460833316) (lf 1171471)) (node (lf 105015240155279) (lf 1035935128356700206) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679499) (lf 837764099160358940) (lf 1679499) (lf 1679499)) (node (lf 139104127639725) (lf 1062947929088426016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330428900450345598996) (lf 3506547) (lf 9445795924111591833670) (lf 10330428900450345598996)) (node (lf 1515687) (lf 963880280748900424) (lf 1515687) (lf 1515687)) (node (lf 1531287650685304900) (lf 9298023796645367906344) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131093) (lf 15838576691) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 878288798956634136) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 1135033563021803622) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827035) (lf 7084360467899201519662) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 9445669789237164769288) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 8191246162823429537812) (lf 10000343173)) (node (lf 26940786663433) (lf 837761898996252712) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 109963242962996) (lf 1859779) (lf 1859779)) (node (lf 15772442787) (lf 1153057303420731400) (lf 15772442787) (lf 15772442787))) (node (node (lf 10134659219) (lf 3195211) (lf 7231970450385677025328) (lf 10134659219)) (node (lf 97318524526761) (lf 1026927929504596020) (lf 97318524526761) (lf 97318524526761)) (node (lf 1941709) (lf 9150422815860589019164) (lf 1941709) (lf 1941709)) (node (lf 8523751471) (lf 12013928496) (lf 8523751471) (lf 8523751471))) (node (node (lf 12416458905) (lf 3539325) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 963886881576763476) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 1080959579624177710) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 8190993954647226564616) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910169) (lf 1008913529116033048) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 85772107743256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16980287645) (lf 9298194936729743179822) (lf 16980287645) (lf 16980287645)) (node (lf 1148555360443547838) (lf 7674566188674247294990) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 7305703374689027883040) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 1144021519011135528) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98530627489893313900199942) (lf 126457259802696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 1153057303823384590) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516071190661) (lf 3408215) (lf 107764756545596) (lf 99516071190661)) (node (lf 434227) (lf 963872584167505978) (lf 434227) (lf 434227)) (node (lf 13893165199) (lf 9298167905236374257692) (lf 13893165199) (lf 13893165199)) (node (lf 62129722499121) (lf 999906881429028932) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 499741) (lf 1597612) (lf 499741) (lf 499741)) (node (lf 16711622825) (lf 1008923977362178134) (lf 16711622825) (lf 16711622825)) (node (lf 15101255893) (lf 900825490133680192) (lf 15101255893) (lf 15101255893)) (node (lf 17249018101) (lf 7674566185375712411656) (lf 17249018101) (lf 17249018101))) (node (node (lf 811043) (lf 94568470110236) (lf 811043) (lf 811043)) (node (lf 12953575583) (lf 136349911810076) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664121374) (lf 9372026958916594040896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889525313) (lf 103363622961166) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956250849) (lf 6936696429023057936404) (lf 9518817198302440767492)) (node (lf 99517145063557) (lf 1116999920441557020) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691421873) (lf 123156577386536) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585337444088807456) (lf 9372081028500401651824) (lf 1585337444088807456) (lf 1585337444088807456))) (node (node (lf 110512261243017) (lf 3424565) (lf 9445669802431304302624) (lf 110512261243017)) (node (lf 3288719399) (lf 138550008963196) (lf 3288719399) (lf 3288719399)) (node (lf 14027399365) (lf 8855220865286147522584) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1112492472791433248) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3244397) (lf 9445732872617296904260) (lf 10671546503)) (node (lf 6936804533563976614036) (lf 1035933476740448320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 1008900885806055464) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 13960110160) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326807) (lf 15436636262) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311925) (lf 1135030264486920288) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117015867253227720) (lf 1144037462198173792) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8191147083631627206676) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 1026927928028200990) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 98967723868206) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821409) (lf 936823494652878856) (lf 17248821409) (lf 17248821409))) (node (node (lf 1216014783430770703) (lf 3440961) (lf 7674737337554715590692) (lf 1216014783430770703)) (node (lf 104465417232526) (lf 1144021519413788718) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695883) (lf 1080958479038808092) (lf 1695883) (lf 1695883)) (node (lf 139104396091565) (lf 936847139790258212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84122774184073) (lf 3408249) (lf 140751448047696) (lf 84122774184073)) (node (lf 1466535) (lf 1026930675532202056) (lf 1466535) (lf 1466535)) (node (lf 1531287650685190164) (lf 8486511172588747358248) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8389566517) (lf 17180917811) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 810731505138958360) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 1117024662070427760) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846151899) (lf 9150422825756193669166) (lf 16846151899) (lf 16846151899)) (node (lf 16980549821) (lf 129751499767816) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 8191291198819703324692) (lf 13221666949)) (node (lf 10920724719606218145828) (lf 954855489308098600) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940559313576148996) (lf 105565599039546) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930162520101) (lf 806234502782550030) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 46730922074131) (lf 3342667) (lf 8191237171017337569328) (lf 46730922074131)) (node (lf 132503030849705) (lf 1116991672963498036) (lf 132503030849705) (lf 132503030849705)) (node (lf 663631) (lf 9150485866255372320796) (lf 663631) (lf 663631)) (node (lf 1648379043114500142) (lf 1112496872717058108) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 6107389981) (lf 3441023) (lf 6107389981) (lf 6107389981)) (node (lf 8120705081) (lf 1026937276360065108) (lf 8120705081) (lf 8120705081)) (node (lf 47834326425623) (lf 864790096044884020) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040503) (lf 5903624711100845686792) (lf 1040503) (lf 1040503))) (node (node (lf 123705863938201) (lf 1035935126880305176) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592315) (lf 86871887822876) (lf 4362592315) (lf 4362592315)) (node (lf 1135030266031079580) (lf 9371810782835944980538) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70927023841377) (lf 7305649321597894688782) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 7231970441589584003104) (lf 11208351879)) (node (lf 828759099802173576) (lf 102266125246522) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 1062975421309026468) (lf 806241100255068180) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 114361826410556) (lf 7822122132367603810436)) (node (lf 1482931) (lf 1080971125435793466) (lf 1482931) (lf 1482931)) (node (lf 62127843434569) (lf 9371972895929856196636) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 16577495108) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914654638229) (lf 12080734260) (lf 103914654638229) (lf 103914654638229)) (node (lf 499771) (lf 1035945575126450262) (lf 499771) (lf 499771)) (node (lf 15101255881) (lf 1116998272247857216) (lf 15101255881) (lf 15101255881)) (node (lf 2056315) (lf 9445453616455050592264) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 878297595318222876) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 11544018974) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862815) (lf 8855446071655795523656) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926620958785) (lf 107761669537806) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1335429) (lf 9482770506747171700928) (lf 8191075026037589147668) (lf 1335429)) (node (lf 125906229502117) (lf 756691608145297438) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 12081004596) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321377) (lf 806225706286743560) (lf 15101321377) (lf 15101321377))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 7231916400593078714404) (lf 7379454317793297612932)) (node (lf 3288719375) (lf 878300895061114926) (lf 3288719375) (lf 3288719375)) (node (lf 936859236700815496) (lf 8264852999531353325596) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 200119438671981) (lf 891811143248035872) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 1253401) (lf 3211631) (lf 114362497499206) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1116998270033264704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698586323) (lf 1116987276863143976) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 1062963869255565392) (lf 2056371) (lf 2056371))) (node (node (lf 122606218043535) (lf 16644595832) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658900736126696767516) (lf 1080989267981631588) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1117015867253129368) (lf 1144039661221429348) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419772) (lf 7674737322161552801800) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 103364025614356) (lf 2483101701)) (node (lf 11745419427) (lf 1116999920575774750) (lf 11745419427) (lf 11745419427)) (node (lf 9445602263833815416992) (lf 123156980039726) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 999897532694511624) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 783713206178758790) (lf 3195205) (lf 9445624768634053771300) (lf 783713206178758790)) (node (lf 35737416622121) (lf 900818890849321012) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794187) (lf 6641611578635998052380) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 12013830180) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520954912905) (lf 3506553) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 1080973874818842696) (lf 2023615) (lf 2023615)) (node (lf 14295916741) (lf 9371954888128416448552) (lf 14295916741) (lf 14295916741)) (node (lf 16980582645) (lf 5460875831733246869512) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293661) (lf 864774700667502616) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472861) (lf 1144046255204073539) (lf 139101174472861) (lf 139101174472861)) (node (lf 14698586269) (lf 9298023799943902789678) (lf 14698586269) (lf 14698586269)) (node (lf 8658083935) (lf 6936642382528994508814) (lf 8658083935) (lf 8658083935)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 122055723565076) (lf 1006706695)) (node (lf 10920724719606218129416) (lf 1008898684836642856) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8412670172896167502018) (lf 136351925076026) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604257418382426180) (lf 1112497969141694478) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 46732801187861) (lf 3293521) (lf 108863462883376) (lf 46732801187861)) (node (lf 132504104607917) (lf 1144013270727770164) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302181903) (lf 8855392004271011168284) (lf 5302181903) (lf 5302181903)) (node (lf 8657969261) (lf 12617932860) (lf 8657969261) (lf 8657969261))) (node (node (lf 1270064576834289692) (lf 13087473688) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 12953526453) (lf 1080980471888609364) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248573974) (lf 1135006073687605300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089207) (lf 7305577260705321746440) (lf 2089207) (lf 2089207))) (node (node (lf 1008894837821505688) (lf 1116999920173121560) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228341807) (lf 98966515908636) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 8265042170506912530496) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023808577) (lf 7231916388498450808846) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 8707709967489032486944) (lf 7305658333200028598407)) (node (lf 19998916654) (lf 116559776407636) (lf 19998916654) (lf 19998916654)) (node (lf 8486466154191170060422) (lf 138553498501216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 891811142442729492) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 140750105870396) (lf 7822230220957885309060)) (node (lf 1482805) (lf 1135014320964337722) (lf 1482805) (lf 1482805)) (node (lf 1513271052884099144) (lf 9298275991627431346204) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132506990543024) (lf 936857586157355078) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 103364831715476) (lf 12886040640) (lf 103364831715476) (lf 103364831715476)) (node (lf 1126004373065261234) (lf 1135024763170685014) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14430052505) (lf 1008916279237279816) (lf 14430052505) (lf 14430052505)) (node (lf 8523833435) (lf 7305649318299359805448) (lf 8523833435) (lf 8523833435))) (node (node (lf 55528894308389) (lf 900805696709787676) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588751483038) (lf 109961766567966) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161194654) (lf 9372026969911710318676) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002337) (lf 108861181181966) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 286725) (lf 141304358904001) (lf 9445669792535699652622) (lf 286725)) (node (lf 10773348927599102173188) (lf 1008892087766876188) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 70922862567457) (lf 136350046027806) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010329681) (lf 9372026976508780085344) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 9740205152082650513412) (lf 3309867) (lf 7674737335355692335136) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 125355869429860) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 139654083887216) (lf 44535120453641) (lf 44535120453641)) (node (lf 135255434215590) (lf 12013699092) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 5838725143) (lf 3506533) (lf 9445624786226239815748) (lf 5838725143)) (node (lf 93091568007182266614972436) (lf 954868683447631936) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008921229322191048) (lf 1008900885134966814) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 13288529990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636831121423) (lf 14228676692) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026805) (lf 1035951068926492768) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711852233) (lf 1117009267364134996) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 7231916385199915925512) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3162371) (lf 7305649324896429572116) (lf 1597575)) (node (lf 8412526037914533249156) (lf 900806796221415454) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 14362706006) (lf 141300197728433) (lf 141300197728433)) (node (lf 123710025113761) (lf 846775145363636232) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2195460) (lf 3522871) (lf 103365099356196) (lf 2195460)) (node (lf 385039) (lf 963877534318641198) (lf 385039) (lf 385039)) (node (lf 1679555) (lf 774711505353768988) (lf 1679555) (lf 1679555)) (node (lf 132507057873069) (lf 12013797408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759285257) (lf 3359091) (lf 9445732873716808532038) (lf 31337759285257)) (node (lf 93696104730989123072213014) (lf 1144021520621748288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1744981) (lf 9371729708147047514152) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 16577708126) (lf 2007157) (lf 2007157))) (node (node (lf 999903581619609742) (lf 702645114081869848) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115557187741) (lf 1117019160754192486) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 1144050656337707128) (lf 778331) (lf 778331)) (node (lf 16980598973) (lf 8191291192222633558024) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2483200005) (lf 3260685) (lf 8707745989688981749780) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 878297596123529256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 139649654702126) (lf 1614019) (lf 1614019)) (node (lf 15772459235) (lf 16577003528) (lf 15772459235) (lf 15772459235))) (node (node (lf 1204243) (lf 3211591) (lf 122056797306916) (lf 1204243)) (node (lf 1369155862660497448) (lf 1008905281906409524) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 15906513101) (lf 7379535384781250838556) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007367613317292) (lf 891811144321777712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416393365) (lf 3391869) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1144024265844047944) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 864786797510000686) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 7231763262812585050120) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357631641) (lf 954870333587488792) (lf 88521357631641) (lf 88521357631641)) (node (lf 7084401006900703232156) (lf 1144050657881211000) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101173917) (lf 9150611976940543574062) (lf 15101173917) (lf 15101173917)) (node (lf 1153061709118619838) (lf 9445399576558056931342) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 2617368583) (lf 3277083) (lf 7674584212968361459744) (lf 2617368583)) (node (lf 97318121808009) (lf 1116999921246863400) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 9530433550) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 99516339626131) (lf 3490133) (lf 140749300564016) (lf 99516339626131)) (node (lf 1080969475564880044) (lf 900827140340645946) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14966989007) (lf 8412724189696705167388) (lf 14966989007) (lf 14966989007)) (node (lf 7583965233) (lf 1112497972765573188) (lf 7583965233) (lf 7583965233))) (node (node (lf 4093911069) (lf 11275427880) (lf 4093911069) (lf 4093911069)) (node (lf 12953526425) (lf 1144030862913814612) (lf 12953526425) (lf 12953526425)) (node (lf 14430036119) (lf 1026922981165400122) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 6051252706886319079432) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1335331) (lf 711654512359882780) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 123155772080156) (lf 8523341855) (lf 8523341855)) (node (lf 69825364451359) (lf 9371954901322555981888) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590881) (lf 8707655914397899292686) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 548871) (lf 141304224686305) (lf 9445795893325266255886) (lf 548871)) (node (lf 125906229436579) (lf 1080949681804935196) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 95668786282536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1585320401457250336) (lf 9372026978707803340900) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 110511187370119) (lf 3309873) (lf 8191291205416773091360) (lf 110511187370119)) (node (lf 129754989961380) (lf 131954482970736) (lf 129754989961380) (lf 129754989961380)) (node (lf 14027399367) (lf 900814493675225112) (lf 14027399367) (lf 14027399367)) (node (lf 15906726115) (lf 1112518860265586708) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3457383) (lf 9445669822222513602628) (lf 14429659287)) (node (lf 134702859460773) (lf 1008913531800387648) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080987069898653896) (lf 837764099965665320) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007251) (lf 1153057307581481030) (lf 2007251) (lf 2007251))) (node (node (lf 6375596047) (lf 15033983072) (lf 6375596047) (lf 6375596047)) (node (lf 68723570860085) (lf 1117015862219309152) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101141145) (lf 1026943871886327904) (lf 15101141145) (lf 15101141145)) (node (lf 16846250171) (lf 7305757404690416893960) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3318163) (lf 9445471637450629873684) (lf 1335443)) (node (lf 3154452519) (lf 1008893187278503966) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 16644407416) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843361) (lf 891811141637423112) (lf 1843361) (lf 1843361))) (node (node (lf 1215997190170861574) (lf 3350935) (lf 8191237164420267802660) (lf 1215997190170861574)) (node (lf 855780697969049742) (lf 1080971124630487086) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695939) (lf 864785696924631068) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 1153057305031344160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330428896601853558792) (lf 3539315) (lf 122059750096976) (lf 10330428896601853558792)) (node (lf 1515671) (lf 963880284506996808) (lf 1515671) (lf 1515671)) (node (lf 1531270608053633044) (lf 9371810772940340330536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121131061) (lf 15839158380) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022470681) (lf 878294296514854936) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021037) (lf 1144040758518464614) (lf 139100906021037) (lf 139100906021037)) (node (lf 1794259) (lf 9150395804158429397038) (lf 1794259) (lf 1794259)) (node (lf 17249050813) (lf 122054918258696) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 108861583835156) (lf 11074084997)) (node (lf 26940786647049) (lf 864783496760524840) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 125356405981236) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 806225706689396750) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161191059) (lf 3244363) (lf 103365904662576) (lf 14161191059)) (node (lf 106114751783085) (lf 1035926879670681652) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 9371783744745506291740) (lf 1695823) (lf 1695823)) (node (lf 8523669551) (lf 16577331248) (lf 8523669551) (lf 8523669551))) (node (node (lf 12416393353) (lf 3359103) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 1008922874092453972) (lf 8120639541) (lf 8120639541)) (node (lf 14295802005) (lf 1116988376643207214) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 78074452492296) (lf 16443416757) (lf 16443416757))) (node (node (lf 123705863954585) (lf 1026904287253135384) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298010295745849426076) (lf 92369177608216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135030266031145164) (lf 9298239972726016966702) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 2105473) (lf 87970459942926) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3277089) (lf 7674638256163890004000) (lf 11208302727)) (node (lf 828759099802173604) (lf 107214062059566) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217785703672605851654) (lf 131954818023496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705543946405) (lf 806232304161914900) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136316053) (lf 3490135) (lf 7674737350748855124028) (lf 117110136316053)) (node (lf 483379) (lf 1008908580441292858) (lf 483379) (lf 483379)) (node (lf 14966972559) (lf 9371954881531346681884) (lf 14966972559) (lf 14966972559)) (node (lf 70926083956785) (lf 999906877402497092) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 2214830101) (lf 11678081070) (lf 2214830101) (lf 2214830101)) (node (lf 16711622809) (lf 1026938372113596502) (lf 16711622809) (lf 16711622809)) (node (lf 14430150857) (lf 1008911881190768704) (lf 14430150857) (lf 14430150857)) (node (lf 16712114361) (lf 8191075019440519381000) (lf 16712114361) (lf 16712114361))) (node (node (lf 11208532131) (lf 94568469520412) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 138548935098396) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424395685918) (lf 9298276011418640646208) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889394241) (lf 7305793436785970806798) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1106053) (lf 141303956250817) (lf 7231844334202947633172) (lf 1106053)) (node (lf 125906229469349) (lf 1134992877333479452) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421857) (lf 125355600674856) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843423) (lf 9372081032898448162936) (lf 1843423) (lf 1843423))) (node (node (lf 756688309476966532) (lf 3473717) (lf 122056528871456) (lf 756688309476966532)) (node (lf 4228259887) (lf 138551552737404) (lf 4228259887) (lf 4228259887)) (node (lf 114912455598217) (lf 9372026936926361485336) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930661) (lf 882793492458659872) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3309933) (lf 129755526299716) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 1035935129564659776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 1026915284315570216) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 13959618640) (lf 2023603) (lf 2023603))) (node (node (lf 105014166282383) (lf 16107266160) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311901) (lf 1144037459983581280) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008923978503880856) (lf 1035953270164340836) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889607277) (lf 8191237149027105013768) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1089541) (lf 3547567) (lf 96766955749396) (lf 1089541)) (node (lf 11745435815) (lf 1035914785042776094) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 102266258800686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17248821457) (lf 936847137911209992) (lf 17248821457) (lf 17248821457))) (node (node (lf 9961593105864873598982) (lf 3522881) (lf 8191246171619522560036) (lf 9961593105864873598982)) (node (lf 855780697969049742) (lf 878304193998700596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794243) (lf 1116987276057837596) (lf 1794243) (lf 1794243)) (node (lf 132507057627309) (lf 999897534573559844) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 88520954929289) (lf 3424633) (lf 129757271130206) (lf 88520954929289)) (node (lf 1466519) (lf 1026930679290298440) (lf 1466519) (lf 1466519)) (node (lf 1745107) (lf 8855446054063609479208) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 17181335680) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293663) (lf 878300893584719896) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 1135039056821846128) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980386011) (lf 9297996778346138517550) (lf 16980386011) (lf 16980386011)) (node (lf 16980484285) (lf 140746616209416) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 114359142055956) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 954870334661230632) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 11953940565910645915652) (lf 109963645616186) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 64328745918533) (lf 846775145766289422) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 29139004497941) (lf 3178833) (lf 107763951239216) (lf 29139004497941)) (node (lf 132504104607919) (lf 1116999922052169780) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465167) (lf 9371846795140289593372) (lf 5436465167) (lf 5436465167)) (node (lf 1648386740366983214) (lf 891816092325429308) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 6107389971) (lf 3506559) (lf 6107389971) (lf 6107389971)) (node (lf 3825541145) (lf 1035944471856726100) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672326) (lf 900818893063913524) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974951) (lf 6051198663690790535176) (lf 974951) (lf 974951))) (node (node (lf 123708011454621) (lf 1080947482781679640) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 92369446043676) (lf 4362592303) (lf 4362592303)) (node (lf 1135026967093543068) (lf 8855337977568157040698) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70927023841345) (lf 7674584203072756809742) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 7305757417884556427296) (lf 13355835527)) (node (lf 828759099802157192) (lf 105564660129856) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8486466157489772093634) (lf 139652339056726) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1099004218327990436) (lf 846775146168942612) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7822230220957885309074) (lf 3375457) (lf 122058407919676) (lf 7822230220957885309074)) (node (lf 1532083) (lf 1116994971498381370) (lf 1532083) (lf 1532083)) (node (lf 62128917192777) (lf 9150666010240467468316) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 1062957276212330564) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805813397) (lf 13087703092) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 1080981567642140758) (lf 516155) (lf 516155)) (node (lf 16711950551) (lf 1135012670757371968) (lf 16711950551) (lf 16711950551)) (node (lf 8523849851) (lf 6493992579054663139336) (lf 8523849851) (lf 8523849851))) (node (node (lf 29139809902627) (lf 837755301926486044) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819226783) (lf 98966650126366) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 9298167929425630068808) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926084087873) (lf 8707745986390446866446) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1597573) (lf 9482770506747171569856) (lf 87970862596116) (lf 1597573)) (node (lf 125906229436549) (lf 810734803673841694) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 12483657786) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321425) (lf 1112470480947937288) (lf 15101321425) (lf 15101321425))) (node (node (lf 900812294652502150) (lf 3408183) (lf 7674638258362913259556) (lf 900812294652502150)) (node (lf 3154436111) (lf 878304193596047406) (lf 3154436111) (lf 3154436111)) (node (lf 745551) (lf 8412426952121298173980) (lf 745551) (lf 745551)) (node (lf 200119438647396) (lf 1112497970349654048) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 13745439023113) (lf 3285391) (lf 8707800060372300988486) (lf 13745439023113)) (node (lf 466983) (lf 1116999922857476160) (lf 466983) (lf 466983)) (node (lf 14295916691) (lf 1144008874627416104) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 1153057308252569680) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592719) (lf 16912572540) (lf 122608365592719) (lf 122608365592719)) (node (lf 11658900734477227950108) (lf 1117018065000661092) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1117015867118911640) (lf 1117024660526923888) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 14020102025499227619388) (lf 8191246156226359771144) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 15503515811) (lf 1144001176099864606) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 125356003328046) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1112511162878771208) (lf 1859683) (lf 1859683))) (node (node (lf 927828394254614662) (lf 3227973) (lf 8191291207615796346916) (lf 927828394254614662)) (node (lf 62125695688745) (lf 900827139937992756) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925259) (lf 7084333436405832597532) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 11006828580) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715631349909) (lf 3539321) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 1117002668079775816) (lf 1368215) (lf 1368215)) (node (lf 14295916693) (lf 9372026945722454507560) (lf 14295916693) (lf 14295916693)) (node (lf 16712114405) (lf 5903597689503081414664) (lf 16712114405) (lf 16712114405))) (node (node (lf 53330676293657) (lf 878307490654584856) (lf 53330676293657) (lf 53330676293657)) (node (lf 103915996946589) (lf 1144046259834699888) (lf 103915996946589) (lf 103915996946589)) (node (lf 16980336797) (lf 8412616113201252728878) (lf 16980336797) (lf 16980336797)) (node (lf 115457138711704186634616894) (lf 7231790287708884205582) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 8707863083279293595668) (lf 1543577607)) (node (lf 97318121824421) (lf 1008913530189774888) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 138550948364346) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426148) (lf 936847138313863182) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 83417800140907063963435012) (lf 3342673) (lf 8191291214212866113584) (lf 83417800140907063963435012)) (node (lf 132504104607913) (lf 1144021519816441908) (lf 132504104607913) (lf 132504104607913)) (node (lf 778319) (lf 9150539909450900865052) (lf 778319) (lf 778319)) (node (lf 7584194641) (lf 12617441340) (lf 7584194641) (lf 7584194641))) (node (node (lf 1270064576834273298) (lf 10470121500) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 12416622761) (lf 1117009265149542484) (lf 12416622761) (lf 12416622761)) (node (lf 14967038163) (lf 1144013272942362676) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 7674512142180183867400) (lf 2023655) (lf 2023655))) (node (node (lf 8265006124671624773784) (lf 1134990678310223896) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341791) (lf 102265050841116) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701915) (lf 8855337980866691924032) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023743073) (lf 7305703364793423233038) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1122313) (lf 3506473) (lf 7674728328156437577760) (lf 1122313)) (node (lf 19998916642) (lf 116561320181844) (lf 19998916642) (lf 19998916642)) (node (lf 8486466157489704943750) (lf 139653010145376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913024071) (lf 936847138716516372) (lf 6913024071) (lf 6913024071))) (node (node (lf 1237015) (lf 3539297) (lf 7674737355146901635140) (lf 1237015)) (node (lf 31339638464533) (lf 1144016569262653498) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271053890756686) (lf 9372062967922403770396) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663295664) (lf 1112503470458011718) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 1135024766928781398) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711868569) (lf 1035937877001551944) (lf 16711868569) (lf 16711868569)) (node (lf 8523833403) (lf 7674584199774221926408) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773132748219717271556) (lf 954848892238331932) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1581121) (lf 117658348077086) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 9372026971011221946454) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002305) (lf 8707754993589701623822) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 548869) (lf 141304358772929) (lf 122055320911886) (lf 548869)) (node (lf 99517145063587) (lf 1026906486276390940) (lf 99517145063587) (lf 99517145063587)) (node (lf 35737953509409) (lf 138549069316126) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332689952801) (lf 9298276029010826690656) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9740205152083657170950) (lf 3326251) (lf 108862389141536) (lf 9740205152083657170950)) (node (lf 103365905588388) (lf 125357413204068) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535120437257) (lf 138555109113976) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 9933086740) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 84023517438318590189256710) (lf 3539301) (lf 8191291225207982391364) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 954870336271843392) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823360118984) (lf 1144008873956327454) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023669) (lf 16577511494) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165839) (lf 14362435670) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 1035951072684589152) (lf 35738222026781) (lf 35738222026781)) (node (lf 14295834777) (lf 1144030865128407124) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 7674638242969750470664) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1204363) (lf 3227907) (lf 7674584206371291693076) (lf 1204363)) (node (lf 8412526040113556504708) (lf 954849991749959710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 15033794656) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345490593) (lf 1112492471180820488) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 2195484) (lf 3178813) (lf 8707709969688055742500) (lf 2195484)) (node (lf 3154436111) (lf 1008901983371526190) (lf 3154436111) (lf 3154436111)) (node (lf 1794253) (lf 783720903631814684) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 10738393120) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 31338296188937) (lf 3391859) (lf 129755660517446) (lf 31338296188937)) (node (lf 1515699) (lf 954873081494143048) (lf 1515699) (lf 1515699)) (node (lf 46734814781461) (lf 8265006128515753967656) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 1062971569863491678) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843072142) (lf 878287699444989976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472891) (lf 1117019164512288870) (lf 139101174472891) (lf 139101174472891)) (node (lf 745555) (lf 1144052855360962684) (lf 745555) (lf 745555)) (node (lf 17249050869) (lf 114358336749576) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630683653) (lf 3293453) (lf 9445615752638705991700) (lf 4630683653)) (node (lf 1384489) (lf 810740301231980584) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 102266661453876) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 1062947927477813256) (lf 15772475619) (lf 15772475619))) (node (node (lf 172051) (lf 3227975) (lf 129753378816036) (lf 172051)) (node (lf 1369155863667154990) (lf 1008913530995081268) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1679557) (lf 8264979100320919928860) (lf 1679557) (lf 1679557)) (node (lf 8523751527) (lf 1112503468981616688) (lf 8523751527) (lf 8523751527))) (node (node (lf 101715631349897) (lf 3416479) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 1144024269602144328) (lf 4362543157) (lf 4362543157)) (node (lf 14295802005) (lf 900815594529030190) (lf 14295802005) (lf 14295802005)) (node (lf 16980549813) (lf 7305550239107557474312) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677910173) (lf 963853892469833752) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697964) (lf 1144052853146370172) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16980385949) (lf 9371972905825460846638) (lf 16980385949) (lf 16980385949)) (node (lf 9445881521099733975230) (lf 7231844330904412749838) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3326235) (lf 90170691190816) (lf 4764852231)) (node (lf 101716168319113) (lf 1135014319756378152) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630687899719) (lf 138551351017536) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081079493) (lf 16577052686) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 99516339658901) (lf 3539285) (lf 7305793462074738245692) (lf 99516339658901)) (node (lf 1080969475564880040) (lf 954865384912748602) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14027448463) (lf 8855446047466539712540) (lf 14027448463) (lf 14027448463)) (node (lf 70926084186193) (lf 936856486645727300) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 237589) (lf 13087604776) (lf 237589) (lf 237589)) (node (lf 16711688377) (lf 1144030866671910996) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631495) (lf 1080966176693944378) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264583224) (lf 6936696422425988169736) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 303139) (lf 756690508633669660) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 125354795368476) (lf 12953575611) (lf 12953575611)) (node (lf 69825364418591) (lf 9150666030031676768320) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590849) (lf 7231970431693979353102) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286739) (lf 141304224686273) (lf 6051252713483388846100) (lf 286739)) (node (lf 99517413531813) (lf 1080971123422527516) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288176160) (lf 105564391079976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1585337444088922144) (lf 9298276037806919712880) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 110512261111943) (lf 3375413) (lf 114359947362336) (lf 110512261111943)) (node (lf 1062952877965025444) (lf 136350985707640) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455614601) (lf 1080958478770372632) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 1112479278651703328) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3178861) (lf 122058944790596) (lf 10671546515)) (node (lf 134702859460757) (lf 1026926277485690944) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 900814494748966952) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1112511167710609488) (lf 2007219) (lf 2007219))) (node (node (lf 52228882882575) (lf 15301959780) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860061) (lf 1117015865977405536) (lf 68723570860061) (lf 68723570860061)) (node (lf 16711950489) (lf 1080987067414872160) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 103363220307976) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7231916391796985692180) (lf 1597587)) (node (lf 6912548903) (lf 1008913529518686238) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 16912842876) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821457) (lf 891787500996575240) (lf 17248821457) (lf 17248821457))) (node (node (lf 1216014782356905990) (lf 3375425) (lf 107763145932836) (lf 1216014782356905990)) (node (lf 104465417232550) (lf 1116999921649516590) (lf 104465417232550) (lf 104465417232550)) (node (lf 1794255) (lf 900814493943660572) (lf 1794255) (lf 1794255)) (node (lf 132507057823917) (lf 882803944261713956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 8707863116264642429008) (lf 10330428900450345598984)) (node (lf 2023609) (lf 1008916277022687304) (lf 2023609) (lf 2023609)) (node (lf 1531287650685304852) (lf 9371900844932887904296) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389566565) (lf 15838666860) (lf 8389566565) (lf 8389566565))) (node (node (lf 35736342749213) (lf 94568201674776) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021021) (lf 1144040762276560998) (lf 139100906021021) (lf 139100906021021)) (node (lf 2056411) (lf 9297969756748374245422) (lf 2056411) (lf 2056411)) (node (lf 16980549869) (lf 8707863076682223829000) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 8707754996888236507156) (lf 13221568645)) (node (lf 31338833158153) (lf 878307491728326696) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 131953475846196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 806232303759261710) (lf 1876069) (lf 1876069))) (node (node (lf 945853788350218387) (lf 3260747) (lf 7305793455477668479024) (lf 945853788350218387)) (node (lf 132503030849709) (lf 1080962875944468532) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465223) (lf 8265006121918684200988) (lf 5436465223) (lf 5436465223)) (node (lf 1648386740367179854) (lf 1153019922709741616) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 1008922877850550356) (lf 4362543145) (lf 4362543145)) (node (lf 16443416725) (lf 1144009974407479342) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040562678857908) (lf 8707502788712033533960) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123708011454623) (lf 1026927927625547800) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 109961363914776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1008926177527169180) (lf 9298276001523035996206) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70927023841401) (lf 6493992582353198022670) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355786375) (lf 3326241) (lf 96767761055776) (lf 13355786375)) (node (lf 792726454291169416) (lf 98967590363188) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98531217821735768159698950) (lf 138551887888456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260036) (lf 1112477078823108628) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 117110136348821) (lf 3162463) (lf 108864268189756) (lf 117110136348821)) (node (lf 417827) (lf 1008913531397734458) (lf 417827) (lf 417827)) (node (lf 999913480378695822) (lf 8855464061865049227292) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 141303419347153) (lf 1112511166905303108) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4093911069) (lf 11677491246) (lf 4093911069) (lf 4093911069)) (node (lf 1531963) (lf 1026938375871692886) (lf 1531963) (lf 1531963)) (node (lf 16711868629) (lf 1026926279700283456) (lf 16711868629) (lf 16711868629)) (node (lf 17249018041) (lf 87970057289736) (lf 17249018041) (lf 17249018041))) (node (node (lf 15235063971) (lf 107213927710748) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 139648446742556) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862871) (lf 9372062987713613070400) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926621089889) (lf 7674728318260832927758) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1138821) (lf 141303419248833) (lf 7305631310497920057364) (lf 1138821)) (node (lf 125905424130181) (lf 1135014318951071772) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744829) (lf 131952670539816) (lf 141300197744829) (lf 141300197744829)) (node (lf 15101321425) (lf 806222407751811080) (lf 15101321425) (lf 15101321425))) (node (node (lf 900803497552822404) (lf 3506485) (lf 129753110380576) (lf 900803497552822404)) (node (lf 3288719375) (lf 139649520590974) (lf 3288719375) (lf 3288719375)) (node (lf 13490495625) (lf 6862900449926877265948) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441600868452) (lf 882803943993278496) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 14429642887) (lf 3342701) (lf 140750642741316) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 1080969473014235200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102157552558725185994768402) (lf 1035922483570327592) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056419) (lf 16577593424) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326799) (lf 16107724912) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810909) (lf 1144037463741677664) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117015867253227672) (lf 1080989266438127716) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68727732019261) (lf 107761266884616) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 73733) (lf 3383707) (lf 7231970434992514236436) (lf 73733)) (node (lf 11342766215) (lf 1080971123556745246) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 105564793733166) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101206689) (lf 936823497270362120) (lf 15101206689) (lf 15101206689))) (node (node (lf 96217938911367) (lf 3547567) (lf 108862657576996) (lf 96217938911367)) (node (lf 104465350049934) (lf 864790093830291508) (lf 104465350049934) (lf 104465350049934)) (node (lf 1925315) (lf 1135001674567352348) (lf 1925315) (lf 1925315)) (node (lf 139104127590605) (lf 1112511164757819428) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805780631) (lf 3449251) (lf 140752387571806) (lf 10805780631)) (node (lf 1564839) (lf 1035937874786959432) (lf 1564839) (lf 1564839)) (node (lf 14295916741) (lf 9150593959243499175976) (lf 14295916741) (lf 14295916741)) (node (lf 7852564533) (lf 17180917879) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342732825) (lf 837753102903230488) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 1135039060579942512) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101288605) (lf 8412580084404233699374) (lf 15101288605) (lf 15101288605)) (node (lf 9445872513900345131196) (lf 9445795890026731372552) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 882795696851320965) (lf 3277079) (lf 8707800032884510294036) (lf 882795696851320965)) (node (lf 10920724715757726105608) (lf 963862688562855976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 112713432342661) (lf 123157785346106) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930162274341) (lf 882803942785318926) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 46731190542357) (lf 3211601) (lf 8707746005082144538672) (lf 46731190542357)) (node (lf 106114751766697) (lf 1135006071473012788) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989319) (lf 8265096193911231774748) (lf 6375989319) (lf 6375989319)) (node (lf 13503584177087937364014) (lf 999902483382517820) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 1270046982769180690) (lf 11543863363) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 8120639529) (lf 1035944475614822484) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856248672278) (lf 1008905284121002036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 6936642379230459625480) (lf 974935) (lf 974935))) (node (node (lf 123708011454617) (lf 1080971123154092056) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 11544002588) (lf 4362592287) (lf 4362592287)) (node (lf 1135030265628426396) (lf 8855446063959214129210) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70927023808625) (lf 8191093037137563779086) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13355901063) (lf 3408169) (lf 8191201133424225517600) (lf 13355901063)) (node (lf 163831125229602) (lf 107215270019136) (lf 163831125229602) (lf 163831125229602)) (node (lf 7896134315035445444742) (lf 131956428636256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 882803943187972116) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230218758660702340) (lf 3440993) (lf 8707863105269526151228) (lf 7822230218758660702340)) (node (lf 1466531) (lf 1116999922454822970) (lf 1466531) (lf 1466531)) (node (lf 12396716473473078771784) (lf 9298239962830412316700) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140753663525072) (lf 1153057307447263300) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 12684894365) (lf 12483387450) (lf 12684894365) (lf 12684894365)) (node (lf 1007675) (lf 1080981571400237142) (lf 1007675) (lf 1007675)) (node (lf 15101255833) (lf 1144019870012129344) (lf 15101255833) (lf 15101255833)) (node (lf 8389615707) (lf 6936714436824497684488) (lf 8389615707) (lf 8389615707))) (node (node (lf 55528088969251) (lf 864776899690758172) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325167) (lf 102265185058846) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 9298239987019668127816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304359002361) (lf 9445615749340171108366) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138823) (lf 9482770506746634698944) (lf 8707583860102396117012) (lf 1138823)) (node (lf 6641602578041397330052) (lf 878300893987373086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171377) (lf 12886310976) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821471) (lf 720650710592782344) (lf 17248821471) (lf 17248821471))) (node (node (lf 900812294652502148) (lf 3424567) (lf 96768029491236) (lf 900812294652502148)) (node (lf 385063) (lf 878307492130979886) (lf 385063) (lf 385063)) (node (lf 745539) (lf 9150296715071022415900) (lf 745539) (lf 745539)) (node (lf 1639378441600868452) (lf 936847139521822752) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 18143619768329) (lf 3309935) (lf 9445669823322025230406) (lf 18143619768329)) (node (lf 466967) (lf 1135012668542779456) (lf 466967) (lf 466967)) (node (lf 14698602707) (lf 6641611585233067819048) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 14898937907) (lf 1859763) (lf 1859763))) (node (node (lf 855771900802154638) (lf 16913031292) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11658900736126696718364) (lf 1135032463510175844) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1794139) (lf 1135039059036438640) (lf 1794139) (lf 1794139)) (node (lf 17249050875) (lf 108860778528776) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 172037) (lf 3178765) (lf 7674728321559367811092) (lf 172037)) (node (lf 11745419399) (lf 1144021518340046878) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 131953073193006) (lf 565315) (lf 565315)) (node (lf 6913040483) (lf 9127223304) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837190347636870) (lf 3293509) (lf 114360215797796) (lf 927837190347636870)) (node (lf 62126769446959) (lf 954862086377865268) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058124478226382986) (lf 8855220867485170778140) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 16577232932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805780629) (lf 3187075) (lf 10805780629) (lf 10805780629)) (node (lf 2023591) (lf 1117002671837872200) (lf 2023591) (lf 2023591)) (node (lf 1745093) (lf 9298275998224501112872) (lf 1745093) (lf 1745093)) (node (lf 16712114389) (lf 6051171642093026263048) (lf 16712114389) (lf 16712114389))) (node (node (lf 10625612834976808796184) (lf 900803497686532120) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971885) (lf 1135043454868357240) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980386005) (lf 8486511175887282241582) (lf 16980386005) (lf 16980386005)) (node (lf 141304358985951) (lf 7674512145478718750734) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 129752305074196) (lf 2617319431)) (node (lf 92919941079177) (lf 1026927928699289640) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604253569890156580) (lf 999897533097164814) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 83418980732527781374738436) (lf 3227987) (lf 114361021104176) (lf 83418980732527781374738436)) (node (lf 864788446912544936) (lf 864793392365174842) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6375989263) (lf 8265105201110486532124) (lf 6375989263) (lf 6375989263)) (node (lf 7584194609) (lf 16577429564) (lf 7584194609) (lf 7584194609))) (node (node (lf 1286173) (lf 13087506460) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1117009268907638868) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 864793394579767354) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 8191020976244990836744) (lf 2023639) (lf 2023639))) (node (node (lf 1008911880453079196) (lf 1135014318682636312) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341883) (lf 105563585773596) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 8855446067257749012544) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743041) (lf 7674638246268285353998) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 8191237162221244547104) (lf 40134926082057)) (node (lf 103915728511141) (lf 117659288035414) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 131956697071716) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1112503467102568468) (lf 6912794663) (lf 6912794663))) (node (node (lf 1677910035) (lf 3375461) (lf 8191246189211708604484) (lf 1677910035)) (node (lf 33538661720085) (lf 1144021520219095098) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513271053890756680) (lf 9372080982320913285148) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1153054011597390000) (lf 999907980940656710) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2214846487) (lf 13422911560) (lf 2214846487) (lf 2214846487)) (node (lf 137451571470514) (lf 1144031962425442390) (lf 137451571470514) (lf 137451571470514)) (node (lf 15101239497) (lf 1080973873275338824) (lf 15101239497) (lf 15101239497)) (node (lf 17114833147) (lf 8191093033839028895752) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348927599102173218) (lf 954870333855924252) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35738356162593) (lf 123155906297886) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918370892693662) (lf 8855473106447699329120) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358969585) (lf 8191291195521168441358) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 155655) (lf 141304224751857) (lf 129751902421006) (lf 155655)) (node (lf 125905424130211) (lf 1035913685531148316) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 139648580960286) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329633) (lf 9372063005305799114848) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 9740205152083657170948) (lf 3178801) (lf 8707755003485306273824) (lf 9740205152083657170948)) (node (lf 129754184655012) (lf 126456924831846) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912455614661) (lf 139654620758136) (lf 114912455614661) (lf 114912455614661)) (node (lf 135255433986214) (lf 16577101844) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 10268893331) (lf 3359079) (lf 114362363281476) (lf 10268893331)) (node (lf 101716973625493) (lf 963875882702389312) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898670284) (lf 783720904437121064) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056437) (lf 1062958375723958342) (lf 2056437) (lf 2056437))) (node (node (lf 2080563215) (lf 14362894422) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311931) (lf 1080987065200279648) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711852185) (lf 1008923975818674262) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 8191147077034557440008) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335435) (lf 3252619) (lf 8191093040436098662420) (lf 1335435)) (node (lf 8412526040113757855876) (lf 954870333990141982) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 15302230116) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843409) (lf 882803942382665736) (lf 1843409) (lf 1843409))) (node (node (lf 17985404932) (lf 3277117) (lf 7305793448880598712356) (lf 17985404932)) (node (lf 97318524477583) (lf 1008913530592428078) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925325) (lf 810742501396086812) (lf 1925325) (lf 1925325)) (node (lf 130307900350637) (lf 16577200160) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10330320810210796666888) (lf 3473779) (lf 140750776959046) (lf 10330320810210796666888)) (node (lf 1564857) (lf 954873085252239432) (lf 1564857) (lf 1564857)) (node (lf 64327135043605) (lf 9150449844055423057960) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131109) (lf 1153057309192093790) (lf 8121131109) (lf 8121131109))) (node (node (lf 999903581552427150) (lf 711652313336627224) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021045) (lf 1135033559263707238) (lf 139100906021045) (lf 139100906021045)) (node (lf 1007707) (lf 6862999539014284247086) (lf 1007707) (lf 1007707)) (node (lf 17249050861) (lf 8707800026287440527368) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4630814725) (lf 3326221) (lf 7674737328758622568468) (lf 4630814725)) (node (lf 26940786663461) (lf 878300894658461736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 105565196386356) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 1153019920025387016) (lf 15504007331) (lf 15504007331))) (node (node (lf 188435) (lf 3162443) (lf 140748495257636) (lf 188435)) (node (lf 1369155863667154984) (lf 1026919680415924276) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15906480325) (lf 8412553052910864777244) (lf 15906480325) (lf 15906480325)) (node (lf 7584145455) (lf 999897535378866224) (lf 7584145455) (lf 7584145455))) (node (node (lf 10805780617) (lf 3441021) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 963886877818667092) (lf 3825639465) (lf 3825639465)) (node (lf 16443416725) (lf 1026916384095633454) (lf 16443416725) (lf 16443416725)) (node (lf 16443547861) (lf 7674485120582419595272) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863954589) (lf 1008889888743620632) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 1144052856904466556) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16980287693) (lf 9150620984139798331438) (lf 16980287693) (lf 16980287693)) (node (lf 1153061708849987774) (lf 7305631307199385174030) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 9597689991) (lf 3178785) (lf 7231916398394055458848) (lf 9597689991)) (node (lf 101716705222793) (lf 1144006673658003496) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768226848834) (lf 139650862661696) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134706081079461) (lf 1153019920428040206) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 117108525703317) (lf 3359063) (lf 8191237177614407335996) (lf 117108525703317)) (node (lf 1080969475564863656) (lf 954870335869190202) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14966972615) (lf 9150593952646429409308) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186161) (lf 999906875724562483) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 4093878293) (lf 1409163) (lf 4093878293) (lf 4093878293)) (node (lf 12416524441) (lf 1008923973604081750) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 1135009372222488634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623416) (lf 7305631303900850290696) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 319523) (lf 878294296783290396) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 131951865233436) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 9298239982621621616704) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889525345) (lf 7305757407988951777294) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 548883) (lf 141304224555201) (lf 6493974571253223391252) (lf 548883)) (node (lf 125905692598437) (lf 1116978478823964700) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268019740704) (lf 109962437656616) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 12987084341976450596896) (lf 9372063014101892137072) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 110512261111941) (lf 3391797) (lf 8707800039481580060704) (lf 110512261111941)) (node (lf 1433647) (lf 136352529481848) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 1144008873553674264) (lf 13490512009) (lf 13490512009)) (node (lf 137454793089250) (lf 1112485875721568288) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 14429642899) (lf 3195245) (lf 8707863109667572662340) (lf 14429642899)) (node (lf 134702322458773) (lf 1026927930309902400) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 954857690277511208) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 13959299123) (lf 2056439) (lf 2056439))) (node (node (lf 88521357582479) (lf 15302418532) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977629) (lf 1135030260728823904) (lf 35738221977629) (lf 35738221977629)) (node (lf 16711753881) (lf 1135030262943416416) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 7305793433487435923464) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597603) (lf 3482023) (lf 7674638249566820237332) (lf 1597603)) (node (lf 6912598055) (lf 1026907585788018718) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 17047060606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101206689) (lf 1112497968739041288) (lf 15101206689) (lf 15101206689))) (node (node (lf 1216014783430647814) (lf 3408193) (lf 8707745998485074772004) (lf 1216014783430647814)) (node (lf 96768768655502) (lf 1135014320159031342) (lf 96768768655502) (lf 96768768655502)) (node (lf 1925327) (lf 954857689472204828) (lf 1925327) (lf 1925327)) (node (lf 139104396091597) (lf 891811143516471332) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330428900450345582600) (lf 3375481) (lf 129756331606096) (lf 10330428900450345582600)) (node (lf 1564851) (lf 1008916280780783688) (lf 1564851) (lf 1564851)) (node (lf 12544308434414017740820) (lf 8855401018067335692328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 16577822828) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749209) (lf 878297595049787416) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 1117024658312331376) (lf 106115557138605) (lf 106115557138605)) (node (lf 14967070931) (lf 7084387489496965791790) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527037) (lf 9445732839631948070920) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 9445624759837960749076) (lf 11074183301)) (node (lf 31339370061833) (lf 900827139132686376) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953868501719538221060) (lf 138550545711156) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930162520133) (lf 1112477078420455438) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1220629) (lf 3293515) (lf 7674728336952530599984) (lf 1220629)) (node (lf 106114751783081) (lf 1080971125033140276) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376005711) (lf 8855337961075482624028) (lf 6376005711) (lf 6376005711)) (node (lf 1648386740367179822) (lf 882808893070671932) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 3959676957) (lf 3408255) (lf 3959676957) (lf 3959676957)) (node (lf 4362543129) (lf 1026937272601968724) (lf 4362543129) (lf 4362543129)) (node (lf 1761367) (lf 837768498280611892) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 9445372551661757775880) (lf 991351) (lf 991351))) (node (node (lf 106113677893785) (lf 1035911486507892760) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 131951596797976) (lf 1564735) (lf 1564735)) (node (lf 1135030266031145116) (lf 9372026952319524274228) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70927023841393) (lf 7231862345302922264590) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 8707655924293503942688) (lf 10134610055)) (node (lf 828755251310133384) (lf 107214464712756) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 139651399532616) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820260004) (lf 806234503185203220) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 8707755018878469062716) (lf 6641530511650192507012)) (node (lf 417811) (lf 1026927929907249210) (lf 417811) (lf 417811)) (node (lf 1712209) (lf 9150611967044938924060) (lf 1712209) (lf 1712209)) (node (lf 141303419347121) (lf 13154803780) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 4093878293) (lf 13087653934) (lf 4093878293) (lf 4093878293)) (node (lf 4228358203) (lf 1035945571368353878) (lf 4228358203) (lf 4228358203)) (node (lf 14430150809) (lf 1080969475228827712) (lf 14430150809) (lf 14430150809)) (node (lf 1153058410315284664) (lf 8707583853505326350344) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1017911383462019235) (lf 783712106397941788) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325087) (lf 92369580261406) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 9372081002112122585152) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926621089857) (lf 8191237152325639897102) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700960) (lf 7674566191972782178324) (lf 1204357)) (node (lf 99517413499013) (lf 1144000076588236828) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691323553) (lf 11678351406) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821471) (lf 1112467182413004808) (lf 17248821471) (lf 17248821471))) (node (node (lf 900812293645844612) (lf 3522869) (lf 140748226822176) (lf 900812293645844612)) (node (lf 401455) (lf 139651064365182) (lf 401455) (lf 401455)) (node (lf 14027399305) (lf 7895918118056491204636) (lf 14027399305) (lf 14027399305)) (node (lf 200118633341028) (lf 1112496870838009888) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 7895918115861830975622) (lf 3162479) (lf 8191291226307494019142) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 1080971125838446656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 1080958479844114472) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 1062963868517138483) (lf 2056403) (lf 2056403))) (node (node (lf 122608365609119) (lf 16644137080) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658630518499585720348) (lf 1035953271707844708) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1117010369560772760) (lf 1117018063457157220) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889492541) (lf 9445615746041636225032) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 7305757411287486660628) (lf 1409359877)) (node (lf 15503532199) (lf 1116979578335592478) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933327044768) (lf 109962840309806) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821409) (lf 1112503466297262088) (lf 17248821409) (lf 17248821409))) (node (node (lf 113811198828687) (lf 3178821) (lf 8707755005684329529380) (lf 113811198828687)) (node (lf 1450033) (lf 878307492533633076) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 1144008873822109724) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 11006271524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893321) (lf 3473785) (lf 140753327095916) (lf 10268893321)) (node (lf 1564823) (lf 1035937878545055816) (lf 1564823) (lf 1564823)) (node (lf 14295916693) (lf 9298167911833444024360) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 17181892736) (lf 7852433461) (lf 7852433461))) (node (node (lf 53328528777241) (lf 878304192119652376) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 1144046256076603504) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980336853) (lf 8855301942174068244526) (lf 16980336853) (lf 16980336853)) (node (lf 2089087) (lf 5903624714399380570126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3375385) (lf 9445669795834234535956) (lf 1105927)) (node (lf 10920724719606218145800) (lf 963877533915988008) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377215173) (lf 131953878499386) (lf 125908377215173) (lf 125908377215173)) (node (lf 64328208785445) (lf 891811142040076302) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 46732801155093) (lf 3244369) (lf 7674737344151785357360) (lf 46732801155093)) (node (lf 132503030833321) (lf 1135014320561684532) (lf 132503030833321) (lf 132503030833321)) (node (lf 647239) (lf 8412670146501176623132) (lf 647239) (lf 647239)) (node (lf 1974385) (lf 12616958003) (lf 1974385) (lf 1974385))) (node (node (lf 1270064574955225106) (lf 10201686040) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 8120639513) (lf 1080980468130512980) (lf 8120639513) (lf 8120639513)) (node (lf 12618104419007622332438) (lf 1116991675178090548) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 7231790284410349322248) (lf 2040055) (lf 2040055))) (node (node (lf 864779649745649816) (lf 1116976279800709144) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523358271) (lf 95667980976156) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 9372026955618059157562) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 90169483231246) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 103364830920736) (lf 13356032135)) (node (lf 19998818338) (lf 109964250415176) (lf 19998818338) (lf 19998818338)) (node (lf 8486430125394151096454) (lf 136354475212896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820014244) (lf 1112496870032703508) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 129754989428796) (lf 7822230220957683957892)) (node (lf 1466515) (lf 1135009370007896122) (lf 1466515) (lf 1466515)) (node (lf 1513262256791076936) (lf 9372026939125384740892) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140753663525040) (lf 936857579513495603) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12684861589) (lf 13087752250) (lf 12684861589) (lf 12684861589)) (node (lf 104466222637234) (lf 1117010364661170262) (lf 104466222637234) (lf 104466222637234)) (node (lf 16711868617) (lf 954873083708735560) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 7231862342004387381256) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139809902597) (lf 878307490923020316) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325151) (lf 105563719991326) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 9372026963314640552008) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002353) (lf 7674737325460087685134) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 6936714443421567451156) (lf 1204359)) (node (lf 8412526040113757855906) (lf 864777999202385950) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 13423181896) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321377) (lf 806232303356608520) (lf 15101321377) (lf 15101321377))) (node (node (lf 1171595) (lf 3473719) (lf 8707655926492527198244) (lf 1171595)) (node (lf 4228243471) (lf 900815592314437678) (lf 4228243471) (lf 4228243471)) (node (lf 181425459019842) (lf 9297870667660967264284) (lf 181425459019842) (lf 181425459019842)) (node (lf 132507057873125) (lf 1112503467907874848) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 18143619751945) (lf 3342703) (lf 122059079008326) (lf 18143619751945)) (node (lf 516119) (lf 1135014321366990912) (lf 516119) (lf 516119)) (node (lf 14430134419) (lf 9150368779262130241576) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 14899634270) (lf 1728691) (lf 1728691))) (node (node (lf 999887088878010510) (lf 17046790270) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115557187765) (lf 1144039662764933220) (lf 106115557187765) (lf 106115557187765)) (node (lf 6376087635) (lf 1144046258291196016) (lf 6376087635) (lf 6376087635)) (node (lf 16980599021) (lf 8707754990291166740488) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 303109) (lf 3195149) (lf 8191237155624174780436) (lf 303109)) (node (lf 15503581351) (lf 94569275416616) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 136351119769646) (lf 581699) (lf 581699)) (node (lf 6778806307) (lf 12013600776) (lf 6778806307) (lf 6778806307))) (node (node (lf 927837191354310794) (lf 3342661) (lf 8707800041680603316260) (lf 927837191354310794)) (node (lf 62126769446953) (lf 954870335466537012) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432133) (lf 8855247889082935050268) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368015970476) (lf 1062947929356861476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023575) (lf 1135017066589290568) (lf 2023575) (lf 2023575)) (node (lf 2007253) (lf 9372062974519473537064) (lf 2007253) (lf 2007253)) (node (lf 16712114357) (lf 6493893499862860808200) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756950164884652056) (lf 900827138058944536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971869) (lf 1135043458626453624) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101239453) (lf 8855446057362144362542) (lf 15101239453) (lf 15101239453)) (node (lf 141304358756543) (lf 81373390077966) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764803079) (lf 3162395) (lf 140747421515796) (lf 4764803079)) (node (lf 97318121824393) (lf 1035935127954047016) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681093) (lf 9529876494) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 83418980840616371454885892) (lf 3375445) (lf 122057602613296) (lf 83418980840616371454885892)) (node (lf 8855301943827497320616) (lf 878307492936286266) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 647183) (lf 9150548916650155622428) (lf 647183) (lf 647183)) (node (lf 8657969233) (lf 1062952878165819452) (lf 8657969233) (lf 8657969233))) (node (node (lf 2214830101) (lf 10604339230) (lf 2214830101) (lf 2214830101)) (node (lf 16711622837) (lf 1135023663659057236) (lf 16711622837) (lf 16711622837)) (node (lf 14967038151) (lf 900822191598796858) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 81372987424776) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079192) (lf 1143997877564981272) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228243487) (lf 109961632350236) (lf 4228243487) (lf 4228243487)) (node (lf 53332690001951) (lf 9150593972437638709312) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023611969) (lf 8191147080333092323342) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740061028098481635332) (lf 3195179) (lf 107762877497376) (lf 9740061028098481635332)) (node (lf 130304007577765) (lf 123156846174304) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 136355548954736) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 999897533499818004) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 2080579607) (lf 3391845) (lf 108864805060676) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 900825487919087680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 954857689606422558) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 13288128563) (lf 958547) (lf 958547))) (node (node (lf 2214846479) (lf 13423370312) (lf 2214846479) (lf 2214846479)) (node (lf 137451705688242) (lf 1144031966183538774) (lf 137451705688242) (lf 137451705688242)) (node (lf 16711950549) (lf 1117002670294368328) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 90169080578056) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348921001831055364) (lf 963856091493089308) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738221944865) (lf 125354929586206) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371950412022486253726) (lf 9150666047623862812768) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969537) (lf 114358739402766) (lf 141304358969537) (lf 141304358969537)))))))
set_option maxRecDepth 524288 in
private def p38064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e47bf4b3f86520c9c3438b830fd60ac45d34b2d88ca3e72594caff165a1fac3ef8b3f05622d0a592cae91371286e33b854f003a00541b5809906ca258c17c8757004a03d42c98a1b12ad22be4578ac1928a223a50dc0290a9e12c400e847506520c9c1a382e90eaa040450d8b25160601f45118a33025a215c41a889906460f5c1e883d516c62b9451285f1154b1e243e24a3386560c9c04f81a9035e06745124a23845a1a1c5a94a1b81ae472c4be49c5906a226419146778eae258c012801d002a2a943b7836b06be19dc2bf85730b1203d45a38ac1138a2ca404c8b348cef1d5c552876f06ca0c9c33b8577146519de3ab8aa50ede19dc1b58365064e258c00e80150132286c2b68a3290ef22c449a887694371d5c3b7835f06d6009400a80f514362b0c5a589c7166a2cb250dc7570ede0dac2c9835f06ca0cac193809f239e288c55a89b10fbe03fc56c91b51435288e00a80250eae1dbc1af836b01ea0d945118b0313722bfc59ac0d72395288e00a80250eae1dbc1af836b01ea0cac193809f0fbe2cd407f8a23144a46d45b14907929a241a511c0ff01ae288c8e58b4294471df43e285f32396288a8e7c4b90952172a8e6cb5f0fd62c0a5b3cad50fd62ad2552c4b909521ce439e873f154a2d9c5604aa58e7a1ce425c84a9154a2d9e2b985ca938327045a78b2503f201f47bf4aa58e7a1ce44b184b90952172c39d8b6b03f21cf45a380270e7e00541118025003a16342c480f5138a026459480d700fa3d4a33bc757064e0d9433b856d0afe28ce5838b670fd61f7c5bc82b116f919de5198365064e1d5c33b8b47160615cc5a587eb0fbe2d7c1588b6294670d7c1b283270eae2ad4560857315861fac3ef8ad5139f0ac456c4677804a00541af836b01ea19dc59a80d71d0919de1b28329064e258c04f89cf160e28cc33b822b056a2a824e7c963166a035c012801506be0dac07a8365003a15dc04c91cd12c6273c1948757154a2dbe38a868295c31fac3ef8afb0f062f124e7cae1004a00541af836b01ea0cac193809f23a2069c4e74aa5864e0c941bf857312c62cd406b873706860ca404f8b6f15f62bac33b822b056a2a9257dc2e90fbe06ec57d81290706216c180883111292dbe19387570f852cd61b58365064e1d5c4dc89c50ae62ba64e389db0fbe0ac44ef4ae1804a00541af836b01ea0d941938325045a473c33b8ae114670c9c1928ae906fe1e243c18b7d0fa62de24e7c01d002a273c5b78a3301ae15dc04c8b3500fa3d728e8c025002a0d7c1b580f5003a47444e78b6f01ae15dc04c91cb16694746012801506be0dac07a8365064e0c9411691cf0cee4744570c57315c226d44ed878306fd2b8606b8ae0a3a30cac1938325097212c404f8ae906fe1e242fa85ff0c3e0672570c36b064e0c9400e80150aee15cc04c91cb165a2b843ef837f0f122d0a8e7c36b06ca007400a8b07137215dc06b8099239b2bfc8e5c07d1ebd19de39b82e906d61dac1b28343095200a400a83d107060c8c44c8835111a0c0417f80d703e207e44e289ad139615dc2b9845b13b61adc33b51c982520c8c8b38856a38f1ce43b7410787d61df408387c4a38b1c641a04107897212c404f8029004e007400a85f7020e07240ce48ad8e9246ba204c8ad08113d7604f8f3903163d728e1c75907ea1f1a8e0c147013146fe23f8e2aa37b46f43f987e7163946f658487e9171d46ee58c87f3171546e63f58b86a36f20c442d51b58be6069a8a2c2f3228946ce17987590f121c82541ca8303f229b28d8c2f1062546be178831693b7271c4ed87eb137146b65b5844d168d46ae0a08098a28b1e248a24bbd8fd62ef28d4c94d11cd0ac63be87c2855f0abc19a82b0a34f18ac09e91a582e60782188c2f10621468e179878306f9383638a866e8ce30bcc1bb46478eb608ec3238682887319c43848676886b10e419384349a4f34ac69287d71a4d37966f28e0d0fa6383a8d0c1730a9617328cfc7470cd9467640283eb0f8910a61b38270883310a420c8340a337157c23a5199922222ee49688baa32f0d841389195866a10c22acc7550ab111de22284769ba32f045c587df16310f661e983d907c237428c9c36106ce077a8c8c2370d0d09b6136832904e5041e08481070bee12e401840bd813e02f28c7c23f0c821a0a8c6c03f2317028c8c4c2c3230f20fc49f8888a30b027c05d80bd012e025408983f306ce451a8c1c93d10f946060ae85d2904f028c4208827117611428bfc43d0caa1142441c43d0caa011c228482b9056220a8bec13901dd45ee3788506a2f322f4438c8f110e145de2d7872090ff24fc43f5175853202ba8abd15710fd45ce2728504a2a700fc8a980a2a2e3011c125848100be020a8b7c29704ed45b64a28924918324f4460516b8dba1a5a8b4c323111a459e4a68898a2cb098c04b516390fa24f441e516180ca02ba8a4c3f70efa45228afc83d109324f4424515d82660d028adc93d10bd45664309157927e212a8aac91311e221128a9c1ff108221be496886ea2a3139405e450b894e12bc28145098a121284285514f863a0c7c205514d8e5e1e6a47bc8f911ed452e2868554a2931d642f887f90f89451e3ad8237068145161f8837ea2870fc43c4837aa2831d6489fc23f0d1144f611b8682a27718f432d513980ea11ea3b0c74f0ec1) (ReplayFast.packedGroup 6 0x26243f6896714b20a243d68a2b140527064f48a6d172627040ef4a6d804e00543f88a0b14e61d143a087ad04460a2a4e3c3b907822cc24d6d1b712710c66178831883ef18ec2a0853d0a7e07dc4e38175165a26b40f049e98fae1f6458449ad870218ec3a783b3076e27a453689ad01a60ba41a5872b12a9273e17989ce95071df43da49c7938e2622538c2570eca28fe43c8921126d271e25c84a90fda1f8c3eb8a0b1456271c0ae85d1147e259c52cc2d9132528fe8d18027002a274c3be87b5140628fc4d68a71151229b410e80d307121aac541901e9407009c00a82850d6e088a4e9cbb714062a524e3c9c713a528ae17883590629282e5a58b1c93a7274c2e48a0b13d2280e358828893a7009c00a8a9117660a1414486ad0445271e56185c915220b645d941f7897212a40fb81790ba228ac4e387ed169610d450189d314b22b0e50582d913d1274e4d682d913a5280e53682d91599271e0bc8ac3138e280c0698161137128ae8d18179013e0bc418a832706560d640ce8a2b16971fb43eb87f1164229cc58a877d166b1ac43da4ab58d561ed2515ca0315d6053c5154a59836e034c4dcc169202107de2918b2d0b921ecc0fb8a590fe2292c1db8a3e83ef0e043a78355166a07dc56189c714060ba439580d312ab0c0442cc88f105a24c43b241f786aa1e4401380150fda1f5c3f88859076e27a44d6895514da08740db80d3201a404c80e81f703f21a648cc845290b30e0404f8ab514e62c844dc89f505d21cac1d580d3036e2b74180888f029e20b450f885907ee067407d8128966b0ecc1de8b3194e61fc453f4b2d897212a42e88b25076a2c32594cac112612c9658e8b8f0fca2c2258ec7e30fe22c72586ca7f0fc62a4257dc10915ef0fdc0ce460b90ba182c41988fa95d3150407b41a387d206720cfc19f066e068a083c759020d2b86286883111c614b256ac1bf159720fc49f886893830fdc4e04ac7971612e4258835908660fac1f48bc10bf628dc2f081b106e241d2459c833116528ce00a801d012d286e31385cc93bf189c2e549cf87ca0dda4e0c09f022646d24d8c3590e960bc44d8463b8c76265a4d8c3b30a820c5233bc093093118ee4b184b10052007400a87570cee153c31d876b1382160c2c3873d08ea2ae44d880990ede01f41948b2d0d0e2b2a4e0c63b0cee258c4e0876b15861d5c4ef876f064e0d9455a8b670fbe273a4efc7570e0e1ce45b38ad50fa22b644edc3eb0f85242e490890a93831dac55e854f096212a4014801d002a16342c4809908ea116c4d88ab900fa2cb456589cb13822b1a4e5c7570e764744194876e938311347ca476b8eae1cfc1af876e8c771d5c4b184a90052009c012801d002a0be431d876f0e761cf4230822313be16342c480f5013227043b589cb166a2cc23b5c1f90ed6276c4de49df8eae18ec3b787390e7a473a4edc0d720511dae22690ac8c77258c1a382f90cee1d542a78757097212c404f8025002a0c9c19583650ed60dac50d85890b0603d44ed863b16062c244dc80d70202277c59091cf0efa1f142eb85f72296067447381a9106a215c09449df8a9e12e425887b70bba17d482c463b8a9e00a401284b90a42005417c80f506560c9c192875515d204044ef8b4b0a1a1cdc06b863b0e2a28cc575878323662e3c3e98b9294671cdc1a382e90eaa027c1c183011f7e223441a88e72296175c0c581a7145518ee1a382e906fe1c84575863b07060c044468375124720d4491870293bf04041958329064e0c941a387550a9e06ec3ef89df14660dfc5708b2516c52b860dd81010eaa1cdc06b812915f6215c3e288350bae239c8a54a3382021d5438a8a330d0a143406b84630252155c511d1a910ad277e3ef8029004a12e4290834713be1c54519873701ae288c8d98ae0946747343be8b6294471fac0dd834705d21cdc06b812915f6215c3be8835174e2bdc44c822d1705277e2588029003a11ec3ef8025097214841a384bb004e0dfc390864b13be17dc3e28b2893bf1fac03d809f033a266c25884a913be1ed432f86ab0a0e12624efc4b9095228ca4edc6770a9e00a401284b91436160c290858906d61dac1b2832b064e0c944b183470eae12ec25884a9013e009c00e8b0d08f62dbc51189db138e1fcc3ef89d313be1df439087c50c9617dc355819d0f6a28ce0ba85cc94470ca41938325068e0ba43aa810116a62d2c5118a33239a1f7c0968b6310ae1df441a837f11322b945c1c3d106452dbe58189b916a7143439b80d7020204ac5a3c859105a2c46470852c961b286c2c1858906d61dac1b2832912c60be433b875716222c342478686967f2b0442c4b2996c61cdc06b8afa9623009c00a91d10c821224339866d043a1adc35691bd176646e458a4b0d8a9e009400a82f901ea0cac193802704462c345748b11164b0ca41938b6f0f852c4625c84b1013e17d40d38b250fbe2d2c5888a2a964b2d8c51d8b1181ae3d72586c025002a0be407a8b0313722c3406b81f91ea5286e1b5836506520c9c17c86770a9e1d5c4b184b10052009c00e8015013211d450d857f164a2ca403e8b2d167e2c448e88223168e2c3259fc07d09620074014847506560ca419384b9013e2cfc2fa81a716a647445c187df17554746320868496a70be401380150446027c7a58fab1efe062c0fc8a2e968f)) (q (ReplayFast.packedGroup 6 0x2c524c2d1bb130a1fb4584482d835620b454649858fde1fc45c349558e822ad2473c335064e09c20d5c1ab01f6238644b8997106320c44c4489786c20fac16d8430835706ac07d8027002a20bc1b082db086a10c419a8897039e166c8cb826b092e1bf435586b10449225e25c84a90b9920be4178dd0835717240d5476f866a09aa180c9c10fda1f5c5db41ab8e86468c07d81ab0602265c3ac876e860303ec1808dd110b31d5c3b7c3690edd0c0607d8361060220ce3ab876e86030d845c58af3141e2f043ed8baf05b610c41f4814f146d06ae07d8743060206ac3be879f10662e4c3ea8b8705b60a2453f48338fda1f5c5db82db05122a520d5c743060203ec3da883303561fb43eb8bb705b6274a0d5cb930faa06aa419c75913b520b6544863b8fda2622180c82f0efa1ed45058b090fde06ae5c386b114fd041e07585cc81f718ec07d8831106503ee31d8833105a0c0407d81ab020e1f5c42c83b71529223e5a988e6820f0d8c1f58107077210ca083c4b90952041a42cc363086a10cc1f589c6906b0944191916710e520b6416883381f62622416c63b105a20c63f88978905f27a4536452f95b203645b141078a5e041a416c1ab060203ec31d882d020e28aa416c1ab039e03ec25c84a90a5f15bc2e643018c7603ec5928a0307d606ac1b184b9095217440e78b2d086503ee0d5863b01f6074418085c502f22cd41da8966860315d42c080cf01ca0c04394872b15790c06297874f060229445af8a54860314bc4b8874f05d20c04416838112a920b6174874f0b8a20b442c8302905b1d3c0f881f916be2de453e8b6b0fc20a2c3568b7286030ba43a78765126220b4447830106060e040f881f914f22d3c2e2828b0d5a2c722a9c833112d14be1aa834b14890c5e174830081f706ac2ba85810c761d3c2a989e513f627fc1aa87290eca24bc41a88e701f6175c30f914b134e040c4f140fb930a27cc0d585810aa627ec2ba89ff0a1a18ec39489e506aa1d3c2c589f90eca24c441688e10a5e24bc41a88e7133e03ec09e89b51062284c18b84650f9a281c50b875b07d61f1a07dc57513fe16044fd80fb105d261631d855313ca0d540d5858113f61ca43a7858b13f21d94497883511ce15d44ff814906c626d418b40fb81f604d4084914b13c606045b3482f8b1627e42ba84b1003a00a423a882f1309267e0d5858b146526160a68f5d0396278a417c07b090212140a68635208d154e0d5863b0aa6187c0ea8b3512f21f644b1899e8aa727cc0d585750b16160431d8b6f105e154c3138937130a0054254802908b626044be899b82061d3c04f87290a1a14b446f883511ce155c4d1899a926f06b44bc4553835618ec2c0858b0aea24dc0a089b10c3628644af85f11452154c58387d916f928a65b187d91605286650c8a4b0be21f6453345538bae257c2f8855316861f6457f455386aa1434394874f0eca24bc4988835105a239c47085530a5e120423f81611ed126c604f819f143e1f6451d89638eb226c249bc74f013e24da417c9f3035615d42c0863b0e9e027c41789378c26067c4b1835510f22894394876512622514514850d162121e60b08b66905f06ac1b18b6f0b02005401280f70766273c21983e9105e29240a78a18905f009400a81ab0b0203dc17883630e8a0ecc18981f108660f9c21a82b713e615d431d898106aa1d3c3948765126224dc416882f11c221e429682510a1a08ac5504b6f8356160425c84a90ba52d7e28687650a5a2d2e4988ae5928a23824f9c16512b526d6286874f10621194503875b134e278c081914b0bae179450b89b18efa1f024d3c09f033e04242f8819d142e0fa43ec89f49347040c0c5914a93373f2423f8fc49063027c2ab85530206175c0cf89e2862f284c3f289f483570c5c0d5899e83ef26b409541ab8c7606ac3e6899a8357255c0fb89a30b8a18ec3a78357134e216c0d581a9039a25c4395895b12be034c07f8831025106ae4d189a710b607dc2e2809f12b6184c0cf897101a606ac4af49a783ee1714012801501de268c0fb8025002a17144d880f0835706ac5b3485b85e20ecc1ac8745062920c642d883112721d924d1c979062e18ec3ec899e862f07dc31d831716950f3e06a8b66862f18ac1e787230e4e1ca4395877d0eb2009400a86130b8a16f43e280f1169e2af4193832f062e086453c43cf96ae2b343be8759004a005430985c50b7a1f1407883cf07e20fd45af89f3134e26d40a789a293e727cc50f8a2513c606d406a901a93e727cc0d781ab13e927ce5b38b6f13e603545724b6f81fe0bac0a783550e9e27bc115889896cf027c7db818b20312d7e5248a19029e27925abc77d0eb2184c8ce4b53929a24ba5a5c75903ee2d2c1f586130f8d29c61aa874f14e12d2e31d8b3593361f944bc4b31924221e258ecb5f0fc22d5a566c09f0be2067a561c2f30f120dfa44cc323113220d4497876495230d642184a6d96421fc45c94a59916224ce49a89329407280c5c987cd171d280e3f187d7178927065c387d5172507de31d84b90952009400a81f70b9a27040bb8173140603d2515c9890fae267a501c4a90972172c3a28a0313d229b453f8b0917261fbc3be8b35170d280e21a835908660fac4c489c78fda1f5c5db82d91529270631d875f03ee165425484b90b9617344e381791382) (q (ReplayFast.packedGroup 6 0x2d3c43488a5052a3fe2452c3ff11492d3e43484df1f8d22961b88b4f073221f449e88a496cf136c7cd442b8856077a5abd18312192bae26d911e921f126c4c2486990d2134448790ef21d62cd456c8f8b0066010401e806721ca40dc2498ac782720252487c1690936243c0bd8aea921f243c2658b2509b62b1a596c28918512b1e8908b351f35243e43484d11116027c26581950c46243c05d80bf164a24fc02b828f106e222416283fb03be0464260850308fa2b1c7cf803501012c863168506957b110c2498a669227019c05e488b958e446a310c6210a0d21a6434816902c241ca434c869158e43ba434cb2102f62af41ff809f09a2126c0528845107a20fc478893d127e244c44588a910be21a434c82c5058e0e740de911b051e0be40ab8937018641345968f9f00ce4542596c119049642dc0278b56914f246c4534b21813e132c487893f11122af41ff82c5051e03040338b21158e3e7a590cb3516592af655e8b20908f22ac4234b638a7a17325afc4cf223d21ae48d886a96b722241624b578a8203d25a9c37107312d3e1b88278968716a42fd4b3b8e861ed2592c09f16492cd601a8ad8965b027c87782b70996243c49f8889058a0b1c14782450182004c01080671f3e00d412580a3216e211447888a902d20e7417c82890439243e04f84cb121e2c9603380ba96431a64843490f907e243c34c8f9f163b00d40514b19894a128458ac75d0eb217d2588c3310e3a1a0a584c17503c12c1e0b2898492af05944ab4b03806a020a57fc169014924de0b08a55018a24da431c91b10c52bce2a081770b9d2bae052883d127a217c1b8815895bb157c2fa4ad9954a028a568c54501e12b3613e82dc958f1a6455ed155014910ae20d842b06812ad617b82f500612a968aa86989543133c8864a898f221a6253ec7690e4129e6478888a94db06542fb489180822242533c051098a152c22d4a55807a05ac0504a51831e064c1a04a4b807a029c8aa8696949323c448945fd80a6117a2fcc5fd095a17e2522c4af096e17da51dc75907e22a923e2c7590f8928de026849508bd28ce1b48270945f0bc4072835d06290dde1798376945704f40f0499b93362c945de8b8a94530cac19381a6944b18642e848d191a2127a50fc8b911a928660208a178146284e27b8a0b908e22ac46d4a078c5617421bbc3ef06ed28160518a039082020c41cc92d1071252e5a9894a93ff24fc48741ab8f9606aa4fcc5990b261ff44fac73d10b127ce2a0817893d30fac401843693c70ca421b494d929a252a4cdcb25163126362d1818b02ad26160628156930321e405148b9927e22e24bec7b30ba1255e06280a1126f055c8ad883c912302842278879908e22ac45f484d918a24b4426476782820252297c93511210f3e06b831684e71d3c3b341ab835618ac43c827303560f3c27f897c879f03ec13981ab131a0f3c309809f033e171449b43cf8356184c04f819f12be06ac2e288790a5e009400a895b130225f42c580f1079e255a43cc52f04e606ac07d84a9013e00a400a847d08b618ac31386130b8a067c4c6893710f226144af487983561714315809f0c26067c07d82730c4e263449b899f0a5e265c00a84a9005211f422d887913f627d422687d9140a285c355877d228a1bf421c895505ae084c1e14937926e256a4c6c2db086a1ecc37e4937926e257a43cc09f033e0054254802908fa116c0128879144a113451789e305f2036407b901a90f321e4226898090f326044cf8997002a12a4014847d08b6009443c80cf01e203dc4cd857505f2278c8d6487990f203644c689e38d5610e41098970930b41f404f818b1f891a1686e90d908fe434a297c5bd035508de11b868484e709cc4c94313804a005409e80f084e706ac2de827303562d5c07d827306c206ac2e284bb096212a40148025003a00544cf852f05e21d141d9885b105a0c4c078820d0b1615d40ea86bd08ea10d421987b504b60ce41f487150d0a2a543ea89848a5f17144f1809f004a005407b862b0c26067c4f487d50a5e21e451d49e9813e067c5ad8ad1146e036443c49e3941e1f5450b49db866e0532416c74106c20bc41d98213062509ce13981ab01f6267c58c87d5105a2c824ebc0d72081268e081850d0aad20b68a48a1f228a2b742e2814f13e909ce0d580fb0fde09cc3ac882d0c5645145798acd146e17144d14985803a12c423b809f16762e8c5bb8a3708ca42140bf8ff88bdb1d642f687c5066e159a139c7dd0fde03ec4cf8bc0835703ec0d58273133e2612139c1ab04e603ea4e9c01d002a20c60a3809484e70d844c982730c771d5c8e342738c76265a0d5c1ab01f6009c00a883106c20b6c1db83b30dee1bec355822504e6271e25884a91383125c28149b58abe17da470c14703b520c641888e09363125c13849a78a661c82470c0fb133e265a180c3f504660ad20d5c1ab0ed60c0407d88e1060206ac07d82f106b61d14189820d062a468c41782db086a10c41f48173152a26c44d387d714fd26c657987d715d5269e51b89a3829e283a180c0fb03560bc41ad87450626084c1068315234612ec25c84a90d7a1ed42a0877d0b9a0c0407281730ed626145798ac713ad06ae07d81ab133f1d5c416c369238d06ae4cb80fb035626141b0830107d610c416a882c930b26145c38baf0fe2) (ReplayFast.packedGroup 6 0x1c828aec14522b948fe45f8847014148f623e8830a47720f4050523980da02521bdc78d06f548de0868111006148d642480aca4671e4434d40b3816648c68ab8276a45f007c04a522d83ca09da915c06d006148a62af847297570fec5d552278902113a912c1470135488e14780b8a43f487c13b5221a3b6024a5abcb570d2d487e44288d0a43b01648ba521b885a077a90cc2a304ed485e41e80a4a42b13a4039828f0181484e0288460a423198c33587208e0722cc381520f8266255a8fdc04f23f5483648e86d0a413012c904520b8cf21edc366520984c6024a8f1c41723c5481e01a80a0a3bf13148ecc0510a9611828e7c5a3125146f602c80aca3370164057518589d201cc060514b8b5616b43318720978b028c00080ae97170a648b04b738316263400380ac96bf00ac07749b585321b4a4d1c17b1369255e12f826706812516274894380e602ea49fc427178924f60578935801209da496c03523b124ae0339184904f01044134929807a255a493c4cd239d249626691bc924310f48ef491b8eaa268a48bc4e7233519fe3a9867e889f10f42274453887a114a228c43d08a115563aa855492031d548a547638e9e1d8a3b2c74f0ec9155e3aa85568f771d443dd446d887e11b2233c43f08cd11ae21f846a85ff0ba417f430385d20c0a234c43f08d123e61798b72916b2e2c455c4cd16bd217645a885c90ab24d442a488591562212432c8ab10c921464558850914324fc45048eb91f223aa471c8f911c523fe490890091e3251449248ed928a250a46ec94511fd22a647888a8820b246c0824515925a1452412c92d1049231649688c4913b24f444e4823927a208a467c93d122d233649e88ec8e0724ac38148cb92521c0a464c9270e05145646e8514893f233424f48c79196127a450c8c9093d227e467849e913b231c24f432391420c8a44dc89f0645215644e83229053226c191410590aa0412008c8290021209641280109047208c008516189b245828cec04d08b928de2218a36938f18d44e342378eb608da158c759056117f622185fc912f200c44b51918eb246728c7c75b231d45463ad919088f7111423d4473888a11ca05cc09f0171030604f80c0a273111489c47c18eb21f021bfc2f306fd0df6179837c8f931d643e447c38eb21f0a290c4470a41116e221845a8f8f1d643e340cd85ee033218ac2f1062944fe3ad913e8d131d6c34446818eb61a0289ec75b22791a0e3ad86828d0f1d6c3434479888a11e223ac44508e9192e224864a88b3110c22c44618886118222fc44308bd1176221845c83df0bd40f740bb813e02ea588c09f22a1159e3ae85668a93110c2a447138e262c42533c44314cd48162728b24a407201c4cf40fb8f9603ea900c5230b9947fe0368139009247f62478094a3f70d0409d830701dd152602984c50a9219ac23051f98c562d8a5d7c5ad175d47de222848914cd2d8e2628b62a3eb139c4da51e982723edc133825f14a247a40eb51f3894212b42e651f18f22173a8f7c2a706812476478891ca3db1314221853d08c147ae3dc86d294db13ac2d4861914d907ce0f980daa3d3294404f8417059e0d0403780b8a3cf05740a381e0a3cb013426284430a7a125422d51d5827247528f1c42723b54786032843f106e212c4618081010602b4057846902020f7c11591d8a3bf010432a8826a3bb20dc4258081015a04640bd81d8a3b701a40358340a3ab475407851d9960602041a98834a3af1e44326869ca3ab007c04951d3a3321a5a8e8c47f0082471c27c51cf806a473a41dc8ab1075473e8e391bca39b153c08c8592a38f235441f80a0a37b120c27c409da1e6180c878409b8136004c04e51bb8886131429e805308b52c862608b20a2db017c581422786461c0c8b6889a843f089c00c821e975f16ac3904b8b975e2e2a8dcc01b0979228e19188b51145218649f8860a36b00ac07a51ad92a224cc3b051a191e222a45a951678512089a8a1c443097e116a877c837107f24fc41f50eb8c36141a83ac447097941ce30d8500a09b110c029845ca06f101c87c501f85e6450a80ccb0b16461f5c58d50118b5217327fdc079006134f63c387c4911734f469b87d71a8121f6445887c9f930fd41564fc7a30e0b127dbc0670092024a1bdc2f307de0dea7b4c37118a13d766338c5f0fae318a5c7c3ff056e2e3a6e8c5410b9532c60a381de978b05240ef4bc182b6003413d4bbd8a2e1c82492c9250e052ede01082209767008410e486789ae219a5d7c4d52255021e01184bc810b021c0008084975704640ef486790ce2baa5d3c53d0b95219e43384df1ff1214e496885293e724cc47a488b927a22da434c2330559219e265888b10d21e4430a84c10b52172c43385a90c2a06542fb856b16f1219e434888b0c2a13043c885a913e50de6179837890bf06f442f893d10cd28962d48a24974718a42e8486d915621b205fc09f017d2e4e062837102b527ce2e889f30b952e3e1448c1c97172d7c26d9116970f0a5c162486990d243b25c1c11f006e031406d4b7d82e617325bcc4c1166b18bc28148a59f3a092c85a488b89a24462434c8a509a2132c4458869098218bc4e0486990d2137c59a4b77851232c259acffb166a3d12445c16911152d3e26291a0914b22940b18b4e96e71e0c1bc4b6f897a2dae2248720914b)))) (q (q (ReplayFast.packedGroup 6 0x4bf29efc4e50a054f763dc85e8a7b71b6436980a7108e247a552caa5014d4f660328468a7af18dc21281e0a7ab0dc4468888504f104ee09d842703c14f4e50584faa7a3234c27b53cf800202b29e6c7ab084a173c2b686f9104147c602080a3107e235442088bb094a113c27e85230c0247c456c53cb80be11a29e4ca1f089d4f1e02080a084af08b412b48c9966223229e2c22d04a94f0e3b5821c8d871c9c3b046bb8d76129c36153c1847e1a0a9dfc07d14e14ef6119826aa77704b430793b990ba23ea43bc031156a08e41a0425784ae103e43b840e8eff1dfc3c084bca76f004c0108224a76b064c05f53b3852e09e29d8c47f09ed4ebe22184c509794eb6260862f0a0d4eae3958764a753074c1d88432a74f01cc27480bca74b1cbc1a78391079d26b63948129135a1d8a9d1c7d307ae102a9d0c3d50815467625f919ca73f0efc517539d8e8a28ba9cdc0d7025129663f283510ec6296420553998dd224929cbc4d309f24d8c05753958efa1f129c9c4c30a014e465d7879f0b954e3e3cf9310a71b00fc05148c5918a24929c5c3f70f914e26314935ea70f17342ea859d0f2222744868698a70b12bc522ca450bea0fdc3e1538383ca4e060f481e710e94dfe1a381f905fe09449becb31112521d612888750cb54dee02f9273007610f441b88c311aa020423484f7023a18140db80a11122210447488bb0e6611429bcc19503bd21d646e8874a6ef12dc2e652b5806e4ad29bac5330a7e4a6a09ac149026a0d029b9c87f107e228405280a302a2000c13d525b83ca496a9b8c82510814dbe275819501754db60ca81dca6d710b40f05369a2be49329b3c42d05cd4d9691a88d2a6c7214446d53619076236a939c03524e54d7e3d385caa6bb19a413f84610a861af29adc1e503fd231646288d6a6b300d49abc69726ab455405153539416028a9a8c03d269e017c420883925694d3e01e80a2a69b2124443517f8c2e174243ec04710fa45fa9a5c01f01314cbe3a4932ea69303241a0520da41a227a9a3c00901054d16922815aa5cb0a3c9725343823203d29a0c54501e94cfe0a08fb6a2f345e40ff533d8062038c112533b89ae228299cd1ef266f066405d533580ca136405653338c02166a998c76b0b294cbe10c91b0a6171514985532d853202c2995c48f125713a40368477125611d2994c06d088a123c48b532789be45d2976c44f0a464bb2992c34b0ec54c8e1519160a6430cec156531f8abe1a0c23d531d8a46113a98dc0c525b94c6647b88caa62f11f448b531587f60b92989c8cd0bcd4c4632f86650e414c3e0bf91bca61b14f4985c48908b54c2632a916aa60f148c982c8bb089d4bfe03391ef12ae4bfa981c6130b954c062ce889ca5ff04fc7db52fd829604dc1a052fb907e295297cc5a90992184c2e685d10a7e14cc5b7c79f25362dba97bc181126d4bd62d184db113947be05d91ef01794bce1ae8314a5e314ec94d52ef80ce4822976c6130b994bae0cc819b068147be1f991eea5d3012c0339164a5cf16a42e552e582f60302656c28b19594b8e1058030a5c306042d18936a5bf0c9c0d052dd8302168c0ab52db8c52172a0f9c1f3104549ce0b5927325694b66037807106814b5e2d285a70a5a4b5647188ca91d314342aa852d15ca23a2969d1df0cc615245d784c50886150404f84eb0c2612f42e5877f2422032c95f52d180a2131c967c54508b54b360108222a59709ec8b180a4a35701248d552c980960252963c07706814b0e26e92c2921f243c05652c5818a0372961c18501594b060248541028203c295fc55b0a414af603284d902fe058492bd2570159153626487ad0a9a174a95dc66923bd4ae602c8080a56f4a8405052b5823e0202919c5d30c9a48ca959c295245900464158010a563062c49452afa53e4582956c4dd031602c2955c20500614aa60ca84eb16494a9e31885d0a54b051c90452a381464a8643c8450a53f212c94ec83f01454a6e346868b0e414a36264928ca5331d2418c5297818a05944c65295843a08843338314a433079490c5293963a211c4685291975e1c8434684bc91df2284477528f8886131c25e528d8d7a1b043d386faa51715742905289848a020a943c05115a103e626380f8a50b161c0f0526d89ba49b2826c0cb0a4103e6334904c81e703e400b80f2a5072c748778b02a503192c93d527f8012454a93ec07309d2251405e82a714a2109c0a481e0a4ef1324333866124ed115e263865f0cca115c5d785d30d4a12f293dc4c90d7241d63d6879f175e41d4390527983da2304325867908d549de5d785d10b9a1e7c4d3527587da23e2937d26f014149ce87780a0a4e345c48778b1ca4df210441c8080a4db062c056526b80a619a48f6526981ae3122911c17b2445499e24a8094a4cb019c0e18193031e255c049526389921e9c35c493d908a20f441588491279498601f81e5014e458c8b7525f9716212c92ec83f0149496e411923a8b6b16ec2d485ad0b6a1f2440e525980a619a42305257a2be029a92ac821103e1df43e4525387e21e243e452518c821a0a927c65b11fe2322926c4df0546466a485c4a1095e1af244dc90b1135492e8b18276a493294405d80bf00de0aa41a05247817601bc1a0521d89be4872922c863093d490e025806704c649060a380928a871a3434585350a86) (q (ReplayFast.packedGroup 6 0x52ce26b9474923f221448f54b189c21234a57c06d08ed52b63208680a6c34d8404154ab80ce2c42a54c06704ce097ca53ca510171529614c9189a3120292584c4211611528e415827aa9430d6c188549f86120872a4ec171084a0f32a4dc25d03d60872a4cc0c9026203d2a4bc26305cd525633386610e41071e0e38944a927133c27d5491884a108437d537b899a4dea451c34b06050f6e17583db114519fe116863d0cfd060e0c191bca91f134436d84faa39b210441c883d1182017c26b8081239a11a2a46c4c30f6618bc0ba86c10ba2199c3308bae996318d4658548b89a213e2a44c9510f75218e110821f03da0c2c390449f86e2127c44f886310562f02a43c3ff058d50fe30d943ea90b05b405354838076121422754818082113aa3fc53d285951f626086270a0151ee15482a7026a29440ef5479899212dc35085d2a8ef1384313848b0a0551d602f846aa8e7185428154718cbe19945d785caa40305749004695917a292434a546f8c661422a36d169274951ae0ca8944922f11142448916a73701cc9c4c445122d107620e826105cd4d7e2d4890189924e22298c4c926bd14ae29886ff0a550c761a4939a825f040c4804127825e0c7409352c780ea4b1aa34c03d0142282c9f6546789c2138c2b3546586e23572a31c5a923f1518649d8764a8bf44bca2ec47f2249516e2d484e70be95166242805909a620f44208849107202bc0568083282a03fc1ef822b23930d4c8e4545782d22dcaa2ac05f09020202a29c05d1389514626b8468a36b013c8da8224a89f0944a26ca3f0ec914b6286852ca897068419584329427284c050489984922262113c63d044d51260b093c6a88f01cc2748474a88b12147d8544386c610caa20c48509ed4b3600992cca87f138c281543d89a21b8c27c49db86c6276c219543b96520c0aa1cc4c508c150de02780f527b300ac1114bd989b24f625e4cbc917b2035c5f0543580be208aa19c4d309ed50c60c591bca85f05bc050542d898a11625f2cbdf17c211345f2542b82ee03caa14c7290ec5509e2f883f70f8d50967eb8ff10caa401aa11cc2509e6307aa10d2111aa1507e6268c610706315a6a8c05308c1353e6a78d51194e0e0c6554d519a9e0e141c48d509ab3031401e93fd02b532d6178941f196a35641c68ca69a9f32a46a7838f1ab932d6a0f838b071232d2a0fc2f305e2359c6a783951951501e17982f1280d50760ba83c8a837506c6b98d590706359aa0dd41b1aba0e2c6a8541b870e0e446a754199e2a11fc78253fb81d64feaa0bc1730a96014407b5415890a00ec04054138082028aa08c4d3015d503e71f84851ddd503602c805f1cad502e0ba94098f56173aa03c175084a1eac1e3540591a613e25b9d15b109213745b95403907e235427c52b780824adaa00c8bb08a14ffe0878030a7fb218c42180a6a7f71d2c8d753f9821a00c2055c05901554fde476894e91e7253447953f589a602c29f9c4d309f14fc67af9041090a414a992c72b264925262a98948a7df01044c0844ea7db133427c53eb80b2020a4c6ced91cc23c7c4c68e82a7d3013c0774827887a209a4c6c0c502ce4ab48ac898ca693013c07980f105e24d229e6d1db01314dae00b8013022d11be2b3846f0b35170e2e184c5215948e6268889ca46b1ba427d4af380b248d441e45eb82f6153c2f545c38b86130485e4943891642d22e3c6dd0d31170e2e1843d0b8e05749e3883d1286430c4d1c5a31139250e2e3815d0b86268c9e3883f11aa2bca2e1c5c320ca128426984cf099a3f5c86190b5032a250a2e1d2392052170c30290c30b8e057452a883f11aa268c2688af389f2474457949a389921b6c86245c3a47240a49b5849b099e133486190b5094a12842e385c3134624da9b5d23920524dac8618a55107e235427b93b115e71214579536ba4724b8481453138b460604989883ca4734dac23f90b5090a3dfc0a0804908fa48e29b5c4d10b8e0574067843d1d763adc26490c511224f1c42388270e66193c96b88d0a3e3121423f8af3a16a4ca47bf45c78982132426290bd218a42b42e390c70dca47c457984c1217a132486285c7218e1b9426290ad0082121423f8f7f216a4ca48618603262f4d4c27d4af3898242f425184d3099e13347eb90c3216a01cc98b93ea8b8f130485e84d10992131421c90ad218a130485e84a509424fac23e848508fe3dfc85a862900da4ca42e3847521861eac57985cf205215bc2ea936b11aa13ec9e686d70dd205ac9f4909d084241929f5c4c5215a132486284c1217a1b6c8f853e988fa121423f8f7f216a18a403685cf10424f9e2b68474995b210441f88bb11aa113c27b85230c02173a2e3c4c5215a428c26090bd02d2171c85a847f19591e56032846a8b8f428c0b484c5215a010486280a3107e235421c84c1217a128c250806d122e11d486184cf279a18143019065218e051c2e385cf0b3620240f045c7898242f486284c5215a10e402090a3014620fc46a84cf279a180c42088bb108e10f475d8eb70a46171c2b684530c9e194c5f5879511a2167c47889310d862fa29e6c4f709f6338c349844d19d2171c66a536b89de18143019065218e4dac9e645d5907e4d3a2e7c5cf094a17529f2c3f305594f8e0b080a4a79f20fc42493cf01410446088810901294f8604a80970466) (ReplayFast.packedGroup 6 0x27c033804b156952e625684a12971576e15480bf07d20b8a971c21b25c5576617882f504494a2602b9289176d4cde0379336abaf111424c897e879b10841e655d5894a12dc35f55d3809e574c10f93b7044a096c13095c305ea3302ae9c2f1060e4926924833b2ba301c48f755cf80e625140c791eeab9b1d6c3ae807308f5572e26486bb28f21b02ae4c48f2b8921e60538879089d571e020816929470dc4a5180a6ab8b051c9fc55c38552064c05c53f9a7f2026a7dbc1391f6d565e1409596ab830104ac0d35309f14bfe2f885f30b2904fe9fc93a705520a9c4a284e9088a019c04f80492b023edc55a813f25fe32fcadfc75b08f54fe69d382a9128a13a4033826727f2023c23b84750e26044c8a353f984ce4e9c15482a7128a13a42228067013e2ad44958cbf08f61d6c32393f8ab7b11fc84255bb8502537a948c4c9252156e69c48faaab6f132435c84b70b9555f6250957cab6b135c9e555b3899e268a8dac309236a087c08c8245010956c623e8fa509024e6c88c55af843e4edc16880bc81b7047c95a800701b50c161308304ab5b4bbc0a59338ab5705047db8267267313ac033933882b3168c0c08158ab530bc417983caab4f11fc27c48a788fe4fb21cbc0a7114e0e5aad2c2650125568e23e95a18c6a4f7aacfc067158d56764c08452a9271814a494a1f889e287c27e559b894a12dc360559988fa4e22acbc7b30d75565644288daab274f4c050559189d6065405f558f89921b02182c305043d563625084af0d814bee97d84fcab171d248d852478e0e1c543394cc194a2491a65fc75d02260d0265cccc1197e1b2465c558989921ecc0ba8a24ab0f05940aa51eb89b647aaac2d44305cd4fe6033809f12ae023c9fc55838e8219caac0c1311f6d55de0209576aabb1ee4641551f8612087a8bcc04722f1496e01f925aaa3b258ca8e4bc589a62f12958c5a3256135660b28d58935b0d5c4d6531f89ce4c7a4dac6dd13692ca601b955c8f7f0d2c59446258c4a1efaa85c7e12a1550be022942ea90b00d4a4253a986b24ea228ac369277911062208514aa0f0fa4a8f549980925262a7ec34b2a0d526e025949a8f2b0f5ca7e477b89b21e521eec3dd0ef5228e39588a2a81718c4a0553ab86964eaa95fc5af257d4c2e028930aa3a7474c2285505876654129fdc35d27f54e7e3a2939eaaff1cec42c557d895e1afaabdc6010ba155ceab984f8a9bf1324a6f557988420b9aabbc2eb05da528c051557580da12348b25573943e1142a51d4a3108955c617582ed04f555be271917aaadb0f9c159556b8e9219b29b8c2ef05da01049b893c6a9ff012ca7f556989c212345bc5567828e2c22ab2c5a92ac718642e6549f809e527aab0d48124024f1aaafc43d11214b3e02892ceaabb0bbc174955b823e036a8cec493233955662d69310a82b017ca0a5557899a120ca3a55558982189c9ef530389921ecc0d0920f8b524c0a034c069012a483c04b406980d601a48ae8957013551de2609476958f01245635553827248228b2c04b22c9554614c918c9063019c418554f80da47f2aa6c4e108e9552e469884911aa21fc14a893522e9552625680baa41b136c906517b898645eaaa3d15f2861477602c91dcaa8b038401855438b6612f2aa0c85511ea1832a97c4cf2a5d54fe3138506aa7b248c4a0879aaa7712f45b5c44716d54c6e0af931aaa73248c4a05537823e54d60af92c483ff00240ff553380e6245aa98c4d10db613e292cc4c724b14c36262930ca2f345e4228552f8c0a13daa96c48b0abe164aa95c49114cd54a614a8276aa4f138c28355258c6a1422a91c1cb01294d862719360aa43019c90293e12955547e0e49442a4eb0eac93a4b29aa0e2ca4992534586e24d12a8ec7c714760fac1e4551b8eee1e6a18bc735062d54662ef812eaa2f1d2c07592f283a303940e8551586aa09caa89c3a52345544603d826eaa1f161c077550d820204a2a85c7250ec554263988316aa0f1cac17f550586b2540e3a291b0aa0303940bc54ff84c60882a7ec7d329f71dcc3dd48af915e102a579c4d315e6481aa7cd18304f153de3b1879b11da24c252cc72514b153d6122847d013153ce326852308a553c63d585d095a300540128ad0a5f74bec46a477b8ef61eeaa77c35b0e92084c8d754ed80c2018c42a440f869a103c12854eb86be0c52a74c35f0e7e46c21cdc16906e2029c1cd88a7914e210aa73c4bb095209fc35f54e5851e0b92a71c94d10e5538625c84a90c5e17329cec83900fd07460bc81d12739537e3d986be84eb0a548ba80b10012053c13a497d82ea25f29cec0e5097212a41ae8175062a4e743a585caa9bb262c4c48030a7c30fcc9f054db8a82164a3b3c0490ecd461e163918701491efe3df81970bf553661da8434a9af18042fd54d585860d3416254d383ca45baa68c7b10e4153262d484e32991533e0b080a0a99b092c16340c7818e03fc0ab545380b6514aa65c0730061532630a85faa80b45d44249404a8631374a1854c7852a4d368ba934d0585531614a82c2924b017c2418924a6c3188c2814925a6c22492a61c80d03c153061ae8310a97f236448e86cca453139c91454bd8abe516aa5dd3a7093152e62e9857d0ba147268cd822b00b202b401a808101fe0f7c8e454b78282026a5dbc013176d52d6010864708ed))) (q (ReplayFast.packedGroup 6 0xb0ca6a93c50b3e2322afcc13d0c5605cc2e781db2a0a03ca149c04f104e0a4c58155f5827a1504b2c55e9890245b2896c17b1e31034606880809e33414c8e7912a95c3149c495812115c2579c78bd487104d2b86090892b0082028c42088390896579c24c882727de307c88c8fa512061934291805f20a65844b1d4903a23242349a88fa48a4f24ac09095f51f4e446c570804109ae49c478c8f17087a2c749f78903107a21042928527118222eca5995b508a218f42a7865b14da227447e912d0b4316844914ae19f4e017c8479273120701049388b1d27de20f442088c1117652ccada84510c7a1ccc32d8ae112054c4e9aa916a92574c4c2478121008244bc0518845149224acafe5539a5ea44aaa6bc845123a57aa9fec16127fa23c2a22c2f101e94c4e9898041014620f40909444a90f195485e5445887a44649b5c4d513454c4e22081210082028c4228a4900f6446426b930929c54b2e2d0889c91e3058496e45618ac24daa220d12f02435a2c24281211f120484b45847d087a019c22084e9265211dc33c93a7051e438486f86db241913c631581d888830484b45847f21b10486b45848502421ba47d881210dd25a2c23e843d08824ca4278966d218a4e34b1a883c89e31104b45847d02421ba4994913309e213cc02088f091e71d0433a48f189d2019c23a854f212a4c4c051444182421ba4b474121ad1611fc242847d008210f409088f1259601cc2748477271219e4a2280a3108a20f441f891d11aa11023ddc7bb11e61832220cfab09a248e4220948ea88b11f423f88f128894b2eb45848508fa11fc0908f9d11e30104b3681470136091447893a7051e462a478c041224a028c4228a49261242d2090d68b0082028c41f88d5024257e4478498589a21b42478c1212d160a4623f84851f390486b4694d702420104051884505224194b1395fa85234ca402080a3107e235442294932c06430a090d4d70082028c41e843d02420a42220c5db0d990a4699495b321250486020968d014620fc46a94932d16535c9948f1d1e42012c274847d00ce11d42a7884110a620f48ad884514f2292421e86990d2e0584396864d089a193c96590f3290e126ca9e9059018a35644c2953901ba11043bb80ff080e04844788291058954f60a09640aa7303146ac84412a71521e41f88d5107a13ec44e86090b4e1694a9e52cb82c20e04a43837105120914af492caad2305042a0859aa9af0104b4680a3108a5a2c23f94d72c0642d2a6bc47f0082028c41f88d52b7a524c88f84eb1082214cb4880bf051e13442d494d6ad23012c7828f0100ce11f40208199033620a40b091ab0132412c08c80c501ba1134525568fa8ba5a2ab46d68b08fe12140208fb1014620fc46a9125265244cca499094ad175a0487096898db65a1e26895c0ad0b05d42e7568386b20d02b40c0412cf559fe247892b888a012caee892aacfb13e49b988d4aa73546c3bb9538acf74d4ca1e5679a12a44ccb3bc605143159d60bd8928ace74d4c9f6520d8b464832b38c07309d211dcb37d3a7047e4f92b36c04b106147ee0b991faacd70dc49d9566989d606540604293848a0a4ab33c547061e03d2b32c6db23a510ae31b842aacc747ec18393d8acc310e463e565f8eba1d642fc565d852e079490f565b91422462b2cc17301e1595e3fd82b0acab12b42509517273e172aad2d517062a1d142e7414580960514ad2565387ce10c2b28ccbf2c9f1d5c2cc564daa0603cab25c3e70559466622891990d3559262009090ac8f1e442e7485f8302217c98d534789ae22728bcc03b1106195412588bf22f220ec9a35645902a10d2b21c3eb0f8d58ee040808302320914a1b45378a6e58eab20c5412c091e2e3c5837cac7f06042d185e8ac7b0dc40ac4703a7961d54ab88702ac77032c95f56398dd2521ab1bd5eb0cf211daaf7c2972bdd58d6ad99132a2ff16a48bf56338a1a4b542965631800645ba7d6d31b1f594e8e07b802b0449034606888228e070a5c9d9889d0d320b14a6a86d30eee0e1c2878703274558be1839436a68706fc0619342ac5b168c24f487d90fa48b2b15c3bb04454c8619b9320ac532434001918304ed589e32a9064a68b168c9a247bf87221efab12c2f105ea088ab11c58b0b0a172aaf8c5a32be15886106835b07760c42b0fc62918e958763718994ac3754bc89956198c0a44cab0bcf2b25f9584e17882f50e1a1c7433682228263012409880c901e120a6132825d06810a4e326961285230a441498828ac2b1a5c8b7864d03c6584e11082232c230c24144560f82120d0208bc1310192045ab06c1770b99582e162960982f64852b03c02b04395816184942aab9b13a4ae656038caa57ee52495fb0d2d580601d824b2bff19549ad55fda61242f24c2c15f1309538e36e891d14f2292414b86990da61b4416182c529aa1e54a7193c4abf720ac438935b057648b2afcc073090a11f4adc8fb11eda3e2437494928bff17fc2ba85faabef0a5c36955f5a23612047d341c1880e181c0e054d791aa2464a4786d30f6e535a2f3c1810b46179aaf9c5a3248a4c6aaf8c163093d57be1ff8371058a53e444355ed8f7237a29f2c94527ca4e9aaf5c2970da157a60f18220abcf44642408fa4abcb578c2e687b1175d578e2e885cf0a7e2ebaaf0c16d0381577e20181c0abbb) (q (ReplayFast.packedGroup 6 0x58047d28f131e1e4a8a8eac62b2acd46667218e3f0681231e210862f03ba0f241f7862f09825a2c0ee8a25034d0f0e0eb862523320f0c0f882b70082231c7988f3525463ecc09c826301365a9424b9130918f010421e96ab23aa1e443cb90f109be05cc31796bb1c6216742919305118d47560b9804f00825a54b61891104c64c1c8ea56c380825aac26f9695122a211c58e8fa52d8318bc260931c945718d451551998c4a40248cc8fe900821b648f3519983ae0f0e020842104fa05c418483cd07861e441b6804f23321934112802b03c603dc13d8523260a2202b5dc62f098217420ebc6252d6a5aec0eb8826ad7f43c4b5ec16f20a54ae687c816f20bd075e15b80410caa521c75d8eb727de028c291883d107e18bc4609477216a13648f08bd91efe153c0a384970b2502ae02c92b91606046412281d701560b72b5dc04112425aac86356b982ca3ef2b5bc6e520115ad6348844b284a209a34ac69508a15ace3159684ad6304f40b985412c9a232298ec041087a1b6434c8aa51222057445d931d270d5abe36c96a8ad5b05cc8ea56ab8dca466ab4fc1692d3d539691694e526b55aa63cb816f15495a7e0538845115259a41b8828f262a0e62b4ac6d90d315a4e31793ad02e647cab46c6d923a557fe58e90ef25714a8e1ef8b1ca4ff09f4a8f51e78f2e05a455251a588425a4a487c64d25451896312890f234a051c216847d2d2e232c020809b048a18dc0f0921b02ba029c422883d10e221248f3817b00824c6493f935b217949fe23f927f21694c6632a948725ff11fc85a51e7848a010499491ff2bfe479a93fc4d324fe02b28f3d0292562430a8d2c62508fa5a5c487842d0d22112c465942500823ffcb4e89150c6e051c42381e11e2f057405348cb88fa207e13192248eeb1d5c3ac881e8c4b189448784972d2d18964878f170dae18943ba842d0f96010498c948723a5189678b86d7121e1dd4020919b0c4a232c87846258082466c7888f1504c6012c2168631234a414c0b792b1014e2a9489588410f2216a445d8879089e12842918625028e488490d876d25fe206a8cdc4d32b01232e31895668eeb3c5c7ff86d7121e10b431891e700825994327865309a2398c72f87cb035210f40538aa5107a210441f9239117623543ba844f09ea143c46588f72b66183278bc90f2d2a466c21687cb1e2e4c660d48041087a028c269883d1242209c9f78a191d763adc329864f0c025a3428791a520524ac42d393190c19466e02086912d2a112ca128451117e211c487842d014e5a7c318815d03c204e47de816f21e21eac8cd569f80821a4422594252cc95a56487842d04c60b94b4f9695085a525c13e90f104c60b9414796a1808259a2b4ac28f00825a52b4fc42d121e098c172828f292e09f4b4f490fad525a8448786f31f4a5a9e9b48b1c87bf137c02c883d1082212441c80ad015e0f7c040490fad525a84487535580824d52b45d6ab03c1466eb5385ce921f10b4020968b08fa5a5c7d28b1d0c6e20f4420884922b620e402c91a720a6243c08c807f048a0b9414784df2335243e0f081df02ba05ec487568b885a5ab431c968b1642138c7d591a725623d7ab45c041163a0164b4556ad885a01047d28b1d00b218c4b45c83d1082212441c808101060464122968aad5704240ee56978de65a5ab54d6a1085a010421e8fff0de62c842719005234e538c7df56a78b0e2082b50d6a100825a961519694ad470a3cb3456a180823d2c2429600ad3f0104b348fe8ad3b1b6c34b569b89be5a66151893cad2f18e4284569589a624f649e80a2a7934f2427c51a582724692b49c27d05cd5a3e9c581daad1b134c44e568b83be0b94055c17b051e02aa1efc0ff07be0a96152892cacd30dc40b494f92475558641f88b92ac1539612294e4acb312ac2518506ac6b172cb0ac53f134d4d0e0398474838305840c081c091e323c40c0934290f301042e585d10a46057443c4b67892e122c26086270b964b9c2ce934716ce2272366c7510ea61b32b08c0492a41374626086271ba14b9e260861525cd580e0b280a0a6af1b6c9ab56018db657f62689580abf74bd441e54e382ca502697a923aa25b0dc4a7c507982ee173a495c16902c241e2293c24505f2087a220c17728110a4e147922c8243048486e80410882028c4228a490dba24ac4158a79107a0a4c2938121087a57f4829804f225a0a3c16182452c2944b603996692a712b862a080f29257010422080a3108a29e436e81210a4e0a4c48e8a490b8e1e44495828f058a0fec37c946b2256136c8f586d322621edc31b881c9257033c03991852cd244b2149c12112563e94090892b0a4e44bc02080a3108220e4422882b10e24e9c147894507e605ec0398445013e4234b008277217a002400681e315c2414c0278293006256c471ac0c903412b8602080a3108621ac420885310722114524811f02d6538c03f81bd057e1a5a464c62b0a82173a1d2c3a511f1149e090852722311c0e5a381288a4f149c4648481104e193c329804127de2b840d4843d014620f446088451056247453c8a490dba135c3814e3182e6173a464c1211256149c02080a3108a29249848e351c6210f47cc88c91079538e020811f02d649cc22680dc9207240c82948c989ae4d1c8b585c70eea194c32786dd123a29e414b95eb29c6) (ReplayFast.packedGroup 6 0x1036055840f2b224e9c020801f03520adc2259319093222d42168acd1b760e0413e891105c635a46a291510dae0f4c2068d7b23a622c43658653126636043fe8d7f06a21d8a6ddc0ab2b2210f4b44912b093e43c2566c44b09320104348843923ce36ec228966523a622dc7d291190d8e2304a59440f8156103c27293ad051e02ac6af84e50082007c21e86d7059a0b4437991d31e6e193456695d3226a538c82f4d5f81561394020801f083a357c31c850710fa170a6afc87d218d107636b86f3263a474a207c0ab051e007c22591fb2632103c76e84991abe09f420e8d7d0db63c547888c7c9dbb103c00f9319015647ec14784e92b9a357c13e841d280e573a6afc0412d123436b3490f0881f007c98c842d015647ec0f882a7051e06a415b804108961b5c16682d123a619345db936f1dba1a1c24c8d7b1a1a35a4116840f07a20f5c6af92531b013b7605591fb176e4dbc020843d09d2573476e95d32cd24c1a98cd689226147ee41391e780825804a434eddab9a13a413e91a50dae474c32695af060a0bc4ae74c7d885a18dca3d462587ae103a00fc0ab0c4a139400f847d16f1233e24b92e8803f31f4055862509ca010436c88cf1622564405f801f00e201bc0c9931904fa479c020843d1dba4c1c76c91faa6331f2c0558c7d119e564431284e5017e064c3e38b1100e2004c020968d0c9a1b6421e8bb72bb209846608f230f72538c6cf8e8705b6469a467c0412d1a1934055862509ca1f2c21e82a92632529c3e393db051e1b649db80bb2bf64cec3cb95d3119d4ede3e58bb7276e0b44167876b1ade367c3ec8d9aabf70a3c0c780b52676574cafd9306a6771b647828f2323d6168c99d8918abf70c1421095d323de233c17882f30f220f12a53c2a9054e13949b781950c46004cb2f8acd04c20b24aec8cc0a6330a3c020968d0c9a02ac31284e5087a4c649edc2cd27594c66ae6946b2ba6233c3c893190f2e4c1a98cd5cd08420c14ae782f105e60f12983d0f329c640e2467c6d92d2a2a9448688cf23d6059482c4c7d8c4a31f4020843d2d1a19549ab90b50146135c422883d113a29242ce96950c5e382e3c8887898fb02aca358b57808210f4b468655218657ec05146258f9602ac348844b260e189423e8b5700ce4aa497495c30dea1b6421c94870f8e36547058f11244a1ee412f826705923c34a534b578c4a11f498387cb01561a4402095e709d24e9c0398477231e1bd436c8c7d16ae521a312d3070156189492193188c4b4c1c98c87cb0d221bd4055804108961b64b46864d16ae12646be827d0c492d5e7888f1509d251ac9d395cf22560a3c13087b909b646945ab93daa6330104a43968ca60f1f2c055869108961b94b31847d08fe483403392a92b924ba4ae186f5223e10e498c9306a41b121423f847d089610f4a078f9d240213a49d3807308ee3eac14786792419598e3729686893f168c0b4849eacab1e5cb4a544f84fa0c12900d5910552187c0ca965f26de01c42759200a6f30d54a275201826a330421393789d6b3acc75a8cc0959b13949b781950c46564499b8013004201c45db82a92c4a088c1a082cb06ba077a488c421159918968f390f082a3180c27a40aba4020544055847d0c4a244440f94772acf3ecc9aac481224d24460a880ab2402189498e847d0c6a142436b84c116f212b44888696a63b19548635201815611f40a88b79095a13049b09477263a207c31a85090dae48043c887972d7605d47c6848121d948069008f4b1f565a5448688cf054647aa98ec0ab08fa054431a85090dae2de498e815d02ea4d52900cb1d22aa5a52488c0411222245445d884708a6480405354e58042088c5db827d2caa56929abc6550b854d5602080a7108a292455286970f2e1954851531d895a5aec3c893552d293d1e3b5822296af0c9c194832b1e223c540ae96bf009e598a0a8c151015611f440f8b571f4a2d5cb538ffe96af02ac0a880412d4a12144658f4a82a34d5c055847d0c4a1a44020844b087a559cb55815116ae051c37a8439263a026c6ca869705aa2434488918310de53925abcfa91e8e1b645ab921882a33f4c86084df0db20a8c34b890d122a460c44e884704f2054405356aba6ae521aab3c0412ace19549aa86970db2400cb54c1e50546492c58e5567ad363f4a9abc04126ae1a44020844b2d4a509298ec6d922614c160109304a60f1ee43e38e0aa60b006404a52458b46491494b43c380da11e20ebc7a30f622ebc39085330aba47cc290801f08e902ae98380ab0786075c0f88625056e0104982931d1e623cd49518fb304c6125c912531daace1b6402084df2d5218bc260931d0f2221e42d492b121e5559e81c84df0f2e5b02983c0ab0786189402093052ace4c1cb45c6d90db644c2983d19b21e25aa48985305a0123efcb578fe8815705d405548c784c62edc9524695848a4692055d3050842075c13e80ab292e1b5c13182dd008218bc46381dd0f220fcc15a81eb29fe193434a40ab808210840eb827d260e4c1405586251f6618bc26088c70f22137c98e5305a60e075c31280412609559e82996ab20bd4c1e0eb827d0786189402090091f7e05d498388c70f221b640b28aa4a60f18947ff96b700824fbc56c85230f225aca055cb1d107a2104424883901554c1613e842103e20adc34886f5292e))))) (q (q (q (ReplayFast.packedGroup 6 0x24848514edb803e3f2c00f830520ee0a8cb50482782d2029a327c30500b6007c32780672d1243c4846816d104d193e18280411db65a24878816d014e211441e882b22b6193c7ff4edb803e5a248464b579d0a0b8417383e70832510a413c041014e20f48ad8845105659a49118d7e883b0bdca224305904e5a2402d841d04fa3b6c131804b1d0a4bbc974864d060a087c24b80671e2a161409b858b23de12842568b56883b209c02d8edb23f61394020935701464fbc422852314921074787c4970a090a9684694ab054a419276dced71db609f402d8263104e19345db96891d023ffa76dd6b51daf0104b4d4ea588460b9a742c2f105ea0872740c49722c92d4e379946e926b125ca5b4525892e50fa02dce8100b6038c02089350a4a3e340b680a7108a22a47c684e51cbe3ecc3cb840316a52d9e0b5816d1ea91496071805b0a4a24d42728e81008210f47428f5f02d6029c422883d1082292445d844f0a46555414e86d70d321e445b34e858082058405388411176194e228844f0c9a148c3294e8181c6007c7b6493581c63d2c020801f01c63db4051883d10922114524805b098224d47af86271d0221e43c88e849d434584363877a9d0b1a6436b93231f3a398e2708e629d0316740bf892896af21e41df85cc926b010400f80e31eda028c41e915b108a20ac9f78523104e193429286531f1a05b43274653809e09f418481772745193e0bf8d7e8a4b0104292864f110622fc42394ce8c9f038c7bf452581c63d8a152c883117a060e415829281c7016c020882727de028c329864f108a20f44208a49105620e40c184e501c651dc15280810a4a49cc08e8e851d0243ac82545259606010404083531242007c15b843d1d4a3a8480d852501a213040f3862704a2141c43986d70de6248c34c8793212d038e02d818316ae010405188451056038c152c00900ae2c44147827681c70104051884514924fbc41386530c9e20f44208839019e148c32691b501c624d4b2a82a502da230421e8081023a4dc476b90eb0eaa56d276bc4e5224e397e3798b20926b3b5c76d8e5f21d9038e27280410146210441c93ef0a46209c326884510564e9c1478935274e0aa41538445009e027c0398ab5128a5734040963b02320c1c9a491ef197e038c89c864700610a9602080a3108220e49f78523104e19348da80cf107a456c422882b0c9e194c00f8ea51d4241dc15290851cbf010402f8081118243ac08095b4854b46f44a241838082028c4208839107a2124490805b056e397c7879477054a0164aff9273023a3a147408182854b3efc9a88ff88307016426f8183054a02ba787c01f056e01047528ea125463f2a731c48b28f9397e06791e70082028c4208839107a2124413864f0ca64fbc92688c10082397c7318f0f1ff1479e02d84e1091651f402d8b570082028c420883927de148c413864d236a211452486f326d2479a90dc7910739479e7f4965520113c3e02f90eb2b6a04040404b578082028c4228a4927de148c490805b0b863c3c7eb84e52a7e107602086d7083a1a643c892e716ad43ae460843d09ae4d1cada921b0a1e14b496592d49e2713048754f0f92423adc75d82b700820f7a41ac2f12d050a76260953e80b75a247d296890082007c8468921104e193405188411072214c7878f13056e49fc150829d23ce414c0b5811f24e6036c042805b068e20d28f3c041003e423449088270c9a42f40518841107249f47ff927f051e4fbc291864f0ca610f48da90f1014620f48ad884510563c3c7898edd23ce05ec8c29118a36b09f48da527f8146210441c8845105642f47878f13056e09e413b800903ce49cc581808120a6091408e927f125a0dbc8784527823e149a93ec04112423c3c78982b72545490e3d58178a37b05ec76e519f814620fc46a883d1092134caff91bd036250ca0f6c04f061249fca4f802b03da467c07b4527810a149c06d521b9182483647495b4a3cf017c9a3927325ad474e460883c9ec7007c4908f629dbb05a46bfc3711a2709ec0068154881b108c171425782120532055c7b71eba1f643ef8c76803f02ac206847d04ae4e9c00f80672956570c05c818f1b76051c91289570eba1dd63ab862b0b31007e0558257274e103423e801f0522579cb4b956688df11bc88e84811f5111be23f84851f41095e206847d003e02ac0d4869108960a9c154846f00f64aa497495c508721a1c3ba9697263a1f1ca9282b7059a0b441698d6d1b32364c689834d07ae095a3bac0ab081a11f423795c505520a9c6bf842d028e489431b921b04ce0b443ba80b7198236ee788847f1e0135fe348844b0156103423e846f25d210e400f931d0dea5a2c6ca82c9244911be05582a9054e103423e801f08de357e2728b7888df11f46af95b12bce13a4ae6894500e64d0c23b818f0aba1c4c3418341026a1c5421387c9226218dc3b6927d08de172440d4d5f8db64832206c0ab081a019c95280ab081a357ca5591fa9abf02ac2069243051e357c8fd4acda552330475a94e31cdd127e7888f151981103e46093ca881b007c055840f081a139458880bf00e236ec24f8261159a1bcc9d6449f8156007c27280bf162201c46bf9591274e10f448882e50de6449c89a90f909ae127a6ddc0ab003e010420684e5083a4eb26bfc42d084e2b367998f3714a1) (ReplayFast.packedGroup 6 0x2f427584cb16ce01049ab8c372b0231a63638c68a707406c0209382a763029c9d1d53910794da61f481a0a62b019c3b380bd09d6132c5b39369262a414c50c860520b14c569b480670136046405c817b017a13ac2658b67008205ac053884310d64e8cac081bd0dae4c529d1c041014e20f421e9538a6d3019c3b3901b26d2019c05e84eb095a132c5b38041211a4e0e0a89602a6331e9c43c4151908220fc45d88d5089e148c8498901212e1b7c0a8501da03a4254020816b014e20fc46a912f263258649d8536980ce1d9c5b382a5017a13ac2658041203a42540b580a7107e2354b0d912ea03b415480e967720b54c6688d952f22412d9e23e955516ce11f497480670ece4da414782a705524c64020938108fe56f482590b522c7458c52a5381a0a6423485e816b014e458e8b1922ca6d311f4033876716ce02f49d384eb26d211fcade904b25c2447a9b4c067017a13ac23e876716ce4d5e020843d20a64234895816b28114c66ae684e927f211dc38992fc8f471e8ca68530fa84630a28e2c16102ca4052387c70f23894b5e17983790e1e4bf259dc4ad094247cc59d85d0a5ab05e42e74b6796ce019cae1847d2b8a36ec0a3922504ce097c31592d501725944a5452d5859e077cb28947a96cf11f46af470196ce1c047a8453b8a76032c0784b7d89922df27aac16902ca3d52934c1710f66232289cc3bb01e93b6e2d491f4979b098412d8340945715042204a1b8a82286a246c17114550c86313917a824705bc83b40db9dae036a07ec06d091a553206dc0fd1f7e048c7e5816b01b60c8421e8a55112220fc29188d5179a4c3c7ff4bcdaa5e40142d4932912023fe49ab9008943f114422785278c9a148cae5412381b60c8450f92d71ffd036e07e8fbf064201047a581231f9605ac08f8a55256e2104326883910a6021406d81f91fae09fc29341239e9603f47df8321054a010421e82b7143e3ffc37893ad095e1384add8ff91fd250bc0b7883d10824adc44888390245287e07e8fbf064210f450f8fe9285e05bc41f92b71122235432685231db618acadb87a71106402250fc0fd1f7e0c84020828102ea287c3268165256d0c8607e82a5200e0a94190912f179a3ec482e84c1054a49a484a8a55107a212424b9477287e449489c9132a4d3051c96a849701360b5c60f4bcd854a417415b931886430a9482e82b706423ec4794884b11862354a19860126d242548fd93ef224a148c036848f028e4594584859b179a53a49345369a7e654bc8998ea126524492794c2a5107e2954a17909523aa43da190cf2906414d5e3049349899a4ec298cc041087a028c9f788412632500299dc63522f5048e399805f22da034404081e502450c8602080a3108222ec22893ef087a4c6419053238f4e18c4adb53198e66028c4208839263220f2380cb6702de3d9216fc2df06521c0298cd5ff00b24fac1a9938301a1048e0919380a61f1bc424b86270a114b5e37892d58c6a125c28452a580da123c04c92a390b2166a93fc7f50be903f676b80fca4fb0dc493e4df185020c12380c32705690c86020919f27de010405188411176114439988392bfe4fac6f8835306421c04381527d89362f02718c33d05690e660f295c681fb03f4718804101464fbc422883d1082148c454915b11761144326927d1f961bc4acb8fe902da0dc4b1e900525ce1e443d383990806402293ec5230de25a4a718cfff1c623f2c02080a3107e2354a97900501fa3b6c42088bb08a219349f785230992565c2d486131fd2240443c83712012468c3048c549c6303f47ff93ef0a461324315924b1c6240143d384cf201249363018a18a49716a40b99562a447182450c4e598c2a55ba6a2ce571cb21c8214fc4b70ba503f6152804101fa012414f8141244644bc24b8935012a015c036912509b2351484a80a3179a307c41e82d5109231740d780ac9a8b18d428482d705a20a8c6a25223854a47ecaa79124a3f70104796c0a3107a23044248ea123352d1e42488c11d4114461f282e4853f0a94803429b80925ab207ec2a5008210f415b851103e23ca479690071f6257fc58e8059107a21049f7883911764fac22883530e664e04411924b01fa0a6c14f892c8a23033c1528041087a3ca47969007218a3ec4aff8b1d00b2046441e884127de212441c88bb0a464fac228835303ea1ccc41180fd1be244bc288812925864c3c89984d90c3654b489245118a222d1a6f8cb1d0082467ca2c4dd99be21fa46ec51e78f66565cadd95d50d16153433951b58c4e47cca3e50118c2a4042515c42114553d8e30084f6943f1ecc2649597119e0c1436b84b70a4655ec50f4edb8dae522a467c7b32b1d220e36f948a90fb137c2d1818b27b90c163d995ca854b0a94441805b0c9e1394020830502da029c4228841149222ec22888cf2caa397c98e43059106016c32794ab051e0c1443e88cf21450a9602d864f1106007c27788cf0549220e0208edb00b60c1432788832aea3d8c8da816d014e210445d84510c9a098c02584c1092e189c8b2809b0a06052ca7251b580823fa48768065014620f42608497109250fc96190f29ec7016c327888304c624d2441cedb00b6193c18286910082112c7b1816d014e20f4420884911761144441942526ae125ca3b943f216a430c89cc185266943ae02092bc9ec7)) (q (ReplayFast.packedGroup 6 0x32c8ea814725de023c145862b2552572445a80672b862d9c1528041087a109c21686f5093e0a3c15385310a4e048c76045318196023c8ea862b028e4bbc145842d0dea127c167828f16ce0a94020806702ba071405380bb108a1284256882b10f248b43c8969f2149149e0ec818f14a21c3c3868edf0f6a32d224fc42d084e019cae180bd01720b840c781c504be1c3c59d412383ca59a490f85a321e9023e06591d5011e032c7db826700ce554cb58408f8196475406592a9011e051c97789132051023e06591d5011d02de2ca85ab0acd023e06581472552572445a8b67008210f42938123089e148c298862b03c20574053883d113a16740ef84c90b961eb435886ef0196051c24f80672b862d9c04f808f016e0b44748801b2481023e033809f017a023c16e47758eea0b72298c06705a602f405c81cd038a47ca293cb670196051c03392a9008210f429380bb0172048c228864d121618ac16581de8a4f2d9c065814725de127c03395c32552010421e809f0a4e14c40918451089e193429189130c5656dc0f085bb0f5a26e415380b7105a099c42c8acd181f1d742ca482da4820b9c00d882c9373019c04f80bd05ca023e255826704be023c42c8ab5197e1652489c041087a0794ae393068b6b18ac70145318c6e078492a85b50b0614c2293cb6725de019cae192a9008210f4213842d039a071418887c70246113c29389b912260a9ca718eb49373148c8f94527a552010421e8c0f260e05bc17e8cb8824722fc42380a702de4c1a065c52725de048c06582a9054e2d9c15293b68a4f048c065828f16ce0a9402080a3108a20ac91690c486f7010441f88b901421144227815d0a4d048e091826304fe012c74280cb267e4bbc15482a7093e2d9c97e814b0e0a0dec0208315121e087a091cb671372403406589b909d64cdc09182a916ce31f499f8141009216a43098541162a10744ab4c7d808205840bc80a7108222ec75249b98246032c147849f16ce112c686848f13724cfc16882811af526e645a8c7d1371343609180cb051e127c5b38041091e22d46868c7d8082560436b8150937301049c0415180824fbc0518a190a46210430086050c1222ec228864d2b6e1e9c89a412381960aa4153849f16ce048c1318267011e0b44164908d09a23a8c63e89b9089605446bdc17723cd31f67539338937331f403389b90a8252646bd4c7dab16540c35d49b9937231f405d437b8f66132403381370b0a588c98195488247048c13f804b1d0a4bbc06582a9054e4faa091c37b02462d9c806c4c90b521ecc309887882470dec065828f16ce010499f817902463a9626485a925d9185e2d484c90c2e4c621bdc0cb093e4cfc846837b091e22d40a8c28105522d9c03387b302a212b425b85ad2baa02ec46781a106fe0b4c19588ad07890546264804102a221e4053857d23011a1e1408ea486f72d9c065828f211a4cfc15482a7093e0104033809f099226e405d848f116a1a1c80691b9096e0dec0d0817902460cac22883110c9a41dc35e82d31a9d46e6264804102a2029c0ae92810b9a162c8dc809305ce006ca3c84bca50301042918123089d46e6314944aa01b0a3c02082cd201a12dc0d0832b06660cfc09b92210032048c228864d2501407631487a710394036264804102a2029c0ae900d105a173400d858501254036264857d0b16174c04986a923713a4626484bd0d4221e24dcd08d0082132c25681511372029a6bdc09f034202ec2558ab506823a341cc8e90905b132425e86a910f1048e45e88bf1056211c0538123245a4032065c067017a13ac5b380cb04c620b499f8d7a905b019c05c80cb25de0424131849f04fe0b8416e86ef07d20d8c2c293030865032e03380bd09d6132c5b382a5019659e489740cba74e127c98a809104ce019c05e901d09d612bc25684a109962d9c020843d105a032c14092d72746028a96bc0412b021b5ca6f40cb808210f406590f102da4ec2065c049008256049f780a314321b5c29188410c0222ec228864d0d72540c07a94990196159c9ab863b0b2920b624f93150122099c80e804900ce02e405e84eb095e2d9c846938305024b5c14082e3121655f41f483b9105a068408680ee881b0a04377840ca70712b426580410a820544053815d2c9a52e29abc54112014c5699f901d80ce02f427584ad09964e9c5b382a526ae40749c18a190c0a182489a93ef0a4612b448052d7a5ae233a96fc32b25bd4b5e020864d0d56114445f8847014e0574a5c49b9824626e2794c0c52b0d35ee152912f212a44cc82e952f1e52235263ec17b2036473c8494c0f831e303a3bad2a925ae1dd4a544c0fa552019c05b92d723de1dd679194e31d0d127e6078067158e570c9548b67054a051c912826704be1dd491282c92b8a45446bd82d11afa019cae192a9093e4c3c31b87c70d8a360224fd5c5244a45441648d7b05a235f412f826700ce570c24f912f1e2a3c44362957d18fa0ac46c04775808210f405c877525af3a0ca718f1e8eeb063c1a08cbf0ee93a963778ea4981f4c5415482a725d22d9c033876727b64f74020809b0296307c0518c0f05960a044208c5d25ae0c4445d8c53189211441c181f921454fae75392fca7b74c5415482a716ce0a949ed93dd8592307a9edc09b276f3cbcb0b5315a74e4c548a880670ece) (q (ReplayFast.packedGroup 6 0x120c49392070dbe47343149114854306ec03f42018b42011c15b809f04020dbc24f82a105023c540bb87b32b52115a150d0f1054211f49684457898e110c0bb87b314ce152c8ef8457125b12b42e9436fa576441a100c5a1008e08041b7849f225e00d426b843f0146211441e8a49113a1674496415382a6208a496c1770a96477c262923286df00d4051817704fa210441c836f006a0c24027805f22da0204122811916be527a100c5a1008e43c4496849f225e0adca428845054211f401a8051217a0804326898085435214422882b1d4a0a82496c5a1125a011a4c0c54508bd24b60f890f1056e0a841b7c47d14ce441a150c05f09ae00d4a428845107a210441588c1107255c4a3a80810ea619f408e892d05420dbc13c45a1a4aa011c2d09043007612040bb8edf05021ecc4c08a1e9dbf00ec240805f00d2038c76f90bea08700ec2408653117e20ec01d848100be020408c96408b4349542d04b6f89d616a43098b1516dd168601d848100be011c06784d7087e43c40b6937111224f1c95b883d10821ccc460889d107251d4ada850f01021d4c33d852d023a237c2d088e896df16a426485410a6e483c3d68b6e948b2354a98490388fe3e5224fd043215104de1ae95a4808f04dc0348fa5026e118c03480472bce240a023c137008e4234829805f220e4a04939415180a647b20a5c4af0c26156c5224137826e11fc225846300d212640a5849f24ca3d7c23f84d702a1127e0a5849e9ec31bbc7b0529d8dde016a0a5c04102950dee3d9837aa373235446b883f117220e4903948301aa505209bc04700d204dc8dc8f9524d64994940c47d2375499692d93ed11aa20fc52a8f5ea4b71b6c7d851b989064d4401a91b9208104de0348f6d090600d409b9601212904de023926b20fd011e0348137008e496c812906311023dea92dc06920ca3dfc92ac04108fe4952023c1370896011c82151ef8f4e56da02dc6290f4e1324adb93750d71011e09b91ef008e11fc034805b09ae3ec47af815182d6474436b86df1f66185c0a8404788fe011c92ad29d26f547be09b806923de3db290fc64d2b6d47be03480470896118c24c814b88fe135c9f780a31432148c30091cc826f04dc85e80691efe120c8329351205104de0a58137090600e426b80a32b02211441e882b11821a1caab51e98a7a18a437787a7120256dc8f3c5ab2ab146e624184d7087e028c9a895812c0220f436f889d0b3a417c82e853d12013d863d386ba8d0f1b1c9164137826e4232211c0c524b504de0a5905302d6047c01c805f087e04dc053440d8f52108c206868710420a9c1b4826e8297052c75a8f6100d23db401f84c700d246e43d9853d241e2b1c7d551b989ae01a438080a1107e23548c0853d1f661e9c31492d49f5b483c95f87a29ec3131426b806923ce14f48dc8f611ede295441e883f22b623548c08fb50f56483c7d651b98a7a00fc26284d7087e1b6c8dc815d270e180459d51e7887e1c047d891b98a7a00fc26286db154a029c3c88845107a292491c969d0b3a19342e584590c023db47af847d25f5052e034814b1eee42a481090f520c1052e0a5904320fe120c9a89040a30318248b1c6df09f543d6241935096cf120c883488189024d42412c1e5018a0dc4412888116cd42964158ea4a087441c75a805f008e3b7e26b843f01460794422883d1056208c44e815316cd3b062a795b49d6b01a47d2420183ca2924438882b0d3608041c58b669d4b0dc45b34e919906509c600449f80d23db20f9c4810549052e0348f94826f20f4420883910a601fc06281f2822f0d54128406980d24ba424a811700d24bbc0a3806925d2125409b806925d2023c24790fe826f01a49748495026d04fe94d88ce826f01a4131804b1d023a4409b8069011e56b48864137826e023c83f413780d2098c99f813f00d24ba423e952f11aa20fc52a92ef011e019c821814b026e127a748c43f027e1b6c268806925d211f4b3e4e819d0a09fcb09449f893e47ba09fc06925d21254034808f00ce3a048834069a3ca01a408bc08f1de101a6034809f00ce045c091c443009a2ad208bc08f1ddd01a60348117027e023c03381230ece125487f4d8b82d22a12563c16127fa028400795b31079045e02480672b8604e45638fb723d2255ca549265059e045c2b881de824701a40338123092a1d9a542c03f014d048e034812300d2023c03387672b5611f426b843f20fe441c886860526d64f42034c067150a570c04795c900d226e482090ff087e4aa404794e3221935ee0bd91ce80d3013424a80689aab243434b4d0da3ca42b2542d1e5011e2a1403380b902f602f4275808f197341048e7910c950b0a3c82090ad22c641fa537ca6f03f22a1263ecd551a2207e46c54b6783ca09ea59dc0a31416523a566c2fd040126e601f803d2041244e04f82a910ed242e97f90bc905b3a2c74483408d7b112425184b50d7e560c35e477580963a12298c4db2be5127e97492ef0b0a162c13f8263099212b48f9962312021ecc9cf821f0d56127cac24527a982026a24fc067055202e41f482e48247125cb08408f811e032e24b9554811f032c04780672aa63edc13391d52d61023e065862b23aa051c977808f16ce0a94020828b024607840ae80a7108a20ac24f828f245a59a4852449f8196010421e87748247) (ReplayFast.packedGroup 6 0x1c1788bf51cae3974757884514f23acc27e82c3187a305c61886ad050630ec0fc8eb89d673abc41f88d51cba395c72a93a71e013abe9f18ea29cbb1b8c0034e578662001c15b832f055939562318e5327d932b602092b7014605746564e53813e13bc198832f064a0ccc6dd8f011dde120c481919897eb001c7518ed907fe2fd2628c6e91e55311e1ff897a97ff2e2c14a8bf297eb0adc1978325085e0bcc7b44bf3a2ae48b25e5c11f17952fbe6238c51071631924afce2b04963aba27ec2951cc10046008827a800f3b2427e8ea317ea001c730419d91aa4f3c4694007865e0ccc0ce816102fe134c052883d107e21248ad8b7311aa02b499a800702ae1674729895f09ee036c30091e51dc247d4774495f82c2029472984d302fe20f442480ad00ae4cd45b9832f066606744af804d12be012c024847d0e3a1c3433a8bef17e22f445ff82d702f230041e08e570d2630125f7c71d0e1a257c025867508fa0bc45f98bff17de07e472a4e579e0e4e247924e559d5e4e24759495f92c2257c55a4e5382fe058441e84d3109202b402b933516e62bcc715922b1c71394623f80da959b07940218acc9a8b234ca474bf59d4613f4764832f0666067476a8bf51c2a42fc72e85a91a8a120c72b861323e935160b08bf51c2a481c41f8841107242fc72e85a9006a1c7438c870d0e3e184c8fa8d45281a4d449bd80811c96395408c805123d92fd60b0926f1ca200fc050883f11aa2fd40c08e5d1ca649fc3048e670c2e4b7293fc4d109ed394e974927e97eb2fd41b892d71ca52fd61798bf4a5d311fc96ed1e51ca93b560b0832f06660674269817f25ba4ba414080a5107a21248ad8b73266a02b4003815506e23b549948ed2a5d305fc5f8504982ee412296ec16102fe2bcc1978333033a0bcc5fa83711c464b5e1408bf0a4ff4ca472b526f84fe193a8e6c2f505e219a41124775890a036a327c2630ee913f67518ec9239a13f478f95330c9d499602882f105ee00d42a280f501ee04640ae926e8c9f193c7805233a37e389c2418ee0a37f12148df50498f6656a227ed1cd1d9213f43278ee124663ba2327c4ef040113f6932806909fa38e492a8efc89fb01a4327927f087a16a4824848524aa058490392b71122211441e883f0c9a148c415915b11aa4b5ca2084fd0dae565c93e8ed2a5af132430086090b961e9c78452d1907e2c72824c4ef2091193e2778e35237e193a93fcf0724aa3912932c32f066648cc0d08944a46701cc915c71d06624c7a8f6c2f105ee4d028e6cec9013e13bc17a82f7217e4124563844500e600cc01850bf806a2b1a824c069040238aa76fc331065e0c941999198942700f45094b6f85ea0bdc222922a9677111417a82f7009248aa20ec5410839240e0338122883b01240a0841c86df1cc4a8d40e3808e0dbc0718b3b16de1b6c2688a6708fa240c27c4eb5a71a38fe8aa969c96df01a45b78e3521fd2dbe7c7829105492cee59d80e300e613a436d84d12712157c309847d08f6516c27c86790f6e52fa59dc0e306de2dbc59d453182c214c259dc069167638fc46a883f27c538fe36d94931f552cee71a803516761814886400b801648e271ac4850549038e023911901c63ad25b7c05100e613a4222809f1c6914c68ad853081c701cc0348b6f122e038c9c44e358a8a122422f8477296a49448c78031066a38d48c24b6f82c200d4050883d22b644ac298d2f5001e4b72071c47d01c6441a1b7c04700d20dbc29886db16de38fc7ac8a55108a20fc52488d5292654c476f8f9a9c7f2dbc023836f0a621b6c71f9043806a3d5e26285a90a7a184c9078b630f2205745524edf88fa2d7e262853d16be483a71fc6db1c7e00d436d904926a6524a71fca55107e2354a49911e96df01cc1b7891706de01cc274848908ee4d0c2b1853d285a49448c78335034246125afd1d7285914c682985311d692816029930c8a63011c88c811f06de1a44034816b14aa210c43585308c8b1914341453180e613a4986853d0912014ca16934308ee463c320866f0ac649448c2873b065205ec0a69333037d0dbe023806906de1b6c2988a051eae3e3c52a8073107e2354a4995312b323e4a502c0691ebe01a47ce86db00d201cc1528a5508fa20fcadc88d5292514c629890410a62011c87f853106de1b6c26884e914aa20fc46a84f9292611f4886855f268514c61b78069090a038a1b7c0691f4a441c034843d01c656c482985312255011e10080691eda0804023836f019e260601a848300be135c21f8a05014620f4420883f118220e446a95b5010213dc0808353113a04a428985d910ae46a42aa449f806a58021b7d08d0403011c24f820108fa299a100c49f0402011c034836f1302477c26b8e431c7e3ec4935865f0cca3dfc5d7803f26ae560450fc6df1f652606a98890391aa27fc8ef85a18c9a5a7224fc20100d20dbc48184d71f2a010450c95810c12181492d8fb30c2e3eaa1b7ceb50403011c100836f093e01442a58161006a120c02f84d7087e249c90386df107a210441f883911aa0204a978119113a10742ce845726ae44d224fc54b098a058401a848300be249c90386db0dbe20f4420883f226e230441c88d50c5256d4040952f0a9e0464899859509d616a493f920e88af027c5b7436f84021684023846300d212642a08161006a)))) (q (q (ReplayFast.packedGroup 6 0x245e48b80132619387ea1f890a9a1347947bf4c519a1231447eb84dd2186134c85e84cb0b8651ca684cc511fae136485a84d3091642f2628cc511a12387c2e1848b0bdf25149ef85ef288d387e26b90b49a13134485e4c5189b6430a621c6e309a213ea620c5c3287d30fe24b8f7e87b703fc1ed94608f7f1f943df4c3b85fe4df412a43038692035c1814c3999ee33cc3eb8ce4986730cc61c8ddf0fba381a61cc7db0fe637b2619c7ef0fda1f546f14c31809e0c241124c11815631ea5e5c58327cd2f062728e5e96df02f41f980ba96bf13a4ae7410f8a3e043c0664b3b8c4e2b862728506910b305460682bd18152196432888517812316462955695730fac1f2878e956b2a7c55a800700a2007c7774ab5956a014c198832f064a0ccc8cc8483261a3c0255ac47d103e001a54fce61153e1b6c0284a9f89a64fcc4e9c8d5107e028c0029372937b01cc2748476931b05cc09e8ae0816719e4af5405180a202cc777490385ee57d2416d43d0dc62354ac0887f2c610a86024917c81673cac05982a11db2240c02880b3105a010427782f301b60dc4b348c53051e52ea481c051016620b4047c08f01b520b623e800709de503c6dd808f13a62cec9948e6112063a0a150c00705020a82059c0b306620cbc192833323323cac41686d71d921bac242898d000e3ccc9f7852326452636020890e91571eccb4242f585ea0bc40278222905b02cc79588ab237e20b2455c98d137a121445549bd9dae38524c6c33127c922ae7648e6109a60164a02482d8082028cac09673108a20f4267882b22b63bf4806882c9123027c17a82f7088a532a059cf2b09de02cc0198049112239844558dbb1d064ca4481495f908a20ac90c8eb892074ac478f48ab89a6028c42088bb2b02114432688ab09a6286430086d727de148c48186eb23de3cca481c6011d8e180cadb87a71d9922ae455932923f63b0a455c6eb23f64ca430b8f0891233b24051883f11aa224427784e91b7650f2448c00725522c940bd8e83239e3c7a059cf2b01662244198832504d639840038067248122461798e612bba25dc4b4828306e23b62416ced302d249f2059c00705e20bdc059813901de05c476480411db20a54b3440b39e5602cc4168041014621144158eb925663b22416c0070d0f0a0c15040b381663a0c3438ed9285e20f442491611e011a1e14a8ec8816702cc19880a9065e0aac21e800705e22dbc343882d091e051c55c89bd01ae034c448482d852a39c2343cb6f091e2a7a059c0a909de36ec764829526522632046c0690241014679580510166023476f96a91d72048e1988325239a1a1c13f8270811b02cc028882d01520cc41978eb924de03e434382ab1d92023414a896b024520b6059846b807e20b2059c46b1cc2014422182f505ee027c481803100ae01cc7958edf1ca64a0c12286870166257c76140b3890600d40518841107202ca343c2f505e219a4111446b80a2398479588ab08860bd417b809f006201cc02b8f011ca600fc051883f11aa20f446088451056133423586871ca922ae455827f1d7122ae8e68eb880a301440298eb880a301447308033105b028c27ec845105648621e5c4890a7a1162028c051009a3b7a150c2f305e21ecc0ba83ca83070bf468440b39e023b2475c824b22d90146009805108fa120c78084e901650146003801326de0144274848901671c4c23b40519e0200cc45580a3107e235427b883d118210fc9e5889d0bb23c7a003c4ef06620cbc1928333000e0adc27e80b3013e04840c18ea91de6110c4818e4505422ad402980511d7e09a4416814d04962f2a150c4fd030602cc00382b709de048477989031c8a3aa402b80731e0e120c9a892651d11060e00382b709fa13bc05981210dd2060c15089031d5a57742228ee116be20fc46a8e5496bf02cc1508007056e13f4277812112064f8c74a42a1800e0adc27e84ef0166048417882f70542235441f80a5269e2c74051815d1c32389c019854501ed0a86003943d000e1ba4059809f08fa0a842228073274e13a423b8ab5051e19e401980a3108a24744c242a19e02001c3748e550165060e00386e901664e34422883f149223540c18c31274e30cc61c847d05424e6470f949316be38e2150c1830166001c15b8c31274e0c940f8833104d24e3441f88d5108220e44228a79007e1ba474c895f1c56524c1638efd080e13ac784861d017a304402b82a09873060c0598007056e30c49d3832503e20cc4134938d107e235437484fd27da257c1438c089867001c15b84fd09de02cc090923327da3b82618c007056e13f427780b30242240c7774183a71a060c4224903813e240a059ce61000e0a540594bc591aa234c41f884917892fd69cb8001233502ce00384fd18a2001c15b84fd06620cbc1558c17050e07c4144838105e230c461e80b317ea1f2c6198c391022202c61f8c410e4a0d2ca7e8ac112621d8a619ce4d0702001c15b8c1705e630cc1788c31064a181461d8c35076e27a46208c4306de4fdc1ee4c3b9c9a222441f8c3a97eb02cc7268889107e001c15b8331065e0aac1928437186a30ec5fa4e4d910e2124444883f178a393261dc1b901492fd60038c3b080e2fd47264c3b800e399c5fac4d32a9613ea059c007058a001c7518e6109a624f4aa58003000213ec0d980b289fb) (q (ReplayFast.packedGroup 6 0xa9c05c522f8dba1b6c867522d8af211dc2b3522ba5c6562a902c0e92a8908c611a82309253062c49451c9908220e441e8849239147f64fc85f4a3e301b40a391fc9427120c50951ef89ca4eb28afd15f258547b6020929f2585479e01d92a11639478e272917aa3c343c48748cbf21d937961068de4846308c401851cd8f0a1f028dfc2fd03f938fe11982b2997f11fc1524af78c6215863d385ce80eb184c2d4855f271247d4a2d807515ed099e71f80a484bf051c912826704be15840cb8191197e593c4ab4561a44a051cb2f81df23c6105c04a856112ad080e253937683fb080c00181fca33f0dc48744e0d8e0e3832288d6272129021e272808716210fb633883ed0a2145f60fc80c8a2db0dc487c4269866a0c9c1345163a05247428acc79f0d421eb4a9d51538a82492a85ec1732179431e0b090c6a1cf01045634d45a4723512863cb73107a512256ac18102c22b54a2450c580ca3f5a861c76b0b3504c64c6854102e618ac098853b0ace4cc285ec13d131a232431591a703b20ecc1ac90b587d210c2856d29722b250c2851c4bf092250fa84ec61509c61402832c4e528f913c60a384f09d6b195475a5029968e20f2806c53f241d01ae04d809700d64bf228ac2c90a2937961ad95029b1344dc98e911498a308cc6284d8785e20d6c1a04d05841a53a2681c4e50a0134066808d871a0617946c84d019b1234042ee8d049b13177c2f08d889a1b36746f28d0d1bd13f5ea97936325853dfe12580c89ed319540644d9d8f6e36725d1c7d9174524de26489368247014c091436f87160dba792c891265508060d482008d7b110c35e4f13887e4daa783c04f2ccd2d7e2a095f885230a44af349b5ab9a2d7a39bc4df13690c0e39b83029dfb1304a1f4ee989c63c4a464c17311913b861aa950a9d3b001c74e4ed589b2478244cc74f11313b3626d94be9d8f0a0ca464863ac4a218a761c4c726b937ce027933c85570aaca554dd99bb237ca75fc49123753af631394da9d77092c01a938d22a62104004939c95e706145794767891e1d9a494c4d300b24d94a20440f890613542d19603125220f42ef840e930b1b6c4c24eb9887e4d1a75bc48b27353ace00195289d5f11fc8fd4ea9808211fcb394ea18072092c0414e998dde1e9caea89369d2b00d48cf44af895e1ae2206c4bf08193a2626f932c9ce311fca404e67809a499a72fc017245d397690280672a45395e6148c2d0d26309a5ecd11321a61b9c88a484da2c221345ec4e55ac560882715c3f50f8500660108019012d387e5b782ac9bd734346f28de79a1a379a6cecdeb1bca34346ce4deb8faa1f743e78dea9c270fcc1594de78fd2384a686c7ef0fb234326cec7d50f9a379a686c7e51c2131461f98cbe97471f343eb8de0966b0b3c1b09652960f35bc6ce87d31b3d2af681a91cf21cd0aae0a384970c6a026c155832b06d2166c2cc869f8a2e1916a338b7888a7010491f84528557051c24b809b0c6a142416882330d3e1914b3682aa8d3f0f9c1f98cb08c8b0b449de440d89222cd2064c0c9217a1034020803d006a42b48148abd1efd10362068d0d1fad01de03b86448b874b44425440d819242f420690ad0922032485e869f20ca170cad0469f881a42b406490bd09ca027c75e8eb9092254ac29e947d205250b436b816b0c9a292c862869f0cca197c5d793ae881b1034715840d02ca23c4814441f883e0782206d3c7107a10f420690c318a2268a49bc7a7254d179e3d38ba28193387c7bf840d0bce41940a3862b126e05740b281692052428c02495f50a822634a05853b01920c343b592a50ace165249bc5e720ca387c7bf91e5215a103486185a309de4f1c41e883f22b62dcc46a8fd700d242744789029160e05ec4a2890b287923c68d38173131a541446445e79c3e3dfc8f290ad0082103486185a318a218140c0816127fa24dc9e380c3205220f4421883f258201240a0854122b6233443588d502ee23c42f3952f29d2153c23e85969c3f387c726d2d111a9034601b80d09c3f10348618c511c3e431c30191629c3f387c24290ad0b86120c85a930b205211f472690c5081a430c2e186db2926419429e845928161934851816f1495393670f8485215a11f42e18ebd1d7218a429e87a70b96479c22c4d098a7a342402d4e1f806a028c01a840d2186314427b8603218e13e436b88411176387ca9890c49c3f3af475c805b0c9a1144856853d1a13199432f8baf12013106320847692870a5449e45efa48e1ae2206c5ef215a103485e8491188110366848f7f006a4d4c4a18d091efe387c7eb80352c024314628943d09ee13e4441909d0c021b5c863840d2146028cb34883d051e1b1c46093a728ea42d270fc0351a1b3144b4c4d098bde34324a1c5ef215a393468445ef8b86250c23e8e1f23e242f42f78ed71fad250e72a90bd09c618544a1909d054a45ec86249438b52170c72a90bd128640a402082972cd24fbc85185231c71250e72a8943217939560209601218a3144ac086170dbe431a71cc6152c1930fe42588c311aa38e24a1c5c3287e11f44a18c3e9c9b170c23e943f217a120c48b90b4928700f475b8ebb12863f5c722c3df1639250e2d485c30c2a5584461943f128656d4440854f14da41921efc83d109248741ef4e399d424fca70fc47d0b86387a715c16120c9) (ReplayFast.packedGroup 6 0x27604e90f8822f177c2f08c7280f30d740108078811700841ae83e700f310bc258883480430864517916500421284252852b0af208d408b85f703460f9c03c8ffb106a325c7914079a2ca068c16983e70042129410c85790a56128411d8235022e17dc045858f094612a4517847d06ba0cf411c8877240a0e6c22a885b085a470c61c8078834714ac8b281a30e0907aea8b85ce8347068c11480210432459411d808b0b1e128c2548a2f056e0d740f881eb04b648140188315042e1c8c4f741a380420864045858f094612a415b951703460b6416d81ef03e230820f7c35d298246c4902870903dd068e10c835d0346024422f41a39ff600842509165047608d408b82190af214ac5178c97094a17dc25184a90116163c17882e11e46106441a841707360824a8281a287370d7490280312982012c0a642358042022c25080bd05960f9c153839a811708642bc852b004212942509165145e022c11a80711ff617d415a80bf192e499c14789e51c76254e01a9668856b07249b44235846a0f9c11ec23d056908d610c916512a607c411a858f145e0adca8b8cce93cb0f9c11e883492a745942958705aa2e54142e742358432022c1ae823508bf09bc01084a10432459416a82cf05b628bc23e89cf2a2e084c1cd83e9082e576c22f8c948737008425284a1043215e42958ffb0bea2d2c0e481a084770d740708cdc834730e489a41178392068a010c2190b160084a8b950522ca173a081c7cd19d502d6047911480f3325c2fc80db2221008638282190b1604f40a080792a0e0fa40d181a109d64314010844508861262010c0792a0e1c1409e83e9034203840d184eb0432162c862809f004205042bc951706ba08ec9158cd880f31c140109517056e28bc8b281f10206273c10c847d00f2254c2c580b507ce0b2c38280e101d24594517835d16960f9c19e895b10ed02d6a8b82b7145e45940f88103139e086423e8705004201e44a9875f13ca4814104811680f30b3c16a82130172484c06d927c80431c140a0813d01d24594517821908fa273ca8b8021016a0b6c16782d50426096c909927d00f201cc06d40b582061d7c0f89165145e0adca8b80b519da2eda05ac705028204f410c85790b16040c3af80e922ca28bc1ae82f9265e279c1f382d3047a510c5ab8ffb102e1e441cd80b503450e6eb2f9267192e38ec01a839a93cf545c517916503e2040c3af82b7199d254e4f389fd12a61ca469f9379045a282208bcca3195e045c652495393e2279c08b89fc82071c148b28a2f0432545c1ae858f19b6040c3998cef265e32ca081d165145e08642c7858b0af2040c7fd89cf1992254c1f4837124cd254e51789cf22ca08642c78cc902063fec67d858b19ce15e466f85dd2a2e336c09e80cf28861f2c1ee894f15ca14b2081ca2f139e459410c858f19922844507951719b615e466f858b19ce04f4067833503d6510c90287cb00e2068c64e81032a32177c475895307ba33ec3fd8cf90e5e23a2382d165145e0adca8b835d05e2530418a81f10e0a1c2c39187070e7e50848da814d082e04d45e6822919e627be6599379194527964fd8a0f13ca045c4f751b58432459451789cf028e01a423e81a3192b036c64a5165839e5402862c6f30a0d08ee17895cd00e608ec23d4ee199ea023c83f9107221a431487f4cf580d2023c7f84cf383e20adc676c2cb199d33669098498826f057409b4c7183d60882517c15d19a6075409e8136847708ec20c452b8b1608661ae852b062a04f410c82d306ba14ac8d88a2f03e20b6c15b8c709843302460b8c2b022e3082638d51718e2334c667cbd317c22f5c5f481178456045c1aa8729289931c6409876a96973fec41a875d2cbe3404791452b8e92086416d82d906ba14aca608c71026e2edc0ea9165029914aea8b874504320b6407285cf03aa334c5ea429f894e0a7a10cd51704321c8c3a2873f0e9246d4a6080cf01ca173c0ea929f169633cc6678cd919da33d4226852b15ca24c43b087cb0f9a510c1f58cf696972d2c16a8bd49697033c5e98be117ca2fa45f58ee1169614aa94fc5cf03aa334a93fc16921e104be2f2812ea36b08643a4830f2a2e17f44e7835d18e204dc0ea814d00d2068c669929e98e3073c0bc421986ba0c5409e8218922731ec63885e517f90866a8b8a2f06ba49fc8da831514ce273c07080e923624a845b38445043257349d380731225086666981a3192a2f9410c8bd4a543334c5ef529f97ca3256874907f192a3fc293fc35d02820c52669c16902c241da668c16921d1330e3ab8759102d30e661c8cc30fce1f3c6754cc399f21fb46744c99999e330c6688cd30faa45b25b3c29119322d9c87f4c9586e205fc64a527da1d20dc465452678bf2325c87952658a421e3c390524b888648fe355866c9ff71d641f588349a7f0f9c3ad823f106912c6382813d062901e61ae814d01c2162c24c965900f212c42728ffa80f3596428384a900f1117e131835d029a038412d82050422110c6a8845f09121284254858b00f300c403c95db017e361c58c81a099c31f3469c4cdd862a1c2c0664ccb8fa234fa120ccc519921f5c665423b84760902650c0db1fe10906120920499330a447ca4a3f822e1c9451f8760992f325c64c8cdd0bca33aa64cc5e10bbe338264bcc99192e1774650523380e2))) (q (ReplayFast.packedGroup 6 0xe7c1d9838100d60fac2e7856f0421073e0b2903080d700841d881cf040a0c2403c821b0e0a022c1d982f10b9e16142f8806a8823128c2e8420580420ebc1d88bd4839f01e41ae8141115903a63c78b6a81c31d64295408b80f2022ca7781410ede01e404594ef01c203a42c582130b0208140e785de840b0d74045802100f2084c0ea8629040a1044a77858b0ede1d2441a871114ce19d23b7c02107660ec41d781d50b020d7403c86290116084c22a871585b61dbc21b45f182c205947364455853e537a15ac92f0569022e01083af0762022c5ea422987ce0b4c21b408b80420ebc1d98c2d011609a401083af1855022e01083af073e306c0458021075e30240a78228856b0d543b2422980420ebc1c0822908aa30ba114c021075e0ad45f8408b8b0209a401083af1a1e360c1148d850f9a022a114c58100420e7c1d78d61056a053c67f408b8b0200841cf83af1ac209a46c187250452022c4a342b58be20ad2382c079028253ba134c58d04d1177e22d843884d300841d9826901d60ec42e7426980f2163c010835d115a09a42ef814c8d870fac3ff84368bf31e3c90845df843653bc3ab82f100d610543b5426984d2008228dc78722ed1156397877706aa1f34a7b43c38d8627cc3084269884a1daa108cc23185a306c6128269042230bc4a085dd04750c2e2738498860b048486a42698fc61f446d14211985a306c61587252a35022625c84b3006101e601083af042201e40ea830506ba022401580e10c52189c30980cd0e161c5c8d7919129fe10dc37e83e704d1022603c8575011109a660b8c290d9230ba044c35d00f207542c0821101120ce451b82690c5210da134c75b03aa01a42c583c31d4e3bc478290eb1cc90226010807903aa02241f5821106ba201421b851b05e2255c1d7835d0282162c22a408980420ebc108807903aa160451b83b30c020c141fd835d02320224384830b061a162c31486270c26032428d84370dfa0cd434183c30bbe31ac1348bd88bbf177c2fc451b80420d7403c81d507660ec42c081a3042228dc186858b0c4e184c1d782f10822476c23a851a8bf341fc820910d0962217a2efce5728bd146e7708bd5238a12c423f8161211912c683f838d82d64102044c02107660ec403c858104220a7c1d7839f06ba0bc41c68089028246ba134c92122662b5484a40898e2a112438d804b10c612c404484b90ba5084601083b3076201e40ea8581034618041d7835d029a477c31486270c260ad4108843707ce02fc134438d975e4992108c02107620ebc03c81d506ba05348ef86270c260ad42088601042248cc134cbd502c23f2c83f8f6d212624a48464211906a46647918ea7217e3c52102c269086d01e601083b1073e0ecc1ae82f10b9e4fec075851b029a14f429985850ade07242098425019a177c1028211228e0e3419e8079039e192caf145df873e109420983b10766177c1c6cffb106a17e41c645df875e2edc212841307620ecc63880330bbe1744b5d84a108ea17f65b38c1e8bbf07c425685a91a7a02ec5bc8475022e3c748028fab1e422d9c722451b80420ec41d985cf27f60ebc025851b04ba31c228dc02107620ecc1cf82f11ff6146c0e4841322ba1094295d65f0719146e01083b10766173c9fd804b01d60ebc299851b097212cc2ce85ad0b52033404488631d4e3a1c97b8f228a3700841d883b30b9e03ac299853d0ade3fec9fd839f0ba2128425384c10bea1e3c0258021075e046406684b110c63bc47538f151e46181456a44b1894612a4044c04b01124aaa182c021075e0ec41d9959b060a13242c085d088ab11548d7445f89ba4912087c10f019a146c2c8445580962edc04b439b898627021c6c7570eba045c793839b0719106619e95d087370e6c20c814f17c61f8c5f5441998b61f8c62a439b97fa1f8c602438d97d231640a78c028483128c25a86c083d71214ae041cf8952128c1184079897612d4118402186ba008403c8335085e073c09e885a839f0d740108079066a10bc0e781d503d508e63b985e107c61eea11ac5e107c653ea114c38d2a3508664f9860c826f27cc307408b9266545203cc0210116216c10c807922ca04dca8b8be10e522fa210cc8090831085e03380b880f300840458229042e459409b807907d23fec4e78be30432117c5ed422983aa203c21a4217826e45945f4408ba2ca04dc03c83e91ff6273ca8b835d08aa4cbc0458229042e331c64d8cf119ae33bc67185e1073607ba10bc2290116459409b807907d23fec4e795170962085c1208235020708e40818ce6842f545c09b91650452085c258c7270e66336a10bd517139e3fec03c83e9026e45940458229042e2f6c10c8be908bf07bc5f6421799aa1ccc10c8216846b33f411a8ce903de33e2114c08b06ba11549979165026e01e41f48ffb2a2e53a42c7857b0bfa17e464b8be52219022e8b2813701163fec010822917ae2f9c3648bec83df1f5c0f74455826e45945ea4419827a10d21cdc7290e5e33e211dc94d07b908e63f187d119f508d66748c9f0bc233f2114c1d52c8908665f18bd10bc22fb210bcce7198a33ac0f7c76112960f7209bc021026e0754314843483471284496413782ba022c0109517026e10d42e787a7101a0a24495816921961b7414b8d48826f04f409b41179226045c60385dd17f5) (q (ReplayFast.packedGroup 6 0x1046208826f1d920cc419783250666466404382a50902398c78044119e2210447644293854600fc49e426f9d9201a41378ed71cc109be777820ba3ca082c137832506620ccc1979199010e0d74149446b8c46549a149c4bf05261244271808720e50a4e7518e6100b23c7c961884b10c254ac98d8e8284df12fc043846a84173b24198832f064a0ccc2438f11233200d424f826f01924e34422882b0526001c0439591274e0b9478f8e53085a133c1058a16893f00d402880531122394cb0044879d9217f417882f71e222ad454f8487282e187424f848302ca39e230ec2f105ee505c24f81651c9639bc48b938d2a8e39fa24fc1651c31121e7648ab5090e2a7c050883d109211f402886910e3a1c34198832f064a0ccc73091990cde134c02c8b73090602b478f8f0102f6187c9c491f50026129422e44938c3a2b72243c035007e3882235c49122e50d7631a84910a110b066ce8deb1bdd021e160808710ee021c13442d189d618640ca8b42810f1a44168809f05821c7438c835d059a0b5c9d3846b0de62c440098f331e0210fc243827d1d021a3c76c84bf010e59542ce93471219121e192833106660cbc16082d100d20d742359199006a0b349d38f010de63ccc243869d1dde1204b4644878d220d74235870d0e3a19bc16882c1059a2c4400984bf09221172235cf1105a20b041ae82cd274e01a4198832f064a0ccc249435d8d220b04168806906ba1bd42358711281e0a9424f8e2688d70b04168806906620cbc1928333090e11ac249ce53093e4662235c71308d5121e1ae8f1088d712244de435d85a213943898691013e1b5c38e87190e1a0d74326866d088612fc243868f097a1674780843f268e35521aec3250e1a0b04379883305a21394034833105e256bc137846b06ba3cca235cd971a3245f46ab435d85820b440348331064a139417895af04de0cbc38c86f30f860d746cc8d5b22fa346a1aec2c105a201a4198832509ca0bc4ad7826f0f721f5c17880c91e3e185463e42d185821c7438c870d065e0c94168835d0de21bcc38987c3106611ac327866f233a3cac799869d1b2636646cb86cb0fb2351c1698d6c88d70d7416086f11e5611ac1518e6088d70b0416b82d9059a0d741688713065e1c6437987c30de201ec23581f1009609f474084bf0926116c38687190f6a0c944198ed90e0a1eea235c71d0e1a19bc8ce846b0d3b1a74064446b864a1c344198db51b8637143ec8f3286bb11ac78842d188d60b4472d96a71c650b4616087190e1a0cbc19282f305e21bc437987c31066217c431805312120d7470a8e4705a20b3416c827d1c461ed43cb82a31b7236b41c18db285a30b0474282d105b60a8c6a18d4d0fb2352a1aec2c110be218c1ae864d12121b5c9ac4909858221de3788f2a90c70b043788f2b05821c4c198832f064a0ccc7778e612332016400f80db1d4611f424091ed1e0248a478f485f86620c9419783331cc246644af8b1c8e230b043798f1088d711ac38882c086bb014c1ae82d72bb11c4655a80c888d711ac7304411803e001a160c32f0e221044272833110ee0cbc38884110662217c16047ff880e349a160cec910c60c9419882710ffe084438888630dda0b0479948ad855a02fa43bc013055a02f2160c32f0e321c4443186ed0f863b2416080c88fff1ffcb12486388220cbc19882ad0e22139405f87190e3a1a3c04f84c1010e218c19985a903424f94a5588770dee2034a038289196a3b6243bc877280e1bda43bc2f305e20a246a78e2321e63b4c58e8f131079218e19783330b5206840bd82f305e205d42dd8173038a0a24a0d90f3239e39ca42fc2ad295520d624589bc890f121c4de40b1806a02c4051441188223b223ffc6ad1d09104638984108f7f2c748aa916a88230cc419783250666104473091990b864872208c711296210447308f0117fe03223ddc2f305e236a46d7838b071236e42e48cba8e0b0bcc17887bb069a1efc6d68db31b9a37241c1872b0e091efe1a682f305e21efc6e38db11b5608b41c3873118751efe17982f10fca1efc87c83871b4d1eee68e8d1f0f7e3482382c22d1875104638287bb00963a14356864d0dae39842088f2a8e0b1c4436b8331064a0914389827129623b2473087051e01178e14c84df269902c687795e880171344366884905321cdc99380b1058a53543b983d70016178ca7694888f77012cb12476f8cfe18f448488dd0cb91d2620082c485430bc417b82a08e233c4402886910df11c1603284d9298d0b0636b8331065e0a5ca6982ad1a0e348c8c186b1110e34843e982c08d3b195477745fd800e3c422f9c9a10a571f644cc44a9a2ae5042208c6970763243448a9183108e3acc051435d80a65892134c0511e2108467bf8ede84173ccc3018f1e821f134c4a140eb806a5602070c0352ce5022e627838318b5022642282051492148cb23869c80f317cc1fb81130f8a1c5c2b3406b80b2134c0518e9523924a0a010c06b011609a403c8021075e0ec41cf83b306ba173c9fd80eb0416086c0a685850392104c212810f01c20224208821081c3173c29e82f109525aec07092c716ce14aa2efc7e304e514ae6298bf9029e2f7a254c4ad0b522de469e852b0b9e14f417892c70bf901ae0a3806a8423174425492e2840b0104ace406b8042022c13483af0762) (ReplayFast.packedGroup 6 0x13c10d85650f3e1e9c1858215002e1f1487c8bff0b6617142de85710c561484a4a85f104712ffe6198d9b1ade1fc46c647c59a9e17143e2916d1aca342c15f8d5c8f8b30cc2008d6e8acb11f43d387b305e60c94197861d056e2ffc2188e231c8e1004a32430b86161e9c19782b0861715943be87590096006c00a86610cd21a9435a8741292a0c2c602451b9fe24434856904084730b9c11c90ca86171d6428d85af061612f22b2c7a70aca1df43ac804b0cc219a435286b50d6e1aac3e2832f292a300c60f45658d4a1ad400d80150efa1d6402580130cc219a435b87a705620cbca4a8565183d30163d389629807006c00a80130c9e159623e83350b5e1a0c5b3856508f12ffe8f38eee92af38cc8f38ee48f031d743c08956941303d450494e897fb19cc13f866c85ab0b5404d45e38dba178c14c800123152fee8af8a5497f310f44684bdf86ce2f7a3fac77d0e721fd43da4bf18e4a2f963b9879a957b0fa40e2842e953f035c2fc4a2f86c20b6c4f44a1b8f9a1dcc8a649f987f61b5c15f8884938f2abc3f28aac8fef1fdc15849a781fe0f544e242cf87ce0b3c21b494390122422477c0c904fe44ba18ec101063917a647785e8875b0fbc1d648eb877a379242bc3a906ed20a62d485d0900f14f42e746ffa806029234fc3570fae0404a86885710ba46a449d85550dfe1d8a325d2c708f5156639e890886471d5419188eb0ab1030696c80c08c8b46dc09445f98692542229ac0d901aa26ca28bc9312755142e1ac83af086110ae6ed8df5070e374a20fc4c114350f163d384c90dde09fc94e86bf2baa199c94d853312010e6e1ff816d230d0aae14a82319286000c000827722ae45d2088c29521a503f60888147092e026c31a80fd232614240ef82db17c6021cab4842b23b60254025826b0676399c0ec84c307361bb49b08bf10862159c1da83b90e161c6c339958c8223051c24b809b0c6a03f48c9850903be0b6c5f180872ad210ac8ed80950096044473381d902ba1b5c12282ab08720a1c6139425046255448704231a16e497c84f4111828e18d424b8be3013603f48c98509010e55a421591db1cce1a4431a84970a12051c04d80fd085645440888497028e18d428484a501fa077c04d919305b62f8c04391db012a012c2859305112e10c433884c1101a204c3c785cb0872166428b853f0c961c82088c1470136077c16d841e81fb18d424b8509094a051c04d82ab0c8a2a7c5f896970d3e044407e826b066a069a07ec645092e051c04d8635153e14242cc8bf12d2e044425280fd22a2201c2c9873d13f2021c285930517c620a45f2878f0462192c4d34231892e18d40a38509010e026c3228a9f0b322fc4b4b811117c620a45f28231094a1a7c40981e102ba201c2c9852302f61934109820f078a506c2298dd1157908c624b81470c6a026c2848bf12d2e166440389f9153e164c043850b094a397c5f189c7088601348ce8e670a6a08c48ed826b17ca17e2088c33b17f6044234fc4e323f9191624b81130d3e1c2c322469f8c6a125c28484a5145e1a7c2b6880717f12fee025826a97f3130496d4bf3892e3bf234fc4970c6a044c0a3869e945f044c31a8497028e026c42c869f8d3e166a511ca2f144510ae31a84a5066a0cbc19c833703be10ac1f58bf117e61c2c28b92a297e7159ca3385fa97e3164c4fa859897cb0f941f78cb097c71d74b2744a5895a12942814075a73601d25f0c7a906120a0ca4e4bdf8466218a5edc2830d752d3e8ef8b4f0a92452a5ebc29723d511563d98454827f0a0c09f459f8b3e248a2a6c5ad0efe174a22ad4df0a9a11520cac19503b52f4e269931697a337fc70087e51bb92ede29e96b296f318c4a784b73a7a64e325abc4cf0c06282e0518a0b24692d2e36f90e2967f148c2fe441f884a1bda09accc1026a107a56ed5e32bca14cc3d144738eba1d6c2394ad5803e43da55ace071c121f946f14a9f86ce0da42cc4a2f945e35cc3e68d70945f1f643e98da0944736946ba87e51b45283e3d98454941344e407849fb8f421afa3d7c7a1050609023d0c7a10f5e2daa4f9c7450629243e02087b3121e1ae2072c0e52981042e085922c93df08ac15c825093cf0f4c52c49e5897e11624e7c37f078d24f616680bc84bf187c12f44a989a60a8c49e8003000212a413b43b1876245aa4e0c54324c526b61518bf32821257e72795cd1d3516be27185af0979255e28e94948a9b12dc2a692f092972dbc0d04941a9ae028a499c64d24c524b632693129253189c8f14913ac62028a486d3e10175223e05e806f05c2576c5e6423997a62f9c15f8bdc836306c43e882388b831704aa141ad86a206b49d041b5836a2962097c729025e223c3b1431f836a03543f28a59063e26b2484c365106521de388804f29d1218e1f9960e90c31cc41c882fe86070c0c59f831c90bf16c42fa412d820204b23ddc7fb076610c2388c73f29d51c1639f835f235d045608a93fe8d3b0ecc40484308cdf1ccc18185578cba23fc449412b8202143406b8557144604aa1d6c3ad11f1193e8e689630d7d1876105826f1ddd17f63268204893f120406d4487890251d2208c4d711a109be208826908223b2413786351e56021c284847d23c6036a137c48709ca13841378ea30076398495e8f00890f021c14e40e781ce0532137c26f1dbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ac020801b2a6a047c7d080692a42438c090828329a642e22ffc0070892111c2228f091e161e8c2ae8475282620f48ad84b3094600b42e98177209e4c6c7d691228acb11147858f090aba11d4a09883d22b6001c25984a30892111c9f785230aca44743d185d325ce05dc891931b209d15962228475000e15749f78523282620fc46a952f22463c2c784856488f311e4804855d21d611d22dbc4b3095617fa2b2c4a3089200b47d640b58dc65602003c443222a001c25584a30aca1b5c31c80b50a0a11f42248445227e596401180db0176509c23740b58aca1b5c00384a309563c3c01180071622159423c90f9016a110c2db847d0d6a42047cb8ff52052521235ac47d01b618e22dbc023000e18e458885650dae11e487c80b5094612ac28085b70d6a036a2dbc4ab09461b5c28080b5088616da35ac4810c363dc47a78faf00ca47b22dbd0811f2e3fd42db805f107a212430d92c3222118e605a843521c643e4623855c8b6f5214a098f968acb18e48718565132a110c16b911501b6006c011844508fa16da31cc0b50c72425a2dbc0972acd1596352899488df264436289a0800f11148939131000e11bc31c90e30886394488a446f816a110c2229089210215948fd8fca800f02d484b9131016a43e40b680070b6e438a003c443088a01a435280070402440a003c0a5108222ec222804108de114415280068d4b008c255893c800f193405a80070d6a495472486a48d6b12d4224802909561114785927b22511a9625a8449005212ac93d8fb48c7343e405a82b70b6d18864fb839523462c7a2f8c3ff212d17063a583188b6f10d46234565816a110c222908908fe42022aec0b5212d146e37195a683f700340fd44e188fe13648b193c688f3111489340b588ea15942ae84e121c611e422180b50a35164625a84a3050227ea2b2c4792261157623c8443088a1574237910309063e5a2aec01b004648f2290c443088a2d9caeb451b8886111423795d689c311e415b86fb2c3a44c223cc0fd1f6611e423a8635094612ac281847d09c2111431a84ab003600b4011802f29ba111c58880bb26de063c8e191350ace26842ee898688f311e423a44e1a1c612cc2519009243a558442544798c6a12ac8bd801f226d11d6221911488e313fc72e41f782020d5c0fb8762879713141e54379a772049a185c6ed0c4103b62e580ed0ba10ace26186ed05650b9eabf93c2856718e457042399a761774697421b8026005c2ae8521095a11d20c6c2390f3e1e9c027804b0036005400b86610cd21a9435a86ab0c9a06342d4909d097a139c5b382b30aca086ca4a426982de410210dd615257d06360c685b704721e7c33086a50d6a1d04355869104361d6c173826908e21c4c1bc42698036005425e850104d22eba173d4ad043706342db82e70f4e1ecc18586690d6e1aac326821b009e012c28d804f256e2ffc95c4379ac2a1642181d10d220e43a47ca911520820de487f421b84721e7c0098691043611dc23c84e10eba1574134949484370b9c027804b0cd2146c025818d0b6e1e9c18586b70d562ffcab3418d8b6e0b9c11c879f0f4e0c2c10d804f0096006c0198015002e198433481f10d4a1ad435b87410d5619343ab863b12120c941b59277175e5254b0a859302ba12f495f855d0996146c2f88781031a3fe42e08f9c831b12047d98f4b1f56114c03287b917f6495c6478d5b031a0c0a3c0cf5f0902412a2f8cc8b1ad2354c6be8d771af2035c3f9905e8a37146c7ca45c1a15a447a2dbc6130c4e16f42e282e704721e9c3d9830b0436013c02586690d6e1d0435591a30b82353c315890913b6334c2db8bc927e117068798fe91f1a42b481c45b7a346334c64c42e78472006c00a86a50d6a1aac348906505ce12f42e082690b6e19843a08781175e16563ab859085cf1aac11c90650f3e1e9c027804b0cc219a432684e916ce159417382b32c291596348805112ad0b9e27486ab0472419427587a70f6619a40258b67009e00cc32682e721f244543e2905e85cf2d9c26582e7221a43fc88390e91f2a41041bcc60302de284a173c4511176235c26592b702ba5afc7b191f285672d9c7218ef11e2a3cdc7438f052372220a11cc04f0096006c00a80170cc219a435286b50d6e1d04355864d0aca17c411c8379097a17043c08baf0b6e0cfc19695cd093216548f7814c8473193435586b70cd2012c2b2879f0f4e1ecc10a8017180a12b460182390b7a18ac2b88521292a0cb419c833d08660b9c15942398cd2012c60284ad0cc2300c11c80170c9a1adc2b2847d0f3e301ca4a961524ee14840ae854f0aba213495b90fe909b0a3c4268c2199423f82603c3391c61301632686ab0e821adc35a86a50cd2005400d804b0aca004c33084bd0b82141c3c08baf2b7e1262601c7b304721aac35b821505c2432c3d3821b1806171431584352346353a601c669009608e43d386ab0d6e085417090e3002e19342b285f106162ffe5ff8c250fb61fb46d14bff9b36367c3eb8d8c8f8b05bc95b437989ca13a424c4239856e005c32686ab0d6e19a402585650be21e9c3d9821506f2468c19382392ca616ca2f8c79f0cc21d043ab8583292a2ebc2bb852086f31ecc3cf83790d6e0adc35587a7042a08e42188329055a16ce6148c090576305a11cc7b30d6e193435586690096) (ReplayFast.packedGroup 6 0x441a15fca65173a45f456b425993da0726221816120fd04460888259088607247f8829912dd072601187af0223110c7778ef1057e09640888245059a0f9c32c82ad0652301c21b81c91f2a3dfc14189688393006c2558b250392488232cc2cd055d0c6e2248445227d0afe15f897a84b30b3422190d284a7096418d82528c4708b453842bf859a110c15f90d2872b0e545e387df17210e563f587d317290afe003840702220ae432c83fb059a110c83f82bf072a2ae429783f50f8e1bec311847188e22efc3f88b90872b0afc2218007080243a408882b90cb21dac33986890fd60e52339c4b50946112422186bf0d720a0c33943958ed61a941ca89728d4b16341b58aa710661c1c71543958ed6044412284430036008c1ca85830afe026459789c900fa3e521cac443003600b407a90411306035c4ac42bf800e100422190e902220afc32c801b005a15941ca85170ed61a243f587d315b62e542bf858d01ea2d944eb89e08d132a4c56b86ad050645f45ce4659859a001c2218ef11dde434c3d0840121d10e563ec8395152d145e5e187d3177d0e563f287d9178e1ac45dd42b187ee0ac219ac007163e2c6c3e687e31646509c58542e785460a5c7ec4241848243242039070848310042019066847f01447724111800e0b9c0888335072a0fec1b28361048208fc5324395800e14bc5fe8a61149a1fa4532433588863bbc7788a0c848329841b08b1682230b3422190d31dde3bc4003833502221e8435890e9080229d2088c335022209041ca850baafe1a921cac007133a29d41a1c7e51331044619a82e702221a4400386ad06860da41ad89db072a2efc5ce8ad70e5618f4285439585ce0cd4356834306d2001c1ca847116361f8c58544718fca1fac5c64395800e0cd417386ad06860da41ad82cd0886434c2388449088e100458d8ab70f9a0e541c58b2313ee2b7c2df874d236511c6003833502220b9c356834306d2276c1ad86d7059a110c869869121d20a0c064826d2aa23fc42388b0f0c7a2adc58d87310a17196446e851688e30b3422190d3000e006c203907f08e21bea1a1c2e706860444166844321a61a440038a5f155a29345328a5d0ed60dac20087eb0c7a1cb452389ab14b619642bf890514a6154c1e7433585ce0d844b242e782220b3422190d31dde3bc400382e70f4243a420083350d62290453a8a87166a225c53586cb152d0cd600382cd0886434c7778ef10f4243a420083350dc22c5a19ac44321d20b34869800708620f94370837115e10b9e08882cd000e12d425182e7142a1afc35c86390a5e142c19a8c030d11142e166844321a6111487f801b004612ac01684370a16074c0e681d501de02ec8208ff102ca497a173c2e712c91ebe25580bc85cf0b3422190d31dde3bc400386fb14862abc54d8a9d080243a414187af05ce288a557c2cd0df6290c55780fd04d92a6e2218aaf059a12ac6168b3521d210c48cb83e907ca2c945898371153530b62218eef1de212d47634aaf859a110c8698eef1de2001c25a84b3088e41fc2038a9d086a10dc19a83e504d61e3ca4a87ae953b001c2218b23163e1f443dc8b0b0c364432521c443059a434c0038c27148641fc5178407052e2a72521c2cd184e110c37d90d3185a290c14b8aae985b225cac49642984f0fd44344a438886008c2558a430532309a521c007153a1fac31a8aa68d13297c1f383eb14861b2c534423f8fc2298a088c449088a08dc344823f1486110c166802309560444613c0bd1fe1301e1949194980b11242228b97046e2972601c20f04d52ff61b48a1497931d643be8b6a90c30d144304ab9938e2a72556c9fb14c91af624c858b01251a962248443005e006c9e186738e7619ca166c6bd0de2110c22282cd00d21a9424c8b6714ed0b362218b1312d20b344b747c58b1e024a35ec7c5089212d401484ab15721af493d47c588863bba35ec0070f8a1af455c8447155a525255cc4431de12ab600387c5096a128c3cf86be85cf00bc00d82e6843b55fc10e47c58892110c5fe86b70e7614bc55c87c5155a2c4e1518ff0955b2aac55687e1155d2ae625a84a30d7e0b2c2974a15896a128c31d88330e761ae2509c3250e1a20ca506c4b50946112401484ab20e9276e4ed8ba893f729343f28a6293b72e943f28b1292af2ea44a3cb7b08ca43fa49ec4b30946161c2c685ca909b12d42598365157210ca297c52f176a2ec43f28b168f8b008c25582cb01791e0623c89948c7318e45c68b910fc22e2235aca15141a1f8450846398c722ed43f68bbe8c731f9c3f18bb08bff2b143ef8ada8abb15743ee87ef178515962b287dd0fd22f1a2b2cbbb0fa62ed22aecb230faa2c6a297c52f163e1f8458d452f8fde1fa45df44d98fde2e3223cc9990fc22672003c00712d111d602083bb852a4aba1b7c4d9055506fe017801b004600b4a6e4007837e150423a9413108222ec0df8523290211f42b28e710aba05844298041000e128c017801b004612ac016895d076a16fc4bd94dd0a0606eca9a9056837f15740b0847908ea504c421886b000e0e0425984a3004612ac05d895d130605ec1e083bb076a0ea42e5899d12e625ec4bb86010e5e0d141b781bf128e14bc1e74565888a17fc2b28541209d15962ae85ff0a46001c2228f091e16159423e847908ea504c4208853108a)) (q (ReplayFast.packedGroup 6 0x8741e0815d08860efc59187d7161616f458280d9059a40d41c4862115bd0f0622180871de62c5c373861c877f1df43ac84490886111c3d18b6b0e862c1406c90350712407c56f43af800e11243f887d90fde0ebc2de865d17121d643be80872c290ebe10e815d000e12cc25184430b9a0efc1d7903508060e3c1c2901315b62acc30c8a3a875f0ebc8a4901f0782053c55980d915cd0f0650e80d9144d0efe25984a302ba173422484470f620b341d78759229246cc3d18087146a053c57843af96ca036456d42cd8892110c2238e770599094e003821d03922c6c12985bd16ba04442248443088e0bc41d38af5070a0ebc1df89d901aa39dc3d19034877f1d1417884490886111c97987a302ca39da1d7c15d003600b41d780f0874f1d143c183a70f690ebe129844315ea0e141d7814f1472072e0e5816120e10ebe1de8a8e84a7057425984a30cba2e343ac877d0af6021c5b587430b9908761d7821d04a607c433a81c90222001c2248443077e19b4383874107822b4c5df8517068a21847158893138e2cc44f78aad041e2a3a1e0c1110886001c1df84490cda1d0435a43bf875e0874129867512ba07240888007088600bc00d8223044a0efc1e0852f08e20b5c37e90d30c5e101c83f43c18fde1fc422185c507822e2416b879321d10efe1d78253005e006c1128223043a19d44ae8111000e0efc2e283c1171a15ec16b8288877f1124222825300360ebc0178223046e08745d28b9b0c7a2b4c39a81f10cea2efc2ab8860875f094c4ae8111000e110c017801b22260ebc1df879707e2395487443f18892110cab543bf843a04444ae83bf0ce90ebe0888007043a257433a83af04a6083454987e5151d08761298111005e006c10e8f47048311242218638843b1dac003821d0cea0914328957f04a607c44ae84790fd21fac1f8421d89b2094c33a80070966128c22192030ed6216410e873d05ae172c315824089b313644ae825302221124221802f003618e472a44d984a61dac10e827d0c7e044425984a30cde55fc33a800712ba18fc129876b08f21fac3f481f107e32b3c5c48b990e6a21842df8573112a2d645ba88e30a1a14a210ec02f00360874112425392ba094c1f894e902ee1c121f8c2530cea2574088800713321f941dfc99d075f001c2e283bf0e8a2a0c32e42538cea25740e48111000e110c1d7825307e214bc23891130e9a2efc56985170f2e2a3c32c84d9214207e43d78aac89b3110c222817502ee26e426c89fb03f2429c83092bd1f9d1d361f8874c89b30b5c14343f184a619d44ae80070b8a0fc42bd84d9171115ee3f987f117610fc6003867504a625742e2865d0eb20ebc0888449088e021c3d183f10fe22b4c3d081f90af62a3c3d7c2d705191e8632e844321420e0c80f8af487e3001c1f8865c8f27100486943f188861fdc1f8919f15d9197632e8b950fb22e3232ec7f10fbe2f0a2bdca5b0fe2298a129c67512ba044400382530b8a1ce42bd863f0fea216452d87df14d119464ae85c50cea001c4cf8a610fe6296a31fc7570892111c2ffca130f4515ee129873912ba17141d7864d0cea044400384430af61c6475687b5078229ba2bdc7390eae112422184470f462dac3fa87830bfe07e4850838315da1f7c57e4253875e19341298ad7057e1cd433a834512ba001c22484470c7e16fc5b087a10aca15cc5bd850d0a5223942a98a930af624f48d989dd15f20e0c1e7463f8966128c4fa85ca8877160c2e542538ca2001c088844322261e5c1d7867512ba25cc3968443087611140fc90a7214221840ba81771126418481089b911fe2cc420380c5014e1974129883d0c7e50d2328c3af0e5a19d400387eb0fd225743288acf171215cc2df8b7516b2143429488e50aa64e942c689d48ca30ebc3968675000e1fac4ae81110886444c3c987a1148e296c17485bf0ae6294c52b87550a1a14a446f88e51246154c32888608f43044425984a310b21cf42e586270dfa0ee616b8968875f19d44ae8111000e1e8422484430b8a0ebc4798b810fe22e6a1d7c449088e1d5c1dc8b810fe61f7c5cc83af173d1e864c78111077226643a6c0070d6b19d4344c7e5133919d60e4897a8cdf216437e873d13bd196601184ab284e02ea2bdc443003600b439e8b610af6277450489d68af7112422184450b1e15ec11b895716810ee62248443077111e60888449088611e431cc73b0cd911e60f8802f00361dac11184490886111442c82370e7a2ea423c858f0af6251c5a04479973a18f45b08ad70cde27721dcc73b0ce90ebe04387a30fe90b3673a87a284b30b6421a41d58efa25520e4c111000e12cc32c86890392075421086fd04b225a41db96ba84b30ed41dc81d3151e2a4c3f18a8083ab19640ea83b512d107560e481d505b209620eac1c90d1219640038969075e0edc221801b005a26644ce895d0f9a12c44d080ef06c627a20e4c9950cb207541dc81c90222110c5ec842104b10756344800708f22a2c0e4c6890cb20444003801b005a0ebc1da83b70c721ad416680ef03aa0722166c4b3088612c4b5d82cd13291cae31584b08d130d9431d865912d20ed4484873d094612cc2e94505894612acb2c85890a09196632c868905b225a2352c449088a1a02344c1110ce70a244b44659800e044422189950db2444a166d1130dca) (q (ReplayFast.packedGroup 6 0xafc54c89af0eca24c45358ac1076a17e406989f0857f27a419483eb055907262c089e0822303dc088857f039209661d4858904a50726088857f00f20d943ab80ff013203dc0e4884d08660cbc1f58b6b0e76162417441c9822216240e4422794de29020e4c1110afe01e404c80f7088a09641138c6f05d22d9456d957f139615cc2c68a69175a2dfc4f083470391096607f807902220d94361875701ee0adc13785910afe0904129c98f12fe11344c14111822201e20dfc22b045a2aa207fc07901fe12cc25181bf0afe074e0e985d2843b02644d041f98966128c0ba85d0837f03fc088c5590966128c2e5407980f225ea07fc07912f6001c4cc87e3013200bc00d8023005a537400387e3022207344b089a1029e03fc4bb4111837e074c4ae40ff87d62b0a04cc099133a001c3e6899881d312d4259833907ca03a204cc7b7000e087404c80ff0afe044411381f915ae03dc22285730b1216345bd8b4113ba11341a48b9d2afe272c53281c91751089e2bf82f104b107e600387cf013203fc2bf811101ee111456785730b1216345ba8b3913aa094c1a4957f139629845d081c980fa1194095411196c21f3c5ac40ff81fe1f3c3e88b8881ff2ed43ed8b90813312cc25181c90752026407f8b4081330ea4043821d0f6e001c3e88111170215fc12c858d07522b242c4857f003600b407a857f16a2273406b8b33088a15cc5b68099180a119482540998036008c12280992395044625984a3022207262c4843a8223001c3e8821d044e0afc088855916990446043821d0f6e15fc12c858d0afe2afc00d8023022207c40fc8a7b14a60b6404a826c822315fc2b98b49003600b407a83a9089200bc22281c914a60b6c11b8b5508ca03248258225022227f40e994d883932afc017801b048a072215fcb2f0afe2c9a113c0070fa2087407b844d044e2cba12cc757096a12cc00d802d0b1a1cfc5b5878f07ca0e7c9d480f10e21089e07b844d0e5a16343b58573137e2aec59580d7044e2394296422781ee11342a9885d153e0c7453b83810352096210ec7b700f203dc0038b1f066a1f3c2bf8b17160a0ea42c48b0f089a2c0203cc0f7000e0fec03c87b70fa60cd426c85650b1215fc1d48b4116c211345ce407980f226720e4c22322f903fe3b58b9d01ee00bc00d844d16c21cf442c8223057d01e600387eb043a01e407f8395039238ac3838859078103fe03c821d01ee15fc07f858906360ba42b983f51c56509c3e387070ee21e242eb858d10b2089c1d383d50646294c5aa89c316920bac5734323889a29745cb89cd16da2bbc175c34d045a040423282eb0645089e5278b27166626fc5958ae3166e0d34116872f02021d5428682eb07a2089a07fc0070fd2112422384452afe1cec4e5858d075215945ac8a6113aa2e842b991b30e5e0d343a9822d16ea2bc408082eb07a20e1c4e2888d079e1dac5674079843a001c07b80ff00f215fca1385650b120ea4174cb45173e11345b24079800e1fac07b8449088a0e54553807907a62da43aa83bf2afe1dac42c823717022b1439e8b8505d20d145a6822f089a2cbc2c789c9020251b21dfc0070782072207fc21d000e1fac1df81c9154e28b407f83c187822e041d4c3a90a150f063268a5b005e006c3b5822322fa2b1207fc3d3000e1fac07b8449088a55fc3b58859046e2e04562873d170a0ba41a28b4d0ea608bc2268b2f0b1e03fc4e443bf877e0f0207fd3a501fe45a21e0c21d000e1fa422484470aca2aac51a857f0ae60f4c5ac8b750eaa0f045cc957f0e7629842c691b3069a08ac15c89d515e206bc1758387134e10221e0c0070fd203dc226858916710efe10e83af8b1225fc2bf80f712d2260c226898f07531ab412043a79462113451343438752407a129cb99089a2d6210ec343000d044629a8abf01a6270a07bc11101ee08740ae8252866b0e545918b1f0fa22c2a07bc1110eae112422385ff01ee087422181cb82ca05a481a40f78396044410e815d003600b4a8780f684a712cc25185d10afe174a0e5c76b022107260e48bb50fe62e420e4c7e90fd62e22088c9990222094c0e481cb075e0bc4166c745179107260888689000d044610e82cd0392044428b8335144104460e48b1b04a6044400383c117921d141f841cb843a057400d802d03962ba2129c1c904a60e9c55b8b1b000e2c8c3e68b1f0a5208740ae801b005a16f41df43a7800e07241298b1b16461f3458f81cb08f1094e00381c90a52157408882530fb22eec31386f484a7001c26c81c90a52157410e82cd15ea2ec41c28087074e08740ae84490886006c223802d04a616f43d18ad301ee2d7406c8e76874f08740ae8443003600b412985bd15a603dc5ae80d920690b3610e815d039204440038443003600b48a285290a5e13641d385bd01ee0ebc5ae8ad301b20e3c16690348a5f001c0e491450a5208740ae8111003600b458d8b230f9a2c7c1d385bd156e0efe07b83be8a53197480c4517829e2b7a26cc5170fca1f645e344798392001c178874517922c8c3eb8b0b043a110c39541cb82220e9c10e81c9000e25ec1788745179200b40ae844300361f6432e8afd0b7a0e140788479029e072c51e447985e21d145e483bd152d0fc610e815d003600b457483f088e31d643be808716d50fc60e483af156e0efe00381110392) (ReplayFast.packedGroup 6 0x24411580790892111411b899112f60d844018271134208cc1ad40918122039425180950956140c03c822b096600bc00d8023005a125c473812d0ffa15dc51985f5067608cc05e81a513422564a6e81b112c104b603c80950dda07e4115826d03e204b40dbc973041a25a2096c0790f960d144308ac1126207da048c0e509460254255850300f21bb411583670b1e02440fc826d085207c419d814d019e04b42c280790f9600bc00d8023005a53744c181b713320d44a1441b7925e24c48d48ae504ad04b603c87cb133204b44b9802112f504b61a5943b2649039625180950956140c25996230456025425184ab0a0603941b084b300f2200c1b485fb0602106c01180bb1c7e1bb44098449088a08dc16581f900f206a427787cb025a06da180c447088a0c021b4c22b01ca0d8403c84250966128c55e85d0863f111c22281130acd0c062b3833b13610b2e5b88b7f0d962a8a0fcc44908861c8c392872d0cda2e6a096c12d13c217744e4412d859601e43e581f9127223dc09680790f961842165cbc30bba2e320dbc999036e27444f082cb139106de0db81f986ae1d8a0dbc93911ee183c096cb85172a1b2c55340e5835201e404a84ef0892021c11584470046077c072881b0eb20fdc0db85d726de1ef471f87210e460dfc03c87cb025a07e44cc8763127223dc307898a836f08ac04a84ef00f206a4072881b03be1bb4224844324a64e2c383866d184e04b40fc81b70e4a1cb45cd41f986ae0d3c58d41b780f21f2c0db81f78ec626620dbc1a900f21f2c115893911ee07e43088289150104b64dd89d9136e26bc1c389e681cb025403c8087045612d42598449088e1d5c3fe80e50f1e29f2072c1df07de0dfc1b484a30956140c25984970aee09c42fa833b004612ac38781a7046602f204ac095025a03943db80790966128c0db843b103506de096897b012a0c044ac8443088a126403d80790f9608ac25a84a3102215c42be8999130e260c392831f03ee257406780d712e65884a7786c10df102560728449088a08dc04380948217243405e40958036008c4c8897f0a4202540db810b17be0d6e365896e821726443db8447004612ac22289610b6e042c4c384650bca447a0dbc4450eba261c2328f04825b03943db80790f9611242228237010e12cc017801b004612ac0168361102620540968521012a26444cc94dd0e4a1d84497894d046a1b2c4b0896f18a22f7c4c385f50bba3c8a096c079102a204c1b080e50f9611242228237010e08ac221802f0036008c0168499060201ec4c8899929ba25641ab85df125e24e44a691b7046a1b2c4b0896f07d231444c385dd025a0f740d481b712ee10bc1d1895c85971c9403c87cb235a08d44d486cb059626ba072c07907d6102403c80e513422004188897b035200bc00d8023005a53740d98afb12c10c06221844506010c46017801b004600b41f8430181221262072c409134201e422184450ffa200418080e50932024403d802f0036008c016899912f653744b7895906a2279c2ef8381072224e44b48973236e08341ad8311019e049a072c30100f21ff400d80230a4202544cc897b12de279c1c08393072225a44ae8973041a0392204c22b0956008c05e82331f9226821f8c97b29ba06ec4ac43eb900626821dcce1f055d0b2e1198e1285930f94290422b84561114224823707720b2c1648968859726444ca86c712dd08ae4ce80790456266416585210de61412165c01b00460b2a115c99d045601e44b282b70ebe1c941f88821103218cc1f5852100f629c21f8c965056e112422286f30d0214844c8807b0c4508ae03c83f1045626621f8c01b0046204c282852105971f1404b422b80f2259415b872512d20b64165899512de08ac3648a71134201ec40296590a410fae2248445045608b44b791411321095e2c285791306261ca8c852d12c2033c12b43e58c6659620a5c5ab02950cd625b9384856b0cd415a43df89024dea1edc03b28a90f3e0ba8b7887831ca429643bf888e16ba1d3c3eb0f750e7e1af869c863f0e4c18f4395887e104210ec7dd043907262d481c886c7010422842358fa208d21a6c6131db50d1e26090108683083c28a4335a4de048a191c73912850c761f5965680f31e4403c431b806a3b52175c03507bd0b4e1278898859f00f4a7142bf89b64d120a5c71702950ad60298ec2848713348e8422989923a6210ec6d71bcd07262608e38806f00dcaad41bf89a24602088c03f2c01038e0d480e281ff136c96540e98892111411b4099933a01e6003811100f200bc00d8023005a26643f194dc80f303a42c58099134201e40df80ff01d228bc27f84430036008c222867681d303a40dfc00702221e02074c11100f203fc04c80f70892111404381bf06c20b6c5178237059e10dc5e18bad15620fa41f280e90e9e1c941178a3d15fa0874174874b15b60d2c1ed81c8843b0b6c1b087150cce1bda0dfc11100f203fc10e896512fe1a941f58759010e03dc0178023057e0d8c2ba822913d2090c15b8341021226643928581037e0b4c8d482b485a729c4240898712c2246c4c142bf8d4a26643928355057e08ac16989e9086a0d644ac876512622b041c0897312d217e41da80d312b90b4e15b93bf12b10afe39282bf056e0b4c4d78aa9045a4efa15fc3550e4a27a421a83590702)))) (q (q (ReplayFast.packedGroup 6 0x8c03c809113b203542e28a108123039c01780070fb2024400d808700f226cc16689e08123008c03c80d50b8a2572016c01b010e01e40168999012203a45e44091805e001c07387d9134100b64cc873301ce008c03c876512622b045728317071e0f042e28a008053006c03c84492495006e0178007004600a403c801b005a034c4bd899512e602443f79149133225842bf87390b1a260c5e4895901ea0cbc06b81af272a187c73540d380f20bc43a28bc9012300bc003802912f626543ee89a0805f00bc33c802300f21fe440581a4805f1a944c84023805225ec03c802f0036008c01694dd01a6001c3d3809081a701e406987f10359024603c81b10b92260c2248447000e1e943ce810712e60d14048838312ee0bcc1d691b30e4225844d0875d0eae261c0978998812301e43ce87a50f56110c04841b180f212cc251844312ba17343a181b1000e1eac3ce87a7020e25cc1c7809181223b3c87b808704de59644ca86e921e1041e03c879d0f4a1eac224844705e21c8419689f3020e15040dbc757181d041e25984a3273e041a0d8c0d3131504de0208aa481d31d144b940e7805225ea069c02912f601e43f987df132a025623889a0812300bc016801b0046537403c84b30892111c2558bc90e42268458a809521e500a606980e700f200bc00d8023005a260c04881a901d200a4a8b885b06b20e9c4ac80cf134206c41cf843113321f2c406880f06ae2654a6e80950d3e261c2b5897f09e604dc13941b180f200a407480e71306545c04881b107d216f40ec402981d201e4073898301a6128c00d84b5089200bc0148023095600b42de94dd036e06e419c832f20ea19ca0dbc02f005a006c011807901ce260c04885bd29ba25cc0d487cb0ff6268404a8219036d06e6074807901ce260c3a180d3000e10c41928365179226643eb89a081d303a403c409180f2039c4c1874301a603a42248447086a1e740dc8721064a02420dcc32d067210ba069c0e700f2112422382b701a620343fd861d130626543a1879d0e421d6c23740d3856e01e407b826f03721d0c5e489a103f212ac0f782db05b20adc07b826f00f206e43a18bc903ee001c00d81b1089200bc223802d0fae26643ab83a90b0e15b49e1872110be541411380ef12b202544b9895d01a6409a0fcc1f7131507be0fc81f7000e07bc4c541f9856e03dc137807903721d0c5e489a083ef039c03c85bd130507be3ed89948373039c4c141b780f2001c9928809133106c603c80e70b92260a073c079063a039a0d6c739133103a61db896881cf03a400380791342039c4ca87d50359039e03c84490886039c3a0923e81cf148c07481b1131603dc07382450886006c011844504a613fc35e41b584b203da0d8c00700f21f5c0d6c323133103a603c802f0036008c016880d0ff6203c4048995134253744cc8729012a1b240f7896f12ee0f9c1d2409583620252073c52300f2259418e80e901ce0696237899481cf01e418e89a105b6203490180e7000e03dc4cc82530fae262c27f86fa81cf1aac37b40998132437436e912e81331b8c04bc6db21c10246197842e80f3024400d8023012e02640fb8079034a0244115802f0036008c255802d0f9625944ce823312de039c40887fd10260904a6e89a112f6263c3968969035a0e4c1c3823712b906b60d6894f11da2f920d6c235041a1e52073c1a500f202444b2899d046625bc3e581f7005e006c011802d13320d543928763126224e449d88ed11ee22cc0fc897b01ce25741c981ad12c20fcc0da94dd103606e43cd860d0ee2175c3e441b587261f2c3928763126223b440089a107ae286c0da89830b022562073c09112ca01e40fb81a5133a08cc4b781f912f625a44cc822b004612ac07381b7070e08de4bb885701760aba0dbc98b100226843e5823681cf02444b2807903ee06944ce823312de07e44bd89690f96266439283550ec624c4476822b0c02206c12b83430c0225ec4cc89770eee0f448a68a59036e4c844c181a906220ca4073425787020e1c80f897683f31f2c4cc899d0e4a02444b283550ec624bc4a681a5045600bc00d8023005a200c40a89a129ba08d44b081b107ba25dc0fc8968846f1c941aa8763126223b45f842338f9600bc00d8023005a0ae44bd8803102a204c4d094dd13320f841aa87250ec624bc4a6823529f608360d8896083f30e8414441f7834a0264376852080f30694048822b0892110c2228965133a01e429086ed0d02264411681f703f207c486c90d31f1212044bf84ff12f601e43e58a3f13321ff42c789a1062218920fcc4430872263c8708f6921a507de0488965132208b44ce80790f96069411584431026266451f90e121a607c432a8439131d06c62eb85dd063e261a0d2c99d00f2024400d80230592025e04980970966128cb1140958bc22582048c091133a02540d88969041e06920dbc02309560ee20d8c0950d2208ac1438968812b0254119822b03620c9c15641b1812a08cc115826b0362083c4b441b1933a06c407481f112f6263c4c8872d227624142a98861036d06c625a809109461ae40d88095046608ac221956d02424354b0e91088363267403c809107c906964c78693132904b6090910881cb0a5c1518fdc812b02444b7899501d21b1c4c84091933a01e404a8633094602542558503092e) (q (ReplayFast.packedGroup 6 0x246048847f099a017c234843f107a210441c88bb2bd25054a408363049a07d4080850d0cae03443814153846e01aca09847f011e0adc13780db0152054c65f8fb1108220fc45d88d529020d8c9a488a70a4619341e0406b80d6032213dc03500be120c266883d108220fc460883911aa51d49e58081160654bc0808125045a094443983f72352144c2aa425f82ea2b720a9cf4b24023eaa035c46300d602d40a9803f2579054e035803f099a10fc9c68845107a20ac0f2827b113a097c02f815284bf08dc277804706ad01ae1c7803f1e5a00fc0518841107220f41c784cd2b021b5c50b825f00d608dc1b0805f0102046436b8601056e187429e81b71a1210c415b861d074a480436f9134874b1b7c8044361856e18748f283571c86480468483610c063eca1c7c25f08fa120c035803f014621144388a6709924794315853d1ebe22ac22c8f8d0c9a2b3212fc06b007e08dc12f84cd0146560441e86d7168e13bc2318cf509323e5460f805f25060a0412290e907da0e3a12fc06b046e0adc30e84ef08c611f45b38069074a097c7f8904125624432035c423085210bc02f84cd007e028c41e88c108d2153c0358a1708620444219d00714da44ca218c05f099a230423485d907ed10be8f281111f6110a60889112884708dc23e84830846299c26291e50a7a3ec47af845902ca19341334423856e18747ca806904be3fc4478836125624102035c065007e10fc051883d118206bc3bd875300d6106e0b284228823059452543f7887e227211bc0c907ee08dc757841a846f104411b83f708c610ba20dc42907ee104423f8237089613346108f8901224f2c2a7841b14da437a214c3f71d5e10a2166c47f059910a6208823707ee118c214842f816a11fc26680e10f4e488c8714429882208dc1fb847f0896308495490df083711fc26680e10f4e4934871441187ee11fc4908237089613bc7578304846f08dc06441f9848a07e211bc23707ed1026a09883f11aa11fca1e43f78192106c2088409098a0fdc76484630a7a10a405a8ecb21be3e24907848321ea044481990e123be14dc9c74429881214f420d8411098a0fdc86f8f8922a6120c819811102ca4384493935f1695106e0648463083602d401f8ac68837032401f81a908220fdc2668f89090626042078a1688234794204d0d307ef03241f9d38d07e321141f7c82b29a50fae41f887f12250e9626492692b3e0e921f2c03d05b50f860bd8b2487af46ac87482452c710f0630186d726463eca1dcc60317a50ebe146930e873f0e7c05a43ad8c0643421d4c8311fe10e9e3158134860b0c147f142bf818a3df47ba8167057d00460328010874b454c5af8a292d610e8e79f81211f050e862d88240873f18048ee43958506547a1a5c34b1eed0e3e1b88c5287130484803437f935a03221bec7a71986016a11bc4cd046d0da6277804702410d9e34582f2863f0c7c871840321950d962d484eb04810d867d591e522190d6e9ba85ca86b3010c41243579e9647947f843558f5a40321a5cfcf00d242621a2c7530eaa119a1a1c01726950c7e1ff9036862f1b8c0dc40b5816a4212026c495009a15140a08a370136397c10980f4800f001c2a64311800e48da08ac00702290c0600395dc85e7001c94842ef800e1dfa176c0071be5090600384bc8063001c01840b5848202d2174c49501f10b6e3749580859b1ecc070c4cd1d524fbc50c8cad0dae148c300921e816b41fc07080b48597010423f84cd2ce6285c36b82ca816b010423f84cd016a41b2165c6df0c0206b487142c9a942149a070c47f011e038215ac47f011d09ce4328bf884d71e9c8714259853259ac415918310fe213c44f888712323a2499392ad0b4e0b14a6a86d3031253b4200948884af193434b42538f1a0df2120d1e501c108dea6995950a35086646a887f29a503860708f6c841b09fc44741f790ca0e52070c0e103ee5aa47e541f783ee0862070d085041a1b6c07042338f56201a106c0c90466086410686d71d4e0ad484a4233846641fa11ace35212908ce10c9085090613bc02380da84574bac0604227899a120cab993c9114e2314492863d0e66235c116883910ea0d4c1ed4219a0da1b8c106d08501c3120c07041f988020b1a083c59b020e16620fbc4ef03df011c84241b9852e092c8c641b589aa10fc0d8c2972cb647aa0d7c2ed05de208a0d6c7a7099221e465681a5896e24ca097d1e51fdd041e3a38bbc81ef0ef4a1540e982d61814ac940e7a38e06fa06ccc5717ce0e2462640d58916511a011c3910045034e04f82ae812b10944104091a3a62c7203cc0351406481a017c75d0b2900b6192826f056e10ba014c32d067210c2011c73110c225243cc401ba1e211fc8764007803600bc01183af0052260c00d808700f21d0c5e480e7005e17cc00340298a4600bc07b8029004600b42c6809104a500b60148023005a15cc04a80910a46039c01780f7000e263c174844d0fb22cf204ac02f004601e422384450efa17b2048c0e7005e001c295801b00f21d0404a402d8052148c00d802f004606d42cb402981ce008c2c485710b1600a41a7835113b100a603c802d00521d044c7402981ce006c017800700f2112422180290fb248fc5cd40298036021c03c8bc900522e7a016c02300f200b404880d901ae17144d24091805a) (ReplayFast.packedGroup 6 0x5940b48fb883f711f491241e59e7a3d047aa81e5007e528a06fc1fb01bd010e30395de8023010c062837103ca0042100c5a3040108ee2649152805b0cbc016423389921ae459f85ca844f11d472d42138c5623244c6813d0a821e9c861420186e235620f6c62b09921504464898d027a2df40db879f0f4e0bc42d5876b0b36080424c41dd850609940158c3082a7036c8834101a1e20c7cb24906a80d73e947bf90dc80cb3ffc026c04d099a120c03286db01d50196026806502022c72003c173027a014c262854b0a762b4431581b723e6001ca10406582a60774032806b08c601342418e4d099a13dc3008051200e3cbc9698b4f226654bc05a415382a6077602680350906019403584cd08c6077487a80b5163a285c41e88c12796153c935840f08650776935905c809b01ac03292810099054e03292bb00d50136266804d13a654c2047c62904650136026808f1f6104a633483ec81a305a487b408f80ca49ac035406580ca2c74032808f090620fc522408f80ca023c0688101806a017c241806b03e2133421f883d108220fc42488c1035e20e446a9161068a2c0c27c82bb0635023e047911300d60194047803501a2120c266883f11aa13dc41e88c12796153c27c947500be210441c8b0301021b5c0a9810106a608b4122804d03e213bc23181dd016a07b415b825110f646dc09480cf184209fc5369367060507b60688065090620fc46a808f287a434a0eec0650906034441f88d500d607c4a1e827a82a71804028911309921ecc14183ed0d7e57542e586611de20386346961481a32c74032408f9d5e023c65f823a811f023c270815d00ca00d424184cd08c6042c46a83df073e4d22047c065090601ac0f884cd011e0adc0f6810b106e230c1ef95e9282a4f2ca3a8353045a0404128816501a1023e047806501c2042e41f941281c3120c03581f1099a20dc46183df2bd250549e5947502020d4c11684092196054c128942f01a3191443d408f80ca00d403581f108c6023c15b82270dae034445f88b910760f7caf486950169034603282b703da057401a806b03e2089c36b827d059a3944028848306c6194c326944f01a24d243008369084246940b28b0903ba0b8c12d8e8b10c50346032838123720342047c2cd09de1024182406580ca3abc23f804d099a038404782a51f61023e02084ef0216023a070c47f009a03843d38a1f1d5107b603581f102a64f1a085c2db0745023e0908f4c80cb3e54026d1e5009a023c03582630d2213bc231806504260574085816923c1042e13e81ec80cb023c0268cbf09de118c0858213056a019413491e0856b084c047804d197e0ad2032c04d00ca01ac131827d2af2244436b828f11964e5a109c10b011e013465f806908d20292085c447009b084c035804d0215084e16582131d5e434a165c213011e1a4427782a1a1a604847f04265861205c49f44213899a0aac085834302720b2c0ae808f0dd23aa4035821305423bc41328ff086870b2c23184488597023c3748ea900f601ac266826b08fa0b2cb36925f06ad0b2e085808f0dd23aa4266826b08fa01ac23180b524be0294374884514f22924165854504ae28da165cff12a7a019c1eb4213892a15149438445146e084c1a1410ba3ca0b2c86984cd0556042a165ceaf02150ad6231838d016908ee266847f0475076e0ba841303b509ae37486fe8217023c035804b099a118c135847d08fe06747778ef121a641047f880b5007a019c5058605221a13ac085426b899a08ec86983e5208108ee34884ef0082048416d8c20833b11f423f83a8811f4794047846523ca023c870808f033a13bca1e88d310922e2c214419d88fe444a047c05100d6133423182430476098c95d829b016a10c4047847f088e3bc4874816d078a44540bf819d037d023e121823b0862118c035826325760a6c05a826b02da023c874426b848601ac95d823b088e497461f423b847601ac12192bb0596434a11dc23b00d6090c95d826b08fe54f4668423b80d601ec0f884cd087e1b8c14b80a5108a20f441f8a79123a20ac44e88d50586535416295eb0da64ecc62193c50fbe176c11d8872848701ac12182b524d6059423342b580d6090c15a926b2081090e028824308e211bc0b2806b01f211f492c866928d23b2c36b86df0a86498c871446f88de01aa238d03300d6090c237c0f908fa09ae266882c8487090c0b2904108120b2a121c46f007a028441f88d5107a212412184c900a201ac02584631de2434c3718b8b287a3fc423e809f075202d40739493222a44349af85a906aa13ac299929b0481090e23f824301c21b8c36f826a88df410481986e30485119e034844708ce138401e80a108d320f44248b1322c1119e82084e1088d11960348e51222511260b080b48537150414d444780d233d423f8ff0888b15140a080f28887019c21dce1f017909967db826504ba29442784431aa7a01aa217d52f226910a61c4911288471e7496d43f7863e10d463043ed8f662f6a1e0d49507430a0c467438f802e4f621b0c68d074109363268362846f18a42b04201a62247620fac2b70c3a48020a9c47f099a20f442088c1107222eca3a95e9282a52041b1822d06a618f4048c73310e901ae0648091046e13bc035847f0402036a048c06b08c602d40a980912825034682e82cd2071))) (q (ReplayFast.packedGroup 6 0x1ecc0ba82812baa281a0c6c2a32432062e48f86d2828b0514641414f8dbe55720a2c7cb2c861f044b191c30e0e119c42c82e4812709b40358c1480431b7c37090dc80330064010818d00960ba48f8818a803300640c6809312c60514a8984710b7a17140e6925903a6083c0a741458032063404989630721024e0a2899f0125051602586b72afe18ec3b58144843b30cc1f2420f8dbe441c76b8ffe840f05cc315898d027a0c1c214418d80321ecc01082af12c6063410390e3226243e4371820f2a2645b462b420f804623ac47388f9283d081e4b18261072218ec195832706d618ac23c418d8f66063487185b31852305c8cb82bd183906363d9823d04c20e444cf876b0b660e7c8654115a2163b5c801402184fe49ac08a821d00320634935811504fe083c0108206841f49ac10781158032045419189630a21008620b8263004238c417042618646144208ac115003108f63d991a2822b09fc08a89630c562ffa10ec8c7040d008620b84270041083e13f9497040f0b0489841d397d22f9c3ea8bec829f30040a78c56822b267c16f863a8053320464187cd0fa231fc2bf8c748047221401189f909ed008e63082b9187900662648207003219a407c9259095e14e42a486bb0d7211f494d827f239a00a410e90e31cd23c6c269882c8033132410380232c8600640e9818b0052085408a8559041d085626484b70b5a16aca4a86b883a7081c0118019180e55b4b2184c9042a11bc10784450c56074c35c95b70d1a1a2c79b961483a71324b21864d0cc2199c928851303a63cdc5d741d38c5604542e885230ad60574130411583a6172a00cc023040e09fc2138417022a08f4255827f0096098c00c829b25290456264827f0d7e1a3401195d50d761984326957d082e109ca73811508fa0bac31585d10b960574b0a92b71de90bae13f80230d76199c4849643041d045623992c7022a11dc9e082e0841f18ac1824023862a008c107818b8316438a107c02308de07c422290091e6a3cc47d982eb1639062e893804d200611d4885402388ce13241038757004613b40c5820f0d721a34345862b2c2a56da107c75709921984333820f0d4e2ebc07d8240831712f426486bb0d7e199c3c5862b0945008e25e82070866062c3b584c900461ae4234878b011511a604e862b0905008e3b581f10d22199c011883288671324abe86bb2baa1afc330866709761a3423443158992081c13f94970d76575432786bf0cd21984333868d0a2e12d424c83150c5610ca28bc4c904fe1afc34686bb0cce198432795d52afa539c1038469043a0c5687c862b1192172c3c5961528360cb418a44698eae1dac42c82f308d258549454145976605121c5cc5719020e2c626423d8932051c1319209047a0b82010c2630042488228ac04d224d12ae25a84aa89b3013487644ab895601340a944a3894643e404e84d884c3071408b82608a2730dc6348c6a842b1dac48487090cce1aec232827f0316301c8cb8683259a08520c5c51308ca062c42c848f0e1244f4a5745138096083c0bf44bd8f8e1f041938707106512be25e80f888cb12842574023864e0dac514867103be022c2c48465004509862299110842b11ec2bb8476840f0a0caea84c902ea281a08ac20704c244f45e68215022a192a288c62b08e314442388c7f0fae320a288cc7b18ee1f5463a444380d2110a1bec62906f912ce39a937e82ef41240bb4017802e12ca249c4e70925108e2d684228a1b13242f3441986621062285c2970c390ea627483a886ab13241aa45058a8241e2005c6dd0015140e3aa963288ab13244874349810e4562169c72705a505de0bb845482570d2409544198676106227fc51120fd13de15d8c34834f0c440d3409380961dac31d92cd06d6024a279c0b5210504e6388835f02724f3226ccd911ad61f4c6c744cd8eb21e1c390851d0a32165a259c51f096512f62c19258804731b46248c6f18ba1dcc3e98022896b11f407c8b66896704542b344ab81b643fa251c76b1212506a23cc1a703bd062e025817f80da123c8e0413382663fbc0bf907c8267062c0c08fc4804304cc010949b22b9119e23384790fd21fbc642447998c61f8463240ab9eba02ac60887f1190d11162189130860b11e418244339bb231ac3f984330889120e62f8c750fba31ea23cc47119061f4464044718fda1f6c6434305860a31e2237c04b23e111a600b960687230e4423487ef0fba321a234cc7f0fb2320a233cc8118fe1f94630446587be43c2224cbd1089238143f78de088931fa43f387e11bbd11163f987db1bdd10ce3e787e71bc510c688a84851f6510a60ec90b503c1104e4458ce11a69040e0818bea81e7151c079440f956a2e8c70287d31bbd10263ae95be875b0eb4871439198c2318c3ea8c6681172fbc0458387072231121f2c0ab19050f7e1ef8f8c85833ecc3ba9114843b36741608d0d043a1f846f643df890a43a21ebc11f20750ea603989bd0ae211ea1c6c38d1a490e8e7bf906c873f306460d838318390e3669b87d31a710da69348f5e86a71ab41e540ad89a60164056834582f60d321a1c8d5063720fca24430598ea1f8463b4303929602ea166c849052a4fd2165c06d0ecd0ad63048605224509f67ff827ba256062c78c4269850a1aea06fc2fd02de037a132c14727ad096e3d98bb684a3) (q (ReplayFast.packedGroup 6 0x10c3e5814f00421ee4014896324d64794136806b1a7500a63e580210052010c263812b0f821e1c5d3414f813a053c02187b321e249ac06481cf807e05a405390a5108904ae3e58e110fd61f8c6f4812b1c1d053e02182b70416027478a853d098e51c4adb412b8ab2242433295b6813b1ee4301809c80531f2c014409d8dbe1f2c04e89631905027636f8c75009a010c26387cb013a320cb218466813b12f43b5858d0afe162404e85731b9e324c6fc8df72afe37ec69d807d025502762bf858908b1010e0a780430032027484590db0dc205de203810b852e0fac5ad409d829e085c00c87cb0dbe0fdc10b809d021606fa04ec043029e085c36f90d102ee073c141809d1fdd053e021814f225508fe01d823e829f010c00c9093029e43cc131816382c60982131c4030c1205a407381bf006a236c7c9886d00d204ccaf0414f80860064849828102ee1b7c2688609029d098602080e6847f1214ab941779dda05dc0b0903f007a039a11ec4c90f660a04add95d506b5085e00c8043212506060e08acb2891010e10b80430c0e1ee426d843d0b4606042f440438086441a10bc019008642320e6d1cd0f821e1c120404380861bac2678019039a524c46c891d03a71ee4afb41cd83a602d437586030399074e37584cf0c0609ec7e28299178a310a0e6c18d1885010e26786030dbe09ec021418d89d201cc3dc84cf0c06074a021c6df0086133c301818d0f72013427d90cd11a601cc27481cc831b133c30180190f9601a43dc8047042e13ec46a88d3107e233452a823d047e01cc2748263031a3b3211fd0e5290a3e3a11ec04709920a043278e0305723b8c0bb903a842f1ee42678603016a01cc27484fb03a7234c0e6c2631d9a23340c6c28f0cf246142f5847a8087133c30186df04f6010a0a7c281008213ecac988d502ba22e40a7404380321b7c3dc86030f96010c7ec906718ea061474840438f721324267860300321f2c0c681cd09f6234c46d88cd10da21f47f2816d0266010a0e6c4cf20e213ec46a883f1b160a7c830418d8f7213243e5828104c1053eacb94f3141d00a6701964312c612f42244019829e44ac0a780190f9600a4879818d0dd610040e680412826211453c82c7058a091414784d12cf607ac23e8fab042e3184a83809a839b1bac0e7418da1e61a44028818d00821b7c0e681d3041b05a41b89669014e0a3c422883d042e20ac8ad817b1a25074e0208f871c760e641b896691efa0a3c13f820d05c63594a89957c839b134436f81ea831b43cc86886df02d201a47c98371124e315c11f90fc8053053c00c87cb0f6605d40e686eb039e13440c68fab057a00a4b5941cf809a2a8487e882d07d601cc274847d123258da0e6c1750f66074c264814f21a21b7c268818d1f0e073430085d10b3a49a42789675206107360ba92690dbe073c3158ce4831b01043d98485047a4f220a7c18d087a053c2d181b18dc2136c0d841b58dc206d20e3c3eb1231053e0e3814f21b9071e00c87cb0f7207340a781d321e201a430e82bf0f9601cc4da93a72b86109c8e181c6857f12645b38df724a6590c4b1842a838f37a48788671038e375c10e838306be373a0e6c019029e063415f81cd21e20b5486b81f786e2168c0fb42d58032053c87887b90f960b520fbc16903ed0b5603484c90d2212645b382d5073223ba16ac64f1b010afe0e690f100825a8c9d341cd83a600820c6d107029f1f2c30186df031a053c8e1862b0399098e36f8262839b0a5c6df41c7838e4e9c4a28cf7039a37a41c983851b3e384493a8dd6841f123cb38418d831a07c400c87cb029e1f04923820e85733b3433c83a8847f0ddc4a2420f8f8e258c8e1819308ca02fa0c6c6df0c06136c3dc80190f96063411f82b9041e0afc7b982bd0dbe16d215fc43d00d223c415f8f52841f083c86587b90c061b7c3158e0324a60dc46ea420f8dbe1ee43e5827f041d0ae600c87b909b6180c36f818d047e02a43e584c906960a7c7c190cb05720af63e391c30326085a15cc2b9205a05cc0b48cf685732ee4167429f84fe09863278d9e847f00d498b420f9906590c8e182e2831b032436f86030f721f2c14184c9041d062e03490d282a711f4b364145890a286200cc15300323ff476b91048033054c0a287b909b60984370818d003203940c594d280331f2c76b8e5b00323f4a0c6c2610dc2136c3dc81530f961a4411f8fed003206348544261828a054c7ee8ed7219d08661578c3c82a705143e5869100a200640a98219013a0fcc7ea409d89a21b7c3e5829904c24e345b9884514f21d24162809d0fd61ecc1578dca84c33b5c8554219a1a23b5c7ef41538c06133c10c82610dbe054a14dc2af1979098610c81450dbe133c30182611fb209ee27d810b82162352130c03f0dbe2f4a10cc1450f961a44028801904c20862131c8d9123a47aa130c6df099e180c27d83eb11a9086636f8603213208647e6423d88aa148c14f421980822f4a0a9c21909f505160a28fff028a09ec0a9847d0425083e32785b4828b13243e582b70c3a00641078145047a098476b900484c3180c06d847d0c56051c98782d5090508f63e582b70c3a00640a286df047a13440f58faa847b0104301877517a63d2a0a2c1d3028a3fbc87990ab09fa362a107d1cd0f82258c2f741458dbe1ee40a241d38992) (ReplayFast.packedGroup 6 0x3ca031c29909be08c202dd1e500c6016c2479671222a3b5c8044063811e1a4402d820b00a2123c0a3863700c61e9c099821306fa090c326827d0a460814868902d25623f62031c08f00b6082c31b848f00c610943d48821103a1da43b687b724a647fc0849671055e057409782e70dc630f2097d3c7108a247426886e32bed018e047805b04161a44028848f028e18dc0d4807b0f4e084c1be82430c9a09f4291820503960294422883d107e29e442488d50dc6310c155812f1dd63b9c3068299264e3a240c388f5058a535403183d510a90aae052883d22b6410494b835684fb1e9c264848f17c6172c2cd84ad097216ac3b494af0c820bca105c48f0416433c86d843d23fe40bcb38845f1fb9082e883848f028e04cc109820b21e1090e24793a72cda26f48c7826884175af402080a7034b2114415966a80b7069428a805a834b023c02d81a5028e04ca0d2c1a50413013487f41a5916a069434281f78c6e06b20d2c69100a20df432686370f4e232445a8147048606b423e801b0dc6447c82585a3256208146ac8ff90a460db4418859b10ee0e2a02dc08f2262051c02d8133899218dc1e7842502ea16b4b47901c80b7441c878863709921e9c4648cc3028e5af4099847d1b76016c13e864d00ce114c0fd85230b96166c25695d5068202f2099c7a7099221e40d292b682130f1c1e48283235d024e8678b8b1fd9023e00590e105aa002c871808f01260422086c12121a50426314906d0c0a1b6c63a40938126002c18290e281df128425683ce8127002c87182d5012603bc86981070c5212248dd83ae820f013486c40efa19e47947c290cb163a211443880ef21ae042426291f70796041c817864d213601ac8df410987223f72077c1f72195024e00582d50242432c1c88fe0811f002c86e40898112504a005c08f0126444c16a808f0126002c1c9820b02661ba44c984cf18520aac2748073128a0c0c0848113021a511c23e826b05b605742588033006a00fc01880ef04123dda155c04d099e02d47c786050695082e1c986e905aa133c0058093011e0aac1c2820b1f2e00d41f2420b8dd2133c026820b1f1e00d45b3958087cb10c4ac042ab8726024c04782d5070a133c18282ab1fe909d653c891d10920182105c073281602542748bca8017082c1c982d50126023c1c282750016133c91a88d5107e0294a9e84b087c7573477141338dd204ca005c6e9099e181474980b52a7a123c809934f007a211441e8ad914f224740058fc5076326f433c894084eb0e141c9804d0416024c04782752cfe0c148814275870a082c16a83930126023c02686e9099e012c1d8953d02fe09141f18889110e20fc43f8849269e029413a8fba87c70b9c16143b185563faa1d4c0a502c20e7a1c2c38507250e7e0b4907084170e4c374820a8267067c0998c008727023c04991068723515c41e8afe8127024c76b838886d704847a54251809a3fe2049c0930242094416a836b099e010450586051f95094604986e905aa133c090836b04a20e4c1828390872704848048425281618c40ba88e10a8205ec8e78fbe872307ac7a7425186d6024c16a81210082028c4228a490dd210f41c88251099e58b47f44391951223221c2c6e916590dae087809286bf0a3461440f79192150407b410f8082043a113c2271df10c1e21c828d1b29024e0908fff05c60b52032c0651fed023e183808f01260d6e0269124860f479418343238baa2352183c08f1f6200d4051884510e24c341e580530c9a0c1c9ad80c8860f3dfc7d8408fa3ca024c183804d05aa133c0478323016a3e8415a834b806a282a191c2d501260c1c04784cf06463dc43028a0b00664c32191c4cf006a282c3029096811f1ba404780b50c0a587a047c6e91852281414683cb011e19340ae8266862b2c744228a490b420f2a183c093060e01348938315060e024c37483231f024e344228a4904ae0f2a191c6e9163a2114524826d1efe345c29e83cb051a475cb59431581260c1c16a804d099e28147d0803525020b6a183c09305aa0c54183826d0dd2013429e940b051a229468b431585aa024c18384890c6e14f4a0583ae860f014c8dd814f08fa0c1c4818006860f1ba426784f911aa20fc58e8f550149041e04f848900a6117422d866b020d0c163188175084a0254942940a85d709b46044093a25e1b740494107ab9a2244083409385d64794049830705aa0c54719800706090c5629e8b1d108a2924029825728710c1e0a79130860b3d6c10090f081271b748f2809284c709b460a40958c621eac04a410789d201cca2389bd179615a42b7864104c6041a175c2eb23ca1b74502809285d70b548f29131211a44647d2843f09aa00d458e805f108214f4314883905d6414c22090f119a658b2175c11f256a01fc23e91bb00d50b967de82e389ba0aaa00bc02b002d0b5616a90de85bf0b7c88642e19d6a032216ad13322560b5488681210082043c80242df9ed2598216ad12b009a479416a911f200a3eac2f1848923763dfa16ad11f057f12249d383cb231e26f215cd005053f134c155427b848a05fa131c2ef0ad2205c3c284cd048108b63148a2a80c31b7414c84df0762178c993873717163a24a6a86d1045a19fc03083e31135085e08f8bce84170a1c614414f8f562eda095c699052a58a456c4029813a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea41e440d9825e131c29e91f7261a12241e592590026086c332865f063204e4315862902f204dc8d186ab01b2019209cc65f0cca14f4263802f27224c4209bc5d3034610245d74131806a564c27d816511a621240984133805e47cc0098c4103ad04c682d94311f8104be8fb812da26641748569006824f42548998af3200d043e0df86df031903beb37847a80c3122403040e5891259c204ec04d1f39026e8c7847a81135aa4064406780b20dfa032c4ef21f202748794061a88e00fe27480730ac6157c181401ba3ca006600d820f007e0064869403f80323b5c7f0401b80360064083401ba1ba006603280192cfe4aa400d803f02a6013487e84cf1059006601f80190df6006c032804b0dae1be404d87a705ce01847f28169225a485a030c04d00c201b40a388c90396043a030c0631fd500fe883801b80ca006c09084c900ce012c00c86fb248218c43d3825d088612b40a988788037006c044804100ca012c00c86d7007e0104051884514f205fc1228297058500fe030967a8037019402580190dae1bec37c809b007e006a04dc4c90f4e18c404382832b1252441e7941d24a616b42d5959b10361d5ca4a401b80320224020806500961b5c00d919a811301040328019055e3b5c07286fb0df259a4878817505062f84b5c8ca4807f09ec01f40658112019404d8945024e0ddc142919f1835026e044806307e63f3a044c0c900820fc40514065825e026c0ba80190df601943d58425281603bc0ba863100ce04845b781e1126e4fec2d689ce80cb1bec31886d700ca04b41ad8f690111026e04d812f8412441a04dc28500321bec3188131255204843d388b5025e43c426488f101365af423e8879256e1934acd413180ca013476b8ff8825f013402080190dae1364ac080a3019211f40fd88451082567c122887110a604bc825409b9192051c04d824501920104b5e80a71082214c4228871255204c443c84ad07c23c62098c04120a604be17e80df089a07f2096d5770dae1bec3e587a7009a06a409788c9025904be0208fd11216466a096c041014620f4424884514f201347fc8f0320962f4c74482992aa24ac40c3818929aa091caa0412b90e2214c06f4127803205d413286fa803710f423f80610036134c7818eff04b10456026904a821f134ca5294f50dfd0426026911e81ef202ca614099908a09d441e405b8c9a114a01fd41301ee211200cd1e5013200fc02d9329003103ce7e380a48133479404c803f00b6006407992a9009a433476b8fda81e7437404cd1e5007e016c00c80990dd65624954804d00c63f9c200810a8133016c01f80192b1243c420086e102150196032910708ea446201fd1e5007d024e1738218807f00fc870803f0126026402d86e50f9603cc0c58fd881e7134c02690cd265243441d684fb11aa234c41f8849014600049364093807e0264150804100b6013437290d926520ee486f403f807e026402d86eb01e6012c049804d22024ca4247817f221e59b412284cf0c063fcc27d88d901ef29e4a6240f3807e026402d86eb012642bc02691012652443c267860316e5024e04c803f00b60e241ad93290dd601045e98603226500fe0a38099009a03cc049805b0dd603dc01f81092652123cb368fef16ae00f4b208fba82131f2c7f592a921fa0af4aae403f809a1bac87f9329007e3c9416f803316ad00fe7e78fef007e2d5a07bc29f013103ce04c808d00b601045ab80f326520ae2079c04d053e3fe2049c099012603cc02591f1041103ce02d80990dd60d7a049c09900b61bac049804b011a0134a09884514f203cc7fc8fe903f205fa079c10f0133026486e40a9840e23c204cc099015204b480040a98132016c3e586e701e605d40548fff02424aa481e91051af613c2054c1750c56051c464898d2c8202a41d98109032a3fb47e98655011103ce02d90f10f2e1b9c04c80f32d7a04dc7f6903d007a0832079d0f102e605a45bb409981324ca4171912a815305c40a380f3009218ac2a092a48133026408a80f700b61b9c0ba80a902ca2f9a054c0a90265045602d80f721e25af405288451492595207bc05b0dce045430f85d7028e06a403d80cf025603dc6468d8d0c16049a095c04900b61b9c30f87cb21e2100420e9153119226342508b190e8a1ed43be885f1686065c548821d1ade34142bb8138822b04540959055007a0eec88d412b822a016c373812b025e05940ba8be6825743c43cb86e7025504be05482e520a1045602d87cb021301240a381308133442423a911a80c306747fc405b80c20134084809900b5042602d932900b6018402692a900c63fe204cd32921b1024e7b4830680c34374030805b2552024c8f281148127479495495890c3216a449b817321e24d7c2d4932906aa14cc099803d0f4e330c413883d1092024c11982272535024e04990fa80c3437402d861f2652051c95485d7035201ec0308381055e04bc21280e50131018602d932925520184800911b08ea4794884406180b64aa499490f10c3e051c2eb81a90dba219c7ff86dd021205740528845107a29e448e88490d9a2e2c77b806082130a6436e810902de0a6a084c6dd00f605a40844099813236fc6db8c910c1e0d3c47d93bb1166453a084cce502123222099d0471f7a11d481e412fa1c644741b7900282130de430740f3861a) (ReplayFast.packedGroup 6 0x50f411f93c911aa236448e887f29a61ccc070850f1141038643f82972ae2027445086d30da21de431e924e813b1d443a986d480eb1214032c4d11059004604d8011028a00dc033861d00ea038404e80651ed9027604e80e19eda3d2c8638faa813b13241408f6d01c23eac0878fb280eb026c0088145006e019c30e8075020e01ccacc82a51ede496c1a1948a80eb04243ac86130b5213243d9823d00ea172c36b804108fa148c26893c88137026c01b809c813700440a2803700ce187402e817f02ea108422587b32b120a04114812f079a18ac160876b1f56180c207405d89d201cc9d38b6f054e0172032c4ef02c50046032804d006e019c0088ed71e890046008803700ce026c033814500220194083c13101b5019604f804d0022051401b80670c3a026c275810702f2054c08a8e2f25f2019208ac4ef022a058e0718fb0822b573408a809a82a7019c01b80110136041c7b280b51ea21c04062942f107a0dc48ad81528137026c0b190e721e5058e21e84d12be23eaa04dcf651ed605a404d4107809a00440a2803700ce187408380b508ae0192083c1071f620a94098c47d00e9019627780e31f3d00460088145006e019c30e813121e62b5426785a317f221440328f4105464ab2032c44b07be43cc21e92f511a622dc41e8041099e3894a408523014e3d540ca86010c6213d436b80648263004401b806702d213440b18faa8137133c0b1401180220514033844b0c3a48041ef80da8023019c0a2801f028a00dc033861d1f62112c27792010022026c5b380da813709fc26486190b52139c58a83c502120d342af819703220ac45e687c3144a1a341b081c50d82007404d82dc802348040c4920104763d5421e81e50316134c0c380110261062e900823b087a036cacc8f5f00ae0d620c4ced71e79061e79c84e11eb105fe00f8fb082c7168c1b8827282934dbc168959100e23f220a2c0371f1103de37c808e812f05cc09e80f6806f019c01b81450076121404b95fc828b00dc277814909a2019c01d84850896051487181630085051601d8485028a058e36b95fc82ab16a42648109069a4d5c2a081548293134401b8067090a185c5a581ea81c31bbc3d38f610c521afcaea8cc30b96190c0704037830e019c277861d006e06240a4804d02c622d40bf82b5068651020bfc4ef116a1bbc0a24163829206240c5848502fe043c0b181bf21e62354140837a82ff00ec242817f11aa10ba0bfc83f11724f1c227845102ba05b4291864d1be243e20a4c189029202d424284ef116a05fc02681eb0dbe449a0cac173027647cc924418d85524ed20a4c18b029200ec24284d1212e1b7cac0414980e612144da95c3128a0ca421381490c5605ec02e81e102ba4f1c41f88d5107a456c422882b110635fc87c418b8dde13440a2c485035a18040a241898992027c24285a909d6090430b861306aa052c58a929a820f573408a40378c3a019c0c38037020e121471a9133099e59da083c1071c6a0d6a083ce35212a01cc4da95c3274e0ca402e828f020d01760ba84e92b9a0e9a01bc067009a00dc71a9124806f0624033818d031612141a6817b02c24adc9e3883d1082210c8ad883910a621ac82e9273023e3ca4062805d010a06f401b83830965062e0c3818900ce062c3098109069a08b41588504831b13bc0c380e30311062e0d4818b21ee24aca098845107a20ac8ad912d2c1235fa0c5c4ef01c506260c380670c3a480411a41878eea019a0bfc6ef03ed05c62d193d482ab0ac49074153868a05520a3c8c3279504de0398945007e0c0c23d86470621041e4a990f680cf041c03390d282672c744228a4904ae477a083c13300ce0afc083413380ce12a47f0411182ea5592033c0671f2a019c088809c82633d141498f78825b12a47a2411180ce12a415f8f4a81cf1d0470687b4815f48c405740678c3a019c073804d21fe01341f18111025a045483f8035158e443208ac4c909d20452096c4ef20fe038c8894111809a00d408889b5128a109c0bd91a719710446a3581112b225a8c8724115813e16a41b082410d16184c2af961526be0cd2088c175084218649b641098c2652f2073c067011312a47f8406780ce02240848111016a013401a861d025a04540b580e71e0a47a4893412d89a200d430e845714ce11f4026911f0c0a285a088c0b5009a13bc071912482130424935862b0a7a22ac58e8845105601340648ea521d9042601a8109237604cc1ad41098a7a0134478835b0db6042423e942d209619342084109809a0444a9883232045022615f806780ce0424128812d009a02249359124825b1b6c8214109922e019e033812d04a2042401a8131237604ce23e9600826350c4425883f271a0322096c04d1ff2013402c812d026202d45fd8fd708fa299c8254131809a449402684ef03da42b4825412d809a448493596a92165019e30e831500cd049e262854b23be475c2e940d98a7a4c3424483cb0c56086c09c402f82ea18ac017406781b214f48fb930d09120f2c029821b025a04e431480670749036626880d9026e1314099853d23ee4c3424483cb002604c4300802f02ba049a017c02f15ba47cc620413382ea14f4986848907962edc3158132826f134426387b30a7a4c3424483cb002600cc10d86650cbe04e409b860102ba564a097d2532a3a)) (q (ReplayFast.packedGroup 6 0x69e005908a8347002c7d1419d80163e420cbc00b2211065600590fa8323002c882418b8016442a0c4c00b220d061e005907a830b002c828418380163d6a0bfc00b1cf9058e005901682a7002c81741458016436a099c00b20d504c60059090825f002c86e412d80163e92095c00b2255049e005908c821f002c898410d80163c52084c00b222d03de005904681e3002c7cc40eb801642c2074c00b2231039600590d681c3002c77d40db8016447206cc00b1f5102d600590a88137002c85d40998016426a049c00b2181022e0058f7a8113002c831407580164092031c00b1d6101660058fbc80a3002c7ff404d89ce16a41204033856217d2008c00b003641aa005c06300ea038402c8075009a13bc00882b7003602d400590e7223d002e03a804d1e0a13bc00882b7003602d400584c900c6027c02c869100a213ac2d4845706c20904019868b2c2a4d7a031c059008201d402684ef00220adc00d86e309a212a47e58ff905964ca47df80e92009016603a84a900b23fc4070806280eb13bc0088075011201a400d906d009a436499490e721bd022603a84a900b23f84610847d0022022c40f8088811712a40088059088e3fe4994900521ce3f2a044c0c9095200448ea83991fd101d6008808900d20262019d04b0212449a00cc7110115002e06c809b0126004499480750016006489980332925026e00c835a812701d42778011056e006c04d4075803243840498075002213bc0468019200e01d400c801101b64ca4863913281b701d400c801109de0234a2e80da81b301d400884ef011a00648034093802213bc03a808d0032024c06d80d9212a232c00840d98032425403a801109de023404980db08fa006402c80c9244a10e4a2f8245059641748ea847d008243dc164942f05fa312c4228841089a04aa04dc0192129024e00c801109de006c8374075803201648894019803201d400884ef011a12a4049806d01364ca424792c902823efc52a883f11aa4014302948e81370b8403a4093809a01d400884ef011a12a47fc4019802201d400c84ef011a12a47e5401980b20044277801f003101d6049801101361ba402c8063265201d49f1809280eb20fc46a80748127024c04d40ad807a59a204dc059002213bc04480690219022602c80888133016486940938022016427782b7003641fa033c22f10a9018e1048059a3ca0042019c8d3030a0b32008c033002201647ca403381260044033804d00c6016437480331c5238b47a2809905324e345fa92811ef100ce008806700c64c341e580331259024e26880930022019c0268059056e018c34884ef015a039406c80eb01363e6a075c15d28c50366008806700c609ac133847d0c9a51fa056c0930c020044033804d00c6016437480e51ece18147cd84c50b5214f47ab8b630066057422d847d04d5026e30180f68127134404d801100ce018c3748b73246a235446c89ff14f2247434b86990c9a1cb4049828f009a01649d381511ef1026e008806700c60164374812f11aa234c41f89ff10924d3c05180a5000200146a2815d0b3a4c9c0938f3881270044033804d00c61ba4161876f13090166008804d012643fc008809b163a20f442480931fe20164056926d221902b60088b1d107a212404d8093015a3fc2049c0930022019c02680630dd20adc3488035163a20fc46a81330a7a412c7ab911f099e2d5ca499581224e02d423e940b237650b414690ed04da3dfc06492990305024e008806700c61a440964075a9264432032c37110c9018e02680631f3a01340319125012601d407c847d00c9024e031801100ce01342778317214e134437184b501d5018e08780f10126018c5028051012603c4031801100ce0adc37180d905320abc61e8353182d0366031813109a23cf47a48b730c0a036479d41318022019c03182b7055e16a427386e31e960a644b58c3d182e1a8c94740638022019c0318f42825f00446218066821f024c7d840f18022019c070c1c701c1024e0088067021e024c07890068127004403382b7021e0abc049848901f23dfc1368297181504b65028115856e0a1c7bf82ea81cb004403382b701c9043e0088067056e0394049c01100ce026c0498ff301e30a5407840938022019c15b809b055e0b9c4b680930dc613441f580632526235448c8fef09f6176cafb40938022019c04d82b70dc6024c17382af09ce13444b6896b2526305c2ce86a30d660902078c0590b865042070c4d10dc6043c416409b81360044033806509a211f407089bc80cb0044032806681c319e401a894081370044371806680eb00440338317019100de15b8f7f04c500ae3158173234e150409e88f1009e0c4c07881d900560fa40d3400b856e13bc36b86eb0015004607084ef00220adc09086e3009a00dc03a84d1087a010404d82db0146282c23e8845107a29e448e884924721b342ce81150532026474482c50366387208ac4d11e8a3cec30486051e9e3d24249920b2451026e07084ef00220adc09080371dae3d32008c04d006e01d407084ef028a00447cf80b501c604b201bc4d1006e1b8c0f54075813601d476b80e109de0adc1b5410982d60982070c0e1009a04247ce410f88fa02cc4de410980221b8c26880e100825a0423e83b11dae3d2a083d60b0379038601b803b090a1a4421e84d10dc6) (q (ReplayFast.packedGroup 6 0x856272829c84230cec037843a828b504c43c8841096e22ec12686b8827314f409c845882871f0c0cd8144817b050cb17404b8096186c26084e3010e141a025c61d06620adc19782ad0e26012c15b8627065e1c643e4808706620c94a558271017a084410a82bb1b821b146de42119a6634c43628d38817b021c313804b0e2620d4a558f1f06620c9415b82710e3e0ccc2b384e5065e1c643e4871d0e1a0bc457084c3097e02f433692cd04220a1c14c8238842b37f470186cb1b7d05c60b8840d003e085204dc0fd032d000623e84910001006e04d801a80734b3c8ec847d0c9a00e2115c22b0136068a134c4eb09c6014212bc17509820aac37b417f8266022411e81a682b313ac1b04075837201d20a9d38b0f9205161fa80be81df01cc077413f882624241c640f9887601bc0d088ac813701a402840939a561f44694408da5ea0ae202dc6d90581004602d808d025a00442a0805100d2024c0a992e10289024e09691e501360622046c12d00a206a48f28189011a132400885410592016c04f84eb0c2607ac2d483610d162c54b0a826f24c2018a02dc12d00a203e409682e903120044291805102c2016cae694192abd016e096809303f20584008853f0a660ba40c480510602148c02d813e81f3023412b4099a2b60562049c12d02fe01440088099012609a423e80f903120a140b680110a46114c32683ff00a20c0408586d70dc20df40874269802209a4008852302da557a070d5cd01c10266046826881270144034809907fe00441c0816d012609a629e81888127014403480990022148c04684530c9a024c08587a70dae09a2142c05100d204ba0f5c09f06c905fe0bf8541002204b20bfc12d03e20e040d48051002201a48f285c1031205fc197833104de07ac285802d07fe0bf41568da882ff05b40d4838102f201441c081f100d20a14028806923ca0624046838103e200442e0853f0a66148c65382fd02fe4a6c229864d25190a4623e829100a24e6c095400f801e12740ab40018002308216dc00112bd0b560008fc285a3000473242cd80023d02165c0011c2d0a9e0008f3c84a300047e2423f80023efa02cc00100b108de0008fe8842b00047fa41e380023d220dbc0011fdd06b60008ff8832f00047a5418780023fc20b8c0012015012e0008e60802347940288069009600440d9843d008205c40a28161281105c602891e500d2012c0d9808d099206b430e809f09d616a49af82a7048102d6b3492e51db9012e025810f0dc205dc37082970096479402880690036061c04684c907d6042c48c810123d61ecc90781a68127042c93086e10125026e0b0809a809747940288069003618a40b8808d032e061c91793e3052e0584af78845231209d405a81f9149220ac1228791009645ac8b785cf0c9a078c72a41718c5247940288069003613243d3935f120208dc211815d02e208fc04d80b5a4c202d204dd3c7108a20ac41e804104a2026a0b8c5ab096e4794028806900360c0410a81f9036e061c0d3843d052e136c0b8421585060e84a4a875d067e0ce43ac81e1034234020dbc051060201a400d81f902f205040db82150dae57ba066c70b071e0c3c066421d867e0cec19b832b26420872164c16102ca058a028c00100a10b060009008857f000480342bd80023f2a15cc00120090ad60008fe0855f122cad0429f853e0902155c62d079e4f5ca05858509490aa625b868b0d1a1a84b1a425f8c56097a0a5c14b077d0a9e0a5825c80db01b42a0814123564a94384913c85471c6c3848661027d0a86b0a8262803b122c00e41d98b0a076214fc3350bea0a6e2d8878504810a6668a86c51a350a5637095ec85270f9c1fa881c85030224279813322e2061a13ec41f1ba2057413dc79104eb02948aa85c684e724d424b86270a825a4428484a52406098a135c6270099099e75f80c884cb1bc4731404d8f66141200ed389003a0132131c4c10b95098624b8b5284bb0d5494d42598dda2404256829c80ef1b648f5404da4524e2403b804c81bf2c744208853108a21c412582fd01bd08a6378835c81bf037c11481fc84af47940c440e78c5e1294b4b84c1237614f45b189e50b9605d407342538dba3e220e2c047038902b6056818284a34ff400792f4848f1b740dc4243a4c203aa11fd261011108f626d965c82b705a40ad8157070e05ec90a80f283ff1b745524039849600e441c886f03fe3a8207ac88b1a8234dc2ac87df1a51005e24b81410092150431396911d7a1dac00b80f4847703f400d423582e615041a342338a820722118c481224908be3c58253048108ae00d81a28453148c32689e481a7222416140af81a625aa001c16d0f2e2a92000c4df05465a6c0018001015d026ea69809a844f18bc2608500826f13a409b403780f600da014c5d7005100961948418802f009400b40df807a037a10ec4eb0455086e3578348843359a40fc420f88fa3bf20e3c4c3038d08364b187c10f0e172a0e3c6ed08d506760e3801f0339082e0c4801f039508263768b20806700cc2fb400b80165af2035c00b00d504060058100840f002c93f420580160f0a0fdc00b1c6d07e600590f083ef002c77c41eb801639ea0f2c00b20a507860058f0c83af002c74f41cb801644ba0e3c00b1f4d0716005911a837f002c84741b38016433a0d6c00b1d89) (ReplayFast.packedGroup 6 0x8dc15a80df047d01fe133805080cf01140288491001a0114054823f00a205948f2853d285a001475f80c9056a193402f803509ae10fc028862f035213041258a85108a20f44208a7910e223040d7883903fa01fc17d82fd0232046c06b85930b36153c23680af299a0b0c1e986cb00ce22c420587cb041a55fc69640af80a218bc36b822723e605d411b400d815e011402881a9001902be022822900a102361328050808b061c02282bd087a02a40578b1d011a20f2057c05101fa0012022c23f030e01140b580a1107a456c98d82b9015302a40028bf300a102a603d8000814b14c491d408b90c20bfc39a869a804f001400ec1ad093e061a006c49101ce0af2000c0512146003400084e3057e0ad41688297004e02bc0a540018c36138c15b82bf0de200049c9400d800a00340c384c1093e00740d6400d802a001477e847d091606b415a82bd26a216a413e823e800b065c0548fb10116094c052812d0982031c00680a91f123eac7af829709b604147b6862f23de095c0b98f8d270e0014b34410581163e2409680c702160ffc2038f8d01e23eca052c12d015a3e5421e82cf014903c63168440818f029429e81ab014620f47898f9d28ee04b2052cfab001b022c7c480151eda003448a884727c500367208e3d01e21b7400a8f6d0bae1a6434b872d02c20294422883d10862474415915b0216016493093b322de0dd41b98407080a002400681e903ce09540918873120e248c4e2867f0b4a15440be80c70209048e08583fd080a0a5caf586cf09360294422883d1056456ca7c916f07ba00344a8815702fa2152078c0a91f61022e054808b1f6102b624895548117070c04580a90dea065caaa847d0922048a045c19702922f0400881a31eda10b404593a701e210fc8d382cf0305022e0cb8bc1015200447b6819d0c62070c043828f0116053c0fc408b80223db40fd81cf015a2d3c04541c3825a08540cb4149802a3db400881491f2a05c610782a4829300547b690a30021048e1528f94815302a47b68011038e02a47b68f89024605c40a441b59ade35241f389e32c9505267c481230386042a091c0a91eda00440a486ed0c5a1e9c66181b51f2a032492c8669024627020dac0a91eda004431686ed0a1211f4088c6ed022102a60968197002a3eac27282b32676098c7ca81d501523d540da80d321f106d60ea84e50566130c157933b1f12098c7ca80a91eaa034c7c585a3036907560ea80151f55075609684c303aa093425b85ab0b5a076434383a1292a0b2c724809b02ca09ac70d41d9825a18bc261824d095a45ec7c4859d03aa098c7ca843d029206c47c041d58986052437687a905660a9c14195d504990746151825e825304a4021414983a23e240a48f6d02c249820e8c12d038f24a40cb4149825a130c00a82631f2a10f40e3824d095a167499d8f89029208f40f14149825a357c23e84c3038e0934256933b0291071e096862f038e0b346af91e308fa05220e3c12d032e13940e38f89267607520e3c1d9038e07420efc7b91ae9076623e84c303b256847b641d98352075627281d106423e220e8cf6d02da49820e3c2b7029305240e3816902ca0da47c641c79abe11f431791ef0566130c04f801509ca07341318f95256e557c3268e431f563ecc291821b0f72566c2dd8cb682933e2400a81490d62071c0bd81d102e63eac8e78f5e83a33e240a486b104c63e54020862f0b9e148c22783ef1179071e930815d1abe18bc0ec85ce83871b847d94171880e3eca0a4c19709862cea088c4c30c5a1e9c0a24103813e139412040fb82961e9c31382a081371ecc2728209013e130c00a862f1abe05d40e6809b1155034e02080a72cd2211441e828f1056456c8de80be8137160c0814059852e034a013c4c30615005602c814900a200540a484c1004e0ad202cc1490532026c02c8149057e0a6485180fb0292061a07dcb1d108222ec4228a49053203ec29192e70f22171a07dc20f290101662d48015029224dcac4817301f607e401e805881f7071c00a40278de611aa00ac29901f608d408882bb0c320a6477e84e3275a08d407d85a905ae05c40ef80330556009c00a81750386074414594c903aa088a0efc4c10b52588a0b8c29909c64eb416c86191dfa0b0411a80fb0292077c158899b02e10ac6158882f02e10aee30c8efd0582138c0a482bb15190b0626084e30b52160c2bb80330b950aee53f81710fe21f5c5868a73063a2a52088c2991dfa08d407d84c10c3216a40d4896713120a24143838102ea04440f896bb12b6160c1d583bd076e05944cb897512e225e41a888a307a21fc445742ab8ade538211ac6190532130407d936109c616a414f824105561a3c38482350f6a15ac08842ab8982138c17782358ad64b9a069c3eb01a506ae02080351f2903ee14c958909c618648bd85a9162a052407e823506aa052c07d82d521f200f487140fb81f606ac42c91971335052e1aa804b0982138c2d4824102960d9a14cc14900a10a167058ad883eb211448e95f680cf1d4c033414983ea05220a3c4d709020fac0a34271806a2c74422884114f220e41628bab010109be3e580210df6345a06cc0d90022006c098409381261fac3ef8d40807b00f414b966884c709bc0cb421b89ca027c10d826284df1394206424d8c5e25f211cc63515c1)))) (q (q (ReplayFast.packedGroup 6 0x20a3c003063d035606a80008283000c434413b85660002060c0c1000104d68f780008267000c865412f8006438a096cd030001048e5b780008243115c00041158002000c0904105ab9a000207ec003264103ee8c2800081e3555400040e7a7be0002072c00329b1038e00186f6817302e400040e180063a3a038c071000101be037800081bf000c86f40dd80061bea06bc0030365034e006824081a3000c81940cb800604ca063c003055903160018434817f000c21b40bb8006434a05ac003025d02be0018288815b000c14640a980064362053c00301c90296001826c8063003401840a19622000204fc18f000102360c9800080e713a4000406989ca0002032c0730001018600190e3037240aa02ec0ad0001016e001906c80931b7484a40478002000c1084045867e0ce40d0402580060e8a00fc003050d003e00091cf02f62c9405d80bf000a015c14782708007003c0b480010092003c0b2815d0006011c00f804509ca00942068635011a0adc30e90351da20182024c001001e05940ae8003008e007c02284e5004a103431a808d056e18742468e770269003e000805d0006011c02284e5004a103431a808d056e18740348005006a029c41e804909b6330402d915b001e268a02ec0010006011c00f804509ca103400a910c808f0004022800309ca4cec00a9133008e0004001804509ca4cec02e80d080c304ec660405d800205940ae8003008a139401286352676023415b861d091a3a2c09a40478002011c21e8069000a00d4a04405b82f624fa023c00100060114272933b081a444a022c001008a4e9c1478069000a00d410c80010006011415b861d00b90116022800100d20014074843f00be011c20d81e4808f07c44788002808b032402280030416054433180e900060054095810d1e2620f4000854900060adc30e8069000a00d45d78f1723f101160018015019204ac13f8003002a22d402285a3008e07e40b4820100ca03dc468817313d5011e000804501c2000c15b861d09920742022c00100d210fc001926b0932084c16781e4800701140938047000601840004003808a000c050812a80a3136c3dc86072c7d011e000805b008b0004056800100a2555423e8045008e014404f9133014300040348005006a01b204fc00100d20014aaa847d008e00d4152910d00db0584052405192520002023d0a30007000400180510312011c9cd847d054a072c000939b08fa01cc2758069000a00d4036864d024e05840508845107a20ac8ad80b52b2e07e2036c00100d2001401a80a908a1011e0008051008e03a4028cee9000700040288e590c363adc379806d000600040068069000a120427584c10b52558414f88c31d81000e00080511cb23adc036907f000239648898069000a017c37986d7006a44540b08003014243a44209555046620e423e92b5208101b687f8171224901460008189013e01b4152847d2736000402881ee813f00040c485d700d20a44093809f02c2557c29180c9008e03a44a281990336073c98181f8813f000403485d703120a440548363013e09fc275864d2b5e0c2416482f9000a5124420885317060792054c8bf108e5124093409f800213ac103801703f101b603681be811b0004272818c80ff1b640e540518002038c028406d8002038c0e540678a7a131496d405b808e03a2028c1c5000101260008069000a573477881f31e090116022907e803b0054017801d1dfa11f4022c2a5212900be000800d098207ac34584eb06c216a430a8b15009603ea00ec001001a130430a84eb0b52005400e80cb000a00ec01780450a464b9c1a3879102ba05e43d5829f0a9e0124871906f0db22a92024c0010196001475b80150092051c8434049868e057413d92e6805f1504017404580023adc00a804500023adc00a800100762c7442093ef10a611f42408d03202a471436b80c500b201f406e4045a0d2403c0b284812abd00be97381c9068e1e4487b90cb02ba01040ff401d801a0004260801509d60e041b8822f005600740678167051205e4654402b8002032c002401d80021854260801d08fa4f7a013ceb7000100761b88381004e1e440b4801c804f130430a85a910f10076006800100f613040f584eb0b52185458a80150896406c1448ca91ace0bbc347871d0c86192410e8d6309fe013c1768225044201c44738d86802f034c000400d813e00060068001002a00aa000c0510982009c017801d002e1494000401d801a0144a9582610de60014731801c802f00bc15f8051002e0014006952b011a0072017c2bd001a01442a0802f04b20afa017c2bf015200342a080510c4e1304106819f009a10d418f8c5f18ce2fdc2f082b8802f0144313800d0092125c00b806d2961009e00680510a82189ca95802701e2141402d8791005e06ac56c402f801a014431385050f6215040e480f1009205049528016804f003402885410c4e54ac01387911ba24b9c2e7859d02ba09cc0d5802f107a01140db80a504a1011621e889d09b60ae2013c00d00a254ac0138915108e504c1d4402f963a0012013c00d00a254ac2e386990dae016c73182b504c2009a009c07b0229003600682bd0026001401a80a9047e05ac05282b880274794022400d80ce0034022807f035a011402884910a7a450c009942d23ca001402584c1005e) (q (ReplayFast.packedGroup 6 0x504c422882b005a018c1be402da9a602d2000c003082a10943d984c90c5200641da88290a1a12b4023800100e20522010c121014d006600180f70f661324aea86bb25b6019c326852308a60622001c02f035200640258033000e18a400185230a7a062401685fd06f900660258021005e06a401980b503f20ffc003803d203a18a492980191041012e01781a9006602d40fc83ff018a039a01ec007099203dc0bc917f018a2f72019c4c9013500be0178627005e18ac093402f804200bc05a81f9007a032a017c05d026a142483f847d0289008626487ad0142008409a85091cc60014017847d0066424c00b804b00ba41fc8428ea72826024493891e700be13545d7883d096e03243269278806700cc05084c90042001409a87a7018a00bc3c881470146181c04c86a91ad5026604c8102814743cc0b694852342211204cc5bb19a63332019c021026a00bc02e87a7226a43e488a9097282605b441e916d013100863d38021021d00a63d384c90022035c74e81d7034e05f42d480330ab60972010c02103f202d42008c61014200a43d380c5002a04aa050c7a70b8a028487c86270c560314080816917b902863cf87a70c261f042de86270c56010c0809259016a03140508011014a3dfc60640a1816a031408081a7052a04c2048c00927de148c088809d0bae1304025810310f217348e686a10f661eb4354812d0142028c5ff8577012205e2051c0090222425a050c75717fe3aaa04ec01d0012424a020c4c1282620f43138041087a05ac26d93008013056c04e81a90011027604e805d015e004a04ec015226604d404b819320ba080487b405785862c0c14780570141002604f801d0146027400440a38986063a04ec4c30dae060a004c13b2aee1a4401d843d01460fac02c810b052e06e49f791e7108a20f441b824f04923dfc399864d105609e413b83d1001207a4040865b023223f404e8f21226a2714200811b21e6077482c409d87d6246414b84db01fe4a4c04e859e815f03e409a819302e603e40578041031a11f409a862f00d206a40ad809701c62c743e591e710823094102864d107230ac94487110142048c0a0821e82e703e40b98193026905ce07c80af02b601a4260814f031a11f409a86d7183600fc58e88411072211453c8a49006a2b6434b864d2512028414782c5070e43a2073cc610042043a002c00501cd031e1948327018d053636e8b8680f701ec0a6405580f60152052c07b0149001624b800482e31254002415b82b600120b5c6dd050904fe3e5813e80eb001c03a4145899205120b1c27d000d03d63e580f482bf090c05a4139898e04e20abc4a70551004e009809e82ab09a40b8403384d200ca02dc05b0295050e0af8b82811b02340ed40b9818e02e2092c26b000d03de00382c88017001c00540ef80d22c82075c0690a0d035e00a822a819b09a458a40cb800e079205dc007030902a60038162814f001c07b4097812e001a01bd1bb006d027e00b94770169016e0b58142802f016c00b80d080b7016c05a8097826a055c04b88c880b702a401f80170902016c0b094492abe4adc41e88410e66230441c83db1e260474906409b80d254fa048c4b7209a4a6a035c0cd1e0d005e054806b025e02d4048813b007e01a409a81650326005a035c06b012300fc440805a80d702d43e58069007e0a7407181650136005e00b8132807f02ec02e80b4807308b4071401b8022049a003c0070072035c08a801b019600540b9819b01ae045406e8043025d006e003806b0036029a01cc06b000e47dc053400780d603a4003801b80e606a401f80ee800f024403584f300d6006c00281f7013e04540ca8b1d000e1314420803901d5027e00d81ec8123049c8fb8541031204540aa817315ee027a035c0b500d6049c008805f019e04840c48a6708fa0244125816100f1024604880c88243004401a843f090255dc26b8121107a210446088391176121c9e583db244e0d8c31e811d0e6623a407f850282432c740084091833a0624a09809100d606740c481152aee049c0088481006a118c0678845107a210445488c1107222ecaf483db244e0d8c12281190a461934399839505ea50dc0fc8121040e0be41ff88b5073a0e5c9e594750eee18f4281409180d606740c481150d22049c008848103e200d40cf94b30cf619f4a248841107222ecaf483db244e0d8c0928090833f01ac093831b1185067603581270022477c95d864d016a04f63df81ca816f0374047406b80d605cc09e8189022a02dc0cdc54115ed04f60cd8006816f112c08a8015013f0374021810e80d7118c0358189022a13240b980150a8218ac09e898d16be49a42e6809f29d202da035c01b000a017c533847d00d64a0a0cdc2f705e2505a07cc1150311024e049838c80071e9c96a4001800603e4000415382a60002077c00301de00020a1c1430001026e04d80008333000c0da4197906a00020bfc00302fd040e08180008327000c12b418fab4600020c6cd5f0001061e0019166830708e4000417d83d600020acc00304dd00360068159000105c6006829e82d7003414d416780060a020adc0030475055e00190bc82a3056c000414f801a08ba083c107000104de000800d026d00fe01f8000829700340e6408f8006023a010c003004101ae001806a8203000c08041498606) (ReplayFast.packedGroup 6 0x1b5c0a390f9278e0e6c0798845108609141478a7910d603ec08392df023201f42cd92b710661cec0358f688037006c0088019087a4f1c41e81630b3a16a475c8aeb1139006e0088019278e20f48ad8003000204540cb8e630dae191c0138065045a10f43df827502c63da42ce804f113a00c426d80c302a243ca00cc001022a000c01d8017004e01b406f40118006027c008905f00064f1c42088bb107a000408a84c1007606a400d904b244e3c4c291801920b1006e013806d20b100460018881278e21044298001022a00ec0d492e12a6e148c00891270982447c00cd20f24860d1a008c00300764f1c42088532a6e050c9708b29023e210c4358839108a29e45248001022a398c01386d7020e0ff420283ff1e421efc984808b089a2234a298080801b000c01a85a9009e000c58e88451492000434b8ad90c9a1e4407681868017010404e400980120452002c015226a003c822400382b600ac00d40018002000c313862901b9000e0008003000a1bb4086400580061d643ab8339065a001405f80ab1e6d0016001800524d6002c086400580060014086805d00170024778400580061324005800d000a0042006c4c90006002c19c832d017e04143ac8757067a005ca888f7f0ffe3cda005c1d701c20b6c746805d000a49c474b40038006000436b84c9001a12b400586ed000a052c00c815d0b7600a4004802d013e4f1c4228a790042029401282c707f6024c84b402180320574014800b00121324002809f278e211441580010006003437685ab0b5a021c0ab83c12cd60082016c00b00520024abb800d003216e40ae80010006132425686ed029600142d585ad010e055c36b93c7108a20f44218a79119a21ac016802f078252540bc80c5028e053c16382c507b2091414780bd006605ec0de811900fa0474a1b92b705a61dac631403387f20302017c0190002002c376802900121b5c001800d099200142dd815d278e211453c883d119a00bc07280a5095a052c7bf82c70126051c89a850525c20182017c0a52b361934064802d1efe533475d81bb1a2100b6097805101bd00a600c815d0992002c00280010dda01740018029007e481c421886b222a07048864029801a00640ae84c90016001402e859d004600a40ba805d240e20f48ad9041172643a2014c0290015008e04b907e8033000400184c9001a12b400586ed02960064011802f005a002c00c805d2082025c092839e805f05840d4802d0032000400586ed00ba00bc82281250a8203140a385cf0d6232aa017c00b0032000c02e910d0002000c264800d095a002c376814b0c0e1ee4675402d8992002c00c80010006003425686ed02960594011402980ba41fa011c05d17da44543dc910c8033132400580050002003400c81650012000c376809f278e20f48ad843d0b3a1b5c01190970362424a011c09f263605dc89a40198032008c099804d01a1008e264800b000a006400480010006003425686ed029616ac2d6808702ae1b5c01087b30a0a2b741e085cf00c21c240528f7f01ea024c09f87e31212332a010d0f320ee060487c401980161324002809f0002002c37680090dae504c4228a79052e0b143a485f0801702d400c802103f2002c0d29206804302d400c800d0b5616b4000808702ae1b5c1e0807500421ecc2e78523100e00640c48165006a000436b93c72abe210442992c5016a01f402c40218032001c00685ab0b5a00040438157000605742dd85b9004606249e3883d1082456c41c80292d660f0402a813702ce0084440931b021100a605a815d004606249e38845105659ac0fc4023801a057405a80190b560004043926b02723dfc23e848900f2017c0af4019800e00342d585ad0b3a0004043815702b6004400c81790782008c0c481710271008e001843d02fd006600c815b002202a400181a7100e062421e82ce8033000c3d38022801b00040438157001a0062011c96300510066264810300310036000808702ae1324081803501a600bc29e852300e60034286815d00450036000808702ae132408180d3005e14f426580030dae00b42e8815d240e00cc0c8818b0f720032019c001010e055c264810301a601cc0178523005a17440ae80b5240e210445d8845123a00d426580030dae489c08481d301b500b6000808702ae1324081802d005e000c3d986b112c617240fc8c23184a30bc5ea85dd02de02ea017c02f000100b62648001010e055c081802d005f240406e40298f660004358815b01b200a408080c503bd00b62648001010e055c0698073000614cc2b3806f066e0cec08980b88047481c42088bb0312489c074401982b6006a006c1f50169000e0008087099205f42d48613019a055a000c0330002043c00c80b5000602a400886e1052e003403a4003816a000c00c86e1005a008c008402d8032049a006c0190002000c3d984c9050604a40cc8d49001a0fec7158b06804702d414b8007037230f461480c701fa0a0c03d821701110066000810f002a000c12d80428003000c3d984c90002006400a809528160f3c31885870b5a207404687c88033049c016800100061ecc264901d0032008c353806702fa12b42d68152804702d40088003005a00043d984c9203a18a400c82830d4e05f405292470f920a4c011402d80061ecc26486b9096e019c0c4800307da))) (q (ReplayFast.packedGroup 4 0x1402e8007024d001600280070002002484a8001022a000c04f80092826211448e801d2126012400584db090242140598196800b001c0118005000e062403486290006027c07780f10dae11f483f8015221a003c82040058006001c04f90810316025c3158069026a063436b847d0009001e0018011035200340c4853d098a001c01f80010032006c314808f010e004c2a48d510cc600840338baf0eba1d640f08045022d008600087ab101a2e3c0fc401b82fa184c907924304050066087800d8036006402e80010006004431384c101d6444c36b80f108fa00fc58e8845107a210453c883900ae091488a822d001a14c4886401b80ba000c00880f108fa51dc820935121fd006602e800100060044078847d28ee00fc7bf8439014a302460980ad1b1200d458e822d21de020c042805f07ad00460b08001022a51dc00880190006000400d888120b9006600880030002033c11893c72abe4adc41e88410e66230441c801b00be0f6c00c811d0bae23a4a28401b8002449200cc0011e2644ca008c003002200649e38841107220f442288a90042006c2a08001022a13049aa912722f24adc05883db019219347898245023250dc89a960505f2483c0a3921b21f1008600d8003002200642a08001022a189c0d4848b01aa398c01380390ac6) (q (ReplayFast.packedGroup 3 0x2400684c5000d003600080f8800f000c0048001022a001c0c480530a7a1184326813c8013003400281770012027400680092826211448e8bd70009002602e8001222601740008009000a000c58e8845123a003c14b824700ee42ac057907c801f00140018b1d108a29e4203814c801b1b84002400b81c6398a004c009000a000c000807f004e1b8400b4009800200143e580e300123ba407c4009800200143e580e30c2616a413480030896131401f803702aa016c2bb8470800f000400280031efe029400f8158800b0004003800500ba00240988015016d0026002800900ba14f4a0581f9002a032c100812a8013) (ReplayFast.packedGroup 0 0xa1f2c0018001000e02d40058016800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38064 : (runProg 6 (evenMask 217) (s38064,get4 s38064 0) p38064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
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
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h13 h21 h22 h38 h52 h55 h72 h77 h85 h108 h110 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s38064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3298,Z7149,(R u1 Z3 1)⟩,⟨(R Z908 u22 22),Z4160,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1621,(R (R Z4780 u8 8) u72 72),Z1621,Z1621⟩,⟨Z2435,Z5848,Z2435,Z2435⟩⟩,⟨⟨(R Z163 u8 8),Z3521,Z7452,(R Z163 u8 8)⟩,⟨Z1136,(R Z4344 u22 22),Z1136,Z1136⟩,⟨Z1822,(R (R Z4899 u8 8) u72 72),Z1822,Z1822⟩,⟨(R (R Z2641 u116 116) u119 119),(R (R Z6217 u52 52) u116 116),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R u27 Z522 27),Z3780,Z7738,(R u27 Z522 27)⟩,⟨Z1330,Z4516,Z1330,Z1330⟩,⟨Z2058,(R Z5214 u22 22),Z2058,Z2058⟩,⟨(R u57 Z2921 57),(R (R Z6586 u52 52) u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z4014 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1500,Z4652,Z1500,Z1500⟩,⟨(R u108 Z2262 108),(R Z5472 u22 22),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3137 121),Z6805,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3316,Z7205,(R u65 Z26 65)⟩,⟨Z932,Z4212,Z932,Z932⟩,⟨Z1646,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1646,Z1646⟩,⟨Z2469,Z5974,Z2469,Z2469⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3578,Z7512,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z4390,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1889 101),Z5072,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2781,(R (R Z6333 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z577,Z3830,Z7788,Z577⟩,⟨(R u27 Z1376 27),Z4550,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2112,Z5338,Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R (R Z6675 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4048 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1528,Z4696,Z1528,Z1528⟩,⟨(R u37 Z2290 37),(R Z5506 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3193,Z6855,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R (R Z7253 u52 52) u116 116),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z982 91),(R Z4256 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4824 u8 8) u72 72),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2516 121),(R (R Z6015 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z352,Z3642,Z7545,Z352⟩,⟨(R Z1223 u22 22),Z4438,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5126,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2804,Z6392,Z2804,Z2804⟩⟩,⟨⟨(R u108 Z606 108),Z3873,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1393 91),Z4584,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5417,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2977 121),Z6737,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4086,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,Z4726,Z1546,Z1546⟩,⟨(R u110 Z2369 110),Z5571,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R Z3258 u119 119),Z7050,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,Z7401,(R u1 Z99 1)⟩,⟨Z1026,Z4300,Z1026,Z1026⟩,⟨Z1763,(R (R Z4855 u8 8) u72 72),Z1763,Z1763⟩,⟨Z2574,(R (R Z6154 u52 52) u116 116),Z2574,Z2574⟩⟩,⟨⟨Z488,Z3708,(R (R Z7682 u52 52) u116 116),Z488⟩,⟨(R Z1250 u72 72),Z4474,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1985 101),Z5171,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u55 Z2868 55),Z6534,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R u13 (R u6 Z673 6) 13),(R (R Z3984 u8 8) u72 72),(R u13 (R u6 Z673 6) 13),(R u13 (R u6 Z673 6) 13)⟩,⟨(R u91 Z1425 91),Z4616,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2203 108),(R Z5445 u22 22),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6761,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z829 u72 72),Z4120,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1571 27),(R (R Z4759 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2392,Z5736,Z2392,Z2392⟩,⟨Z3275,(R (R Z7114 u52 52) u116 116),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3303,(R (R Z7169 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z914,Z4172,Z914,Z914⟩,⟨Z1627,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1627,Z1627⟩,⟨Z2455,Z5852,Z2455,Z2455⟩⟩,⟨⟨Z175,Z3546,Z7460,Z175⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4354 u22 22),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z1846 108),Z4917,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2646 u119 119),Z6222,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u91 Z544 91),Z3786,Z7745,(R u91 Z544 91)⟩,⟨Z1350,Z4526,Z1350,Z1350⟩,⟨(R Z2062 u72 72),(R Z5314 u22 22),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2932 121),Z6598,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u13 Z738 13),(R (R Z4022 u8 8) u72 72),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1506,Z4660,Z1506,Z1506⟩,⟨(R u108 Z2266 108),(R Z5487 u22 22),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),(R (R Z6825 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R (R Z7211 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z936,Z4222,Z936,Z936⟩,⟨Z1650,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1650,Z1650⟩,⟨(R u110 (R u108 Z2473 108) 110),Z5993,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩⟩,⟨⟨Z300,Z3603,Z7523,Z300⟩,⟨Z1182,Z4404,Z1182,Z1182⟩,⟨(R u101 Z1893 101),(R Z5090 u22 22),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2788,Z6338,Z2788,Z2788⟩⟩,⟨⟨(R Z588 u44 44),Z3840,Z7795,(R Z588 u44 44)⟩,⟨(R u91 Z1380 91),Z4558,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2138 u44 44) u46 46),Z5371,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2949 57),(R (R Z6689 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,⟨Z1534,Z4704,Z1534,Z1534⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5510,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3199,Z6862,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z7260,(R u65 Z63 65)⟩,⟨Z995,Z4266,Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4828 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2532 121),Z6028,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u65 Z434 65),Z3663,Z7633,(R u65 Z434 65)⟩,⟨Z1228,Z4448,Z1228,Z1228⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5135,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u55 Z2815 55),(R (R Z6478 u52 52) u116 116),(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u108 Z610 108),Z3879,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),Z4592,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2160 110),(R Z5427 u22 22),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2981 121),Z6743,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z809,Z4096,Z809,Z809⟩,⟨Z1550,(R (R Z4733 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u110 Z2374 110),Z5579,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R Z3263 u119 119),Z7074,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,Z7425,(R u65 Z116 65)⟩,⟨Z1036,Z4312,Z1036,Z1036⟩,⟨Z1787,(R (R Z4863 u8 8) u72 72),Z1787,Z1787⟩,⟨Z2586,Z6168,Z2586,Z2586⟩⟩,⟨⟨Z499,Z3718,(R (R Z7693 u52 52) u116 116),Z499⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4482,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1997 101),Z5176,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2875,Z6550,Z2875,Z2875⟩⟩,⟨⟨(R u13 (R u6 Z679 6) 13),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u13 (R u6 Z679 6) 13),(R u13 (R u6 Z679 6) 13)⟩,⟨(R u91 Z1429 91),Z4624,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2250 108),(R Z5454 u22 22),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3090 108),Z6785,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4130 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1585 91),(R (R Z4765 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2406,Z5749,Z2406,Z2406⟩,⟨Z3279,(R (R Z7124 u52 52) u116 116),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3307,Z7191,(R (R u1 Z18 1) u5 5)⟩,⟨Z923,Z4180,Z923,Z923⟩,⟨Z1634,(R (R Z4792 u8 8) u72 72),Z1634,Z1634⟩,⟨(R (R Z2461 u44 44) u46 46),Z5871,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩⟩,⟨⟨Z187,Z3566,Z7467,Z187⟩,⟨(R u21 Z1149 21),(R Z4362 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z1855 108),Z4975,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2753,Z6308,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3813,Z7762,(R u91 Z555 91)⟩,⟨Z1354,Z4534,Z1354,Z1354⟩,⟨(R u57 Z2074 57),(R Z5320 u22 22),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2936 121),(R (R Z6614 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z757,(R (R Z4032 u8 8) u72 72),Z757,Z757⟩,⟨Z1513,Z4668,Z1513,Z1513⟩,⟨(R u108 Z2270 108),(R Z5493 u22 22),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,Z6840,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,Z7233,(R u65 Z34 65)⟩,⟨(R u91 Z964 91),Z4232,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,(R (R Z4813 u8 8) u72 72),Z1654,Z1654⟩,⟨(R u110 Z2477 110),Z5997,(R u110 Z2477 110),(R u110 Z2477 110)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3616,Z7531,(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4420,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1897 101),(R Z5098 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2794,Z6370,Z2794,Z2794⟩⟩,⟨⟨Z593,Z3859,(R (R Z7814 u52 52) u116 116),Z593⟩,⟨(R u91 Z1384 91),Z4566,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5398,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2953 57),(R (R Z6697 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z784,Z4070,Z784,Z784⟩,⟨Z1538,Z4712,Z1538,Z1538⟩,⟨(R u101 Z2316 101),Z5529,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u110 Z3203 110),(R (R Z6878 u52 52) u116 116),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,Z7267,(R u65 Z70 65)⟩,⟨(R Z1011 u52 52),Z4278,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1735 u38 38),(R (R Z4838 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2548,Z6114,Z2548,Z2548⟩⟩,⟨⟨Z463,Z3670,Z7647,Z463⟩,⟨Z1234,Z4458,Z1234,Z1234⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5154,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z6496,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨(R u13 Z628 13),Z3883,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u27 Z1401 27),Z4600,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2185,(R Z5432 u22 22),Z2185,Z2185⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6749,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z816,Z4104,Z816,Z816⟩,⟨(R u27 Z1554 27),(R (R Z4751 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u110 Z2379 110),Z5662,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3267,Z7086,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7434,(R u65 Z126 65)⟩,⟨(R Z1040 u116 116),(R Z4322 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1808,(R (R Z4876 u8 8) u72 72),Z1808,Z1808⟩,⟨(R Z2590 u116 116),Z6186,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z507,Z3756,(R (R Z7708 u52 52) u116 116),Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4500,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2017,Z5182,Z2017,Z2017⟩,⟨Z2901,(R (R Z6556 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨Z709,(R (R Z3998 u8 8) u72 72),Z709,Z709⟩,⟨(R u21 (R u13 Z1455 13) 21),Z4632,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u108 Z2254 108),(R Z5461 u22 22),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3105,Z6792,Z3105,Z3105⟩⟩,⟨⟨Z883,Z4136,Z883,Z883⟩,⟨(R u91 Z1592 91),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2418,Z5770,Z2418,Z2418⟩,⟨Z3283,(R (R Z7133 u52 52) u116 116),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3312,Z7197,(R u65 Z22 65)⟩,⟨Z927,Z4190,Z927,Z927⟩,⟨Z1641,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1641,Z1641⟩,⟨(R u110 Z2465 110),Z5962,(R u110 Z2465 110),(R u110 Z2465 110)⟩⟩,⟨⟨Z191,Z3572,Z7502,Z191⟩,⟨(R u55 Z1158 55),Z4372,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R Z1867 u116 116),Z5066,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),Z6314,(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z565,Z3820,(R (R Z7772 u52 52) u116 116),Z565⟩,⟨Z1358,Z4542,Z1358,Z1358⟩,⟨(R u121 Z2096 121),(R Z5324 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),Z6619,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z768,(R (R Z4040 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1524 u22 22),Z4680,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u108 Z2274 108),(R Z5498 u22 22),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3180,Z6848,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R (R Z7244 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4244,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1658,(R (R Z4819 u8 8) u72 72),Z1658,Z1658⟩,⟨Z2481,Z6010,Z2481,Z2481⟩⟩,⟨⟨(R Z347 u72 72),Z3633,Z7538,(R Z347 u72 72)⟩,⟨Z1206,Z4430,Z1206,Z1206⟩,⟨(R u101 Z1902 101),Z5102,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,(R (R Z6386 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z602,Z3863,Z602,Z602⟩,⟨(R u91 Z1389 91),Z4576,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2148 110),Z5402,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z2973 121),Z6731,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z793,Z4078,Z793,Z793⟩,⟨Z1542,Z4719,Z1542,Z1542⟩,⟨(R u110 Z2362 110),Z5540,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u55 Z3219 55),Z7042,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R (R Z7283 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R Z1015 u52 52),Z4286,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1759,(R (R Z4846 u8 8) u72 72),Z1759,Z1759⟩,⟨(R Z2562 u52 52),Z6136,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z478,Z3694,(R (R Z7656 u52 52) u116 116),Z478⟩,⟨Z1242,Z4466,Z1242,Z1242⟩,⟨(R u37 Z1971 37),Z5161,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u55 Z2861 55),(R (R Z6518 u52 52) u116 116),(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z3976 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u91 Z1421 91),Z4608,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2195 u44 44),(R Z5441 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6755,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4112,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1564 27),(R (R Z4755 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2383,Z5710,Z2383,Z2383⟩,⟨Z3271,Z7108,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z139,Z3512,Z7441,Z139⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z4334 u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨Z1815,(R (R Z4887 u8 8) u72 72),Z1815,Z1815⟩,⟨Z2594,Z6198,Z2594,Z2594⟩⟩,⟨⟨Z511,Z3763,(R (R Z7729 u52 52) u116 116),Z511⟩,⟨Z1307,Z4508,Z1307,Z1307⟩,⟨(R (R Z2034 u8 8) u38 38),Z5190,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R (R Z2908 u116 116) u119 119),Z6570,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),(R (R Z4006 u8 8) u72 72),(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R Z1495 u85 85),Z4642,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2258 108),(R Z5466 u22 22),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3117 57),Z6797,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z898,Z4150,Z898,Z898⟩,⟨Z1603,(R (R Z4774 u8 8) u72 72),Z1603,Z1603⟩,⟨Z2431,Z5813,Z2431,Z2431⟩,⟨Z3293,(R (R Z7141 u52 52) u116 116),Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3299,Z7151,(R u1 Z6 1)⟩,⟨(R Z909 u22 22),Z4162,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1622,(R (R Z4781 u8 8) u72 72),Z1622,Z1622⟩,⟨Z2443,Z5849,Z2443,Z2443⟩⟩,⟨⟨(R Z164 u8 8),Z3524,Z7453,(R Z164 u8 8)⟩,⟨Z1139,(R Z4346 u22 22),Z1139,Z1139⟩,⟨Z1825,(R (R Z4900 u8 8) u72 72),Z1825,Z1825⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z6218 u52 52) u116 116),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨(R u27 Z531 27),Z3782,Z7740,(R u27 Z531 27)⟩,⟨Z1331,Z4518,Z1331,Z1331⟩,⟨(R Z2059 u72 72),(R Z5215 u22 22),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u57 Z2929 57),(R (R Z6587 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z732,(R (R Z4016 u8 8) u72 72),Z732,Z732⟩,⟨Z1501,Z4654,Z1501,Z1501⟩,⟨(R u108 Z2263 108),(R Z5478 u22 22),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),Z6819,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,Z7206,(R u65 Z27 65)⟩,⟨Z933,Z4214,Z933,Z933⟩,⟨Z1647,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1647,Z1647⟩,⟨Z2470,Z5986,Z2470,Z2470⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z3579,(R (R Z7518 u52 52) u116 116),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4392,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1890 101),(R Z5073 u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2783,(R (R Z6334 u52 52) u116 116),Z2783,Z2783⟩⟩,⟨⟨Z579,Z3833,Z7790,Z579⟩,⟨(R u27 Z1377 27),Z4552,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2117,Z5339,Z2117,Z2117⟩,⟨Z2946,(R (R Z6676 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z774 u77 77),Z4050,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1529,Z4698,Z1529,Z1529⟩,⟨(R u37 (R u13 Z2291 13) 37),(R Z5507 u22 22),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R u110 Z3194 110),Z6858,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3376,Z7254,(R u1 Z43 1)⟩,⟨Z985,Z4260,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4825 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2519 121),(R (R Z6016 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z406,Z3644,(R (R Z7557 u52 52) u116 116),Z406⟩,⟨(R (R Z1224 u8 8) u22 22),Z4442,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1934 101),Z5128,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2805,Z6458,Z2805,Z2805⟩⟩,⟨⟨(R u108 Z607 108),Z3874,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1394,Z4586,Z1394,Z1394⟩,⟨(R u108 Z2157 108),(R Z5420 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2978 121),Z6738,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z804,Z4088,Z804,Z804⟩,⟨Z1547,Z4728,Z1547,Z1547⟩,⟨(R u110 Z2370 110),Z5574,(R u110 Z2370 110),(R u110 Z2370 110)⟩,⟨(R Z3259 u119 119),Z7052,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3446,Z7403,(R u1 Z100 1)⟩,⟨Z1027,Z4304,Z1027,Z1027⟩,⟨Z1765,(R (R Z4856 u8 8) u72 72),Z1765,Z1765⟩,⟨Z2577,(R (R Z6155 u52 52) u116 116),Z2577,Z2577⟩⟩,⟨⟨Z491,Z3713,(R (R Z7684 u52 52) u116 116),Z491⟩,⟨(R Z1251 u72 72),Z4476,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1986 101),Z5172,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u55 Z2869 55),Z6536,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u13 Z674 13),(R (R Z3986 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u91 Z1426 91),Z4618,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2205 108),(R Z5448 u22 22),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3074 u52 52),Z6779,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z830,Z4122,Z830,Z830⟩,⟨(R u27 Z1572 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2398,Z5737,Z2398,Z2398⟩,⟨Z3276,Z7115,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3304,Z7171,(R u1 Z11 1)⟩,⟨Z918,Z4174,Z918,Z918⟩,⟨Z1629,(R (R Z4785 u8 8) u72 72),Z1629,Z1629⟩,⟨(R (R Z2457 u44 44) u46 46),Z5859,(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩⟩,⟨⟨Z176,Z3550,Z7463,Z176⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4356 u22 22),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 Z1849 108),(R Z4956 u22 22),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2732 101),Z6224,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3789,Z7747,(R u91 Z548 91)⟩,⟨Z1351,Z4528,Z1351,Z1351⟩,⟨(R Z2063 u72 72),(R Z5315 u22 22),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2933 121),Z6600,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 Z739 13),(R (R Z4024 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1507,Z4662,Z1507,Z1507⟩,⟨(R u108 Z2267 108),(R Z5488 u22 22),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3149 121),Z6830,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z7214,(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4226,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1651,Z1651⟩,⟨(R u110 (R u108 Z2474 108) 110),Z5994,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3613,Z7526,(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4408,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1894 101),(R Z5091 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,Z6348,Z2790,Z2790⟩⟩,⟨⟨(R Z589 u44 44),Z3841,(R (R Z7808 u52 52) u116 116),(R Z589 u44 44)⟩,⟨(R u91 Z1381 91),Z4560,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2139 u44 44) u46 46),Z5372,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2950 57),(R (R Z6690 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,⟨Z1535,Z4706,Z1535,Z1535⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5518,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u110 Z3200 110),(R (R Z6874 u52 52) u116 116),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R (R Z7261 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z1001,Z4270,Z1001,Z1001⟩,⟨Z1712,(R (R Z4832 u8 8) u72 72),Z1712,Z1712⟩,⟨Z2537,Z6102,Z2537,Z2537⟩⟩,⟨⟨(R u65 Z441 65),Z3665,(R (R Z7639 u52 52) u116 116),(R u65 Z441 65)⟩,⟨Z1229,Z4450,Z1229,Z1229⟩,⟨Z1958,Z5137,Z1958,Z1958⟩,⟨(R u55 Z2824 55),(R (R Z6480 u52 52) u116 116),(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R u108 Z611 108),Z3880,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),Z4594,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2161 110),(R Z5428 u22 22),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2982 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z810,Z4098,Z810,Z810⟩,⟨Z1551,(R (R Z4735 u8 8) u72 72),Z1551,Z1551⟩,⟨(R u110 Z2376 110),Z5582,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3264,(R (R Z7078 u52 52) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3472,Z7426,(R u65 Z117 65)⟩,⟨(R Z1037 u116 116),(R Z4316 u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1788,(R (R Z4864 u8 8) u72 72),Z1788,Z1788⟩,⟨Z2587,Z6174,Z2587,Z2587⟩⟩,⟨⟨Z501,Z3722,Z7697,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4486,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1999 101),Z5177,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2879,Z6551,Z2879,Z2879⟩⟩,⟨⟨(R u6 Z682 6),(R (R Z3994 u8 8) u72 72),(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u91 Z1430 91),Z4626,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2251 108),(R Z5457 u22 22),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3094 108),Z6788,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4131 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R (R Z4766 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2407,Z5750,Z2407,Z2407⟩,⟨Z3280,Z7128,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3308,Z7192,(R u65 Z19 65)⟩,⟨Z924,Z4182,Z924,Z924⟩,⟨Z1635,(R (R Z4793 u8 8) u72 72),Z1635,Z1635⟩,⟨(R u110 (R u108 Z2462 108) 110),Z5872,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩⟩,⟨⟨(R Z188 u72 72),Z3568,(R (R Z7479 u52 52) u116 116),(R Z188 u72 72)⟩,⟨(R u21 Z1150 21),(R Z4364 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1857,Z5053,Z1857,Z1857⟩,⟨Z2764,Z6309,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3816,(R (R Z7763 u52 52) u116 116),(R u91 Z557 91)⟩,⟨Z1355,Z4536,Z1355,Z1355⟩,⟨(R u57 Z2076 57),(R Z5321 u22 22),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2938 121),(R (R Z6615 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,(R (R Z4034 u8 8) u72 72),Z758,Z758⟩,⟨Z1516,Z4670,Z1516,Z1516⟩,⟨(R u108 Z2271 108),(R Z5494 u22 22),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3160,Z6843,Z3160,Z3160⟩⟩⟩,⟨⟨⟨Z35,Z3339,(R (R Z7234 u52 52) u116 116),Z35⟩,⟨(R u91 Z967 91),Z4234,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,(R (R Z4814 u8 8) u72 72),Z1655,Z1655⟩,⟨(R u108 Z2478 108),Z5998,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z326 u5 5),Z3619,Z7534,(R Z326 u5 5)⟩,⟨(R Z1199 u119 119),Z4424,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1898 101),(R Z5099 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2795,Z6382,Z2795,Z2795⟩⟩,⟨⟨Z596,Z3860,(R (R Z7843 u52 52) u116 116),Z596⟩,⟨(R u91 Z1385 91),Z4568,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z5399,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2954 57),(R (R Z6698 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z787,Z4072,Z787,Z787⟩,⟨Z1539,Z4714,Z1539,Z1539⟩,⟨(R u110 Z2358 110),Z5530,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u110 Z3204 110),(R (R Z6880 u52 52) u116 116),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R (R Z7268 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R Z1012 u52 52),Z4280,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1737 u38 38),(R (R Z4839 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2558,Z6126,Z2558,Z2558⟩⟩,⟨⟨Z471,Z3689,(R (R Z7648 u52 52) u116 116),Z471⟩,⟨Z1236,Z4460,Z1236,Z1236⟩,⟨(R u37 Z1962 37),Z5156,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z6498,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨(R u13 Z637 13),Z3885,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R u27 Z1402 27),Z4602,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2191 u44 44),(R Z5433 u22 22),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6750,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z819,Z4106,Z819,Z819⟩,⟨(R u27 Z1558 27),(R (R Z4752 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u110 Z2380 110),Z5668,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3268,Z7087,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,Z7435,(R u65 Z127 65)⟩,⟨(R Z1041 u116 116),(R Z4326 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1812,(R (R Z4882 u8 8) u72 72),Z1812,Z1812⟩,⟨(R Z2591 u116 116),Z6190,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z508,Z3758,(R (R Z7723 u52 52) u116 116),Z508⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4502,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2028,Z5187,Z2028,Z2028⟩,⟨Z2905,Z6558,Z2905,Z2905⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4000 u8 8) u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u21 (R u13 Z1461 13) 21),Z4634,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u108 Z2255 108),(R Z5462 u22 22),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3106 57),Z6794,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z885,Z4142,Z885,Z885⟩,⟨(R u91 Z1596 91),(R (R Z4771 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,Z5772,Z2427,Z2427⟩,⟨Z3284,Z7134,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3313,(R (R Z7198 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z929,Z4202,Z929,Z929⟩,⟨Z1642,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1642,Z1642⟩,⟨(R u108 Z2466 108),Z5964,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3574,Z7504,(R Z192 u72 72)⟩,⟨(R u21 Z1160 21),Z4376,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1879 37),Z5067,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z6316,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z567,Z3823,Z7773,Z567⟩,⟨(R u27 Z1364 27),Z4544,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2100 121),(R Z5326 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),Z6628,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z770,(R (R Z4042 u8 8) u72 72),Z770,Z770⟩,⟨(R Z1525 u22 22),Z4684,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u108 Z2275 108),(R Z5503 u22 22),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3181 u46 46),Z6851,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z7248,(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z4250,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1659,(R (R Z4820 u8 8) u72 72),Z1659,Z1659⟩,⟨Z2488,Z6012,Z2488,Z2488⟩⟩,⟨⟨(R Z348 u72 72),Z3635,Z7541,(R Z348 u72 72)⟩,⟨Z1208,Z4432,Z1208,Z1208⟩,⟨(R u101 Z1903 101),Z5104,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,(R (R Z6387 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z603,Z3864,Z603,Z603⟩,⟨(R u91 Z1390 91),Z4578,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2150 110),Z5414,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z2974 121),Z6733,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z796,Z4080,Z796,Z796⟩,⟨Z1543,Z4720,Z1543,Z1543⟩,⟨(R u110 Z2365 110),Z5545,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3234,Z7043,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,Z7284,(R u1 Z90 1)⟩,⟨Z1016,Z4288,Z1016,Z1016⟩,⟨Z1760,(R (R Z4847 u8 8) u72 72),Z1760,Z1760⟩,⟨(R Z2563 u52 52),Z6138,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z480,Z3696,Z7662,Z480⟩,⟨Z1245,Z4468,Z1245,Z1245⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5162,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u55 Z2862 55),(R (R Z6519 u52 52) u116 116),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z3978 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u91 Z1422 91),Z4610,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2197 108),(R Z5442 u22 22),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6756,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z826,Z4114,Z826,Z826⟩,⟨(R u27 Z1565 27),(R (R Z4756 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2385,Z5713,Z2385,Z2385⟩,⟨Z3272,Z7109,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z141,Z3514,Z7445,Z141⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z4336 u22 22),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨Z1817,(R (R Z4888 u8 8) u72 72),Z1817,Z1817⟩,⟨(R u55 Z2606 55),Z6202,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z512,Z3764,Z7733,Z512⟩,⟨Z1321,Z4510,Z1321,Z1321⟩,⟨(R (R Z2035 u8 8) u38 38),Z5191,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R Z2910 u116 116) u119 119),Z6572,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z724,(R (R Z4008 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1496 u77 77),Z4644,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u108 Z2259 108),(R Z5468 u22 22),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3118 57),Z6798,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z904 u22 22),Z4154,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1606,(R (R Z4776 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2432,Z5834,Z2432,Z2432⟩,⟨Z3294,Z7142,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3300,(R (R Z7163 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z911,Z4166,Z911,Z911⟩,⟨Z1623,(R (R Z4782 u8 8) u72 72),Z1623,Z1623⟩,⟨Z2444,Z5850,Z2444,Z2444⟩⟩,⟨⟨(R Z166 u8 8),Z3525,(R (R Z7457 u52 52) u116 116),(R Z166 u8 8)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4348 u22 22),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1831,(R (R Z4901 u8 8) u72 72),Z1831,Z1831⟩,⟨(R Z2644 u116 116),(R (R Z6219 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z534,Z3783,Z7743,Z534⟩,⟨Z1344,Z4520,Z1344,Z1344⟩,⟨(R Z2060 u72 72),(R Z5221 u22 22),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2930 121),(R (R Z6588 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z733,(R (R Z4018 u8 8) u72 72),Z733,Z733⟩,⟨Z1503,Z4656,Z1503,Z1503⟩,⟨(R u108 Z2264 108),(R Z5480 u22 22),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),Z6821,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,Z7207,(R u65 Z28 65)⟩,⟨Z934,Z4218,Z934,Z934⟩,⟨Z1648,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1648,Z1648⟩,⟨Z2471,Z5988,Z2471,Z2471⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z3598,Z7519,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u55 Z1167 55),Z4394,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1891 101),(R Z5088 u22 22),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,(R (R Z6335 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z582,Z3835,(R (R Z7791 u52 52) u116 116),Z582⟩,⟨(R u91 Z1378 91),Z4554,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2126,Z5366,Z2126,Z2126⟩,⟨(R u57 Z2947 57),Z6678,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z775,Z4052,Z775,Z775⟩,⟨Z1530,Z4700,Z1530,Z1530⟩,⟨(R u37 (R u13 Z2294 13) 37),(R Z5508 u22 22),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨(R u110 Z3196 110),(R (R Z6859 u52 52) u116 116),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,Z7256,(R u1 Z44 1)⟩,⟨Z989,Z4262,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4826 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2525 121),Z6018,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3645,(R (R Z7561 u52 52) u116 116),(R u13 (R u1 Z411 1) 13)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4444,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5131,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u55 Z2811 55),Z6464,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨Z608,Z3875,Z608,Z608⟩,⟨(R u27 Z1395 27),Z4588,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2158 108),(R Z5421 u22 22),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2979 121),Z6739,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z806,Z4090,Z806,Z806⟩,⟨Z1548,Z4730,Z1548,Z1548⟩,⟨(R u110 Z2371 110),Z5576,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3260,Z7072,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3449,(R (R Z7407 u52 52) u116 116),(R u1 Z101 1)⟩,⟨Z1029,Z4308,Z1029,Z1029⟩,⟨Z1773,(R (R Z4857 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2584,(R (R Z6156 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨Z497,Z3715,Z7688,Z497⟩,⟨(R Z1252 u72 72),Z4478,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1988 101),Z5174,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2873,Z6538,Z2873,Z2873⟩⟩,⟨⟨(R u13 (R u6 Z676 6) 13),(R (R Z3988 u8 8) u72 72),(R u13 (R u6 Z676 6) 13),(R u13 (R u6 Z676 6) 13)⟩,⟨(R u91 Z1427 91),Z4620,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2207,(R Z5450 u22 22),Z2207,Z2207⟩,⟨(R (R Z3076 u44 44) u52 52),Z6782,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4126,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1580 91),(R (R Z4762 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,Z5747,Z2401,Z2401⟩,⟨Z3277,Z7118,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3305,Z7188,(R u1 Z15 1)⟩,⟨Z920,Z4176,Z920,Z920⟩,⟨Z1630,(R (R Z4788 u8 8) u72 72),Z1630,Z1630⟩,⟨(R (R Z2458 u44 44) u46 46),Z5869,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨Z177,Z3563,(R (R Z7464 u52 52) u116 116),Z177⟩,⟨(R Z1147 u70 70),(R Z4358 u22 22),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1851,(R Z4962 u22 22),Z1851,Z1851⟩,⟨(R u101 Z2734 101),Z6296,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3810,(R (R Z7759 u52 52) u116 116),(R u91 Z550 91)⟩,⟨Z1352,Z4530,Z1352,Z1352⟩,⟨(R u57 Z2067 57),(R Z5317 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),Z6612,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z742,(R (R Z4026 u8 8) u72 72),Z742,Z742⟩,⟨Z1510,Z4664,Z1510,Z1510⟩,⟨(R u108 Z2268 108),(R Z5490 u22 22),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),(R (R Z6835 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,Z7228,(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4228,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1652,Z1652⟩,⟨(R u110 Z2475 110),Z5995,(R u110 Z2475 110),(R u110 Z2475 110)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3614,(R (R Z7527 u52 52) u116 116),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4412,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1895 101),(R Z5092 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2792,Z6362,Z2792,Z2792⟩⟩,⟨⟨(R Z590 u44 44),Z3854,Z7809,(R Z590 u44 44)⟩,⟨(R u91 Z1382 91),Z4562,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5389,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z6691 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z780,(R Z4062 u22 22),Z780,Z780⟩,⟨Z1536,Z4708,Z1536,Z1536⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5519,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u110 Z3201 110),Z6875,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,Z7262,(R u65 Z65 65)⟩,⟨Z1003,Z4272,Z1003,Z1003⟩,⟨Z1726,(R (R Z4834 u8 8) u72 72),Z1726,Z1726⟩,⟨Z2541,Z6110,Z2541,Z2541⟩⟩,⟨⟨(R Z455 u77 77),Z3666,Z7643,(R Z455 u77 77)⟩,⟨Z1231,Z4454,Z1231,Z1231⟩,⟨(R u37 Z1959 37),Z5141,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6490,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,⟨(R u27 Z1399 27),Z4596,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2162 110),(R Z5430 u22 22),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z2998,Z6745,Z2998,Z2998⟩⟩,⟨⟨Z813,Z4100,Z813,Z813⟩,⟨Z1552,(R (R Z4741 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u110 Z2377 110),Z5584,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3265,Z7083,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3475,(R (R Z7430 u52 52) u116 116),(R u65 Z118 65)⟩,⟨(R Z1038 u116 116),(R Z4318 u22 22),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1791,(R (R Z4866 u8 8) u72 72),Z1791,Z1791⟩,⟨(R Z2588 u116 116),Z6176,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z504,Z3750,(R (R Z7701 u52 52) u116 116),Z504⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4488,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2009 u119 119),Z5179,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨Z2899,Z6552,Z2899,Z2899⟩⟩,⟨⟨(R u6 Z685 6),(R (R Z3995 u8 8) u72 72),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1447,Z4628,Z1447,Z1447⟩,⟨(R u108 Z2252 108),(R Z5458 u22 22),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3097 108),(R (R Z6789 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4132 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R (R Z4767 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2414,Z5751,Z2414,Z2414⟩,⟨Z3281,Z7129,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3310,Z7193,(R u65 Z20 65)⟩,⟨Z925,Z4184,Z925,Z925⟩,⟨Z1636,(R (R Z4795 u8 8) u72 72),Z1636,Z1636⟩,⟨(R u110 Z2463 110),Z5958,(R u110 Z2463 110),(R u110 Z2463 110)⟩⟩,⟨⟨(R Z189 u72 72),Z3569,(R (R Z7483 u52 52) u116 116),(R Z189 u72 72)⟩,⟨(R u21 Z1151 21),(R Z4366 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1859 108),Z5061,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2774 u38 38) u53 53),Z6310,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨(R u91 Z558 91),Z3817,(R (R Z7765 u52 52) u116 116),(R u91 Z558 91)⟩,⟨Z1356,Z4538,Z1356,Z1356⟩,⟨Z2086,(R Z5322 u22 22),Z2086,Z2086⟩,⟨(R u121 Z2939 121),(R (R Z6616 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z759,(R (R Z4036 u8 8) u72 72),Z759,Z759⟩,⟨Z1519,Z4672,Z1519,Z1519⟩,⟨(R u108 Z2272 108),(R Z5495 u22 22),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3167,(R (R Z6844 u52 52) u116 116),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3341,Z7238,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z970 91),Z4240,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1656,(R (R Z4815 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u108 Z2479 108),Z5999,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z343,Z3620,(R (R Z7535 u52 52) u116 116),Z343⟩,⟨(R (R Z1200 u85 85) u119 119),Z4426,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1899 101),(R Z5100 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,Z6384,Z2796,Z2796⟩⟩,⟨⟨(R u108 Z598 108),Z3861,(R (R Z7845 u52 52) u116 116),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),Z4570,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2145 108),Z5400,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2955 57),(R (R Z6699 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z789,Z4074,Z789,Z789⟩,⟨Z1540,Z4716,Z1540,Z1540⟩,⟨(R u110 Z2359 110),Z5536,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3206,Z6882,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3427,Z7269,(R Z87 u70 70)⟩,⟨(R Z1013 u52 52),Z4282,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1751,(R (R Z4842 u8 8) u72 72),Z1751,Z1751⟩,⟨Z2560,Z6130,Z2560,Z2560⟩⟩,⟨⟨Z472,Z3690,Z7649,Z472⟩,⟨Z1238,Z4462,Z1238,Z1238⟩,⟨(R u37 Z1969 37),Z5158,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u55 Z2831 55),Z6514,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R Z3915 u22 22),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u27 Z1403 27),Z4604,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2193 u44 44),(R Z5436 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6753,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z822,Z4108,Z822,Z822⟩,⟨(R u27 Z1559 27),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u110 Z2381 110),Z5689,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3269,Z7090,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,Z7439,(R u65 Z129 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4328 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1813,(R (R Z4885 u8 8) u72 72),Z1813,Z1813⟩,⟨Z2592,Z6194,Z2592,Z2592⟩⟩,⟨⟨Z509,Z3760,Z7724,Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4504,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2032 u38 38),Z5188,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R Z2906 u116 116) u119 119),Z6568,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4002 u8 8) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u21 (R u13 Z1467 13) 21),Z4636,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u108 Z2256 108),(R Z5463 u22 22),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3111 57),Z6795,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z887,Z4146,Z887,Z887⟩,⟨(R u91 Z1597 91),(R (R Z4772 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z5784,Z2429,Z2429⟩,⟨Z3291,Z7136,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3314,Z7199,(R u65 Z24 65)⟩,⟨Z930,Z4204,Z930,Z930⟩,⟨Z1643,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1643,Z1643⟩,⟨(R u108 Z2467 108),Z5969,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z193 u72 72),Z3575,(R (R Z7508 u52 52) u116 116),(R Z193 u72 72)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z4380,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u37 Z1882 37),Z5070,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6318,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z570,Z3824,Z7775,Z570⟩,⟨(R u27 Z1365 27),Z4546,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2102 121),Z5327,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2943 121),(R (R Z6673 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4044 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1526 u22 22),Z4688,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2276,(R Z5504 u22 22),Z2276,Z2276⟩,⟨(R u110 Z3187 110),(R (R Z6852 u52 52) u116 116),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,Z7249,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z979 91),Z4252,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4822 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2490 57),(R (R Z6013 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z349 u72 72),Z3639,(R (R Z7542 u52 52) u116 116),(R Z349 u72 72)⟩,⟨Z1210,Z4434,Z1210,Z1210⟩,⟨(R u101 Z1904 101),Z5111,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,(R (R Z6388 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R u108 Z604 108),Z3866,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1391 91),Z4580,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5415,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z2975 121),Z6734,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4082,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1544,Z4722,Z1544,Z1544⟩,⟨(R u110 Z2367 110),Z5567,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3240,Z7045,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R (R Z7287 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1018,Z4292,Z1018,Z1018⟩,⟨Z1761,(R (R Z4849 u8 8) u72 72),Z1761,Z1761⟩,⟨(R Z2565 u52 52),Z6150,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z481,Z3701,(R (R Z7663 u52 52) u116 116),Z481⟩,⟨(R Z1248 u72 72),Z4470,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1973 37),Z5165,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u55 Z2863 55),(R (R Z6520 u52 52) u116 116),(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z671,(R (R Z3980 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1423 91),Z4612,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2198 108),(R Z5443 u22 22),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6759,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4116,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z4757 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2388,Z5734,Z2388,Z2388⟩,⟨Z3273,Z7110,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z7448,Z161⟩,⟨Z1132,(R Z4338 u22 22),Z1132,Z1132⟩,⟨Z1818,(R (R Z4890 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u55 Z2613 55),Z6204,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R u27 Z515 27),Z3775,Z7736,(R u27 Z515 27)⟩,⟨Z1324,Z4512,Z1324,Z1324⟩,⟨(R (R Z2037 u8 8) u38 38),Z5192,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R Z2911 u116 116),Z6582,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u13 Z725 13),(R (R Z4010 u8 8) u72 72),(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R (R Z1498 u77 77) u85 85),Z4646,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u108 Z2260 108),(R Z5469 u22 22),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3132 121),Z6801,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z905 u22 22),Z4156,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1614,(R (R Z4777 u8 8) u72 72),Z1614,Z1614⟩,⟨Z2433,Z5843,Z2433,Z2433⟩,⟨Z3295,Z7147,Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3301,(R (R Z7167 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z913,Z4170,Z913,Z913⟩,⟨Z1626,(R (R Z4783 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2445,Z5851,Z2445,Z2445⟩⟩,⟨⟨(R Z167 u8 8),Z3545,Z7458,(R Z167 u8 8)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4352 u22 22),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1845,(R (R Z4902 u8 8) u72 72),Z1845,Z1845⟩,⟨(R (R Z2645 u116 116) u119 119),(R (R Z6220 u52 52) u116 116),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u91 Z541 91),Z3784,(R (R Z7744 u52 52) u116 116),(R u91 Z541 91)⟩,⟨Z1347,Z4522,Z1347,Z1347⟩,⟨(R Z2061 u72 72),(R Z5313 u22 22),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2931 121),Z6590,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u13 Z735 13),(R (R Z4020 u8 8) u72 72),(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1504,Z4658,Z1504,Z1504⟩,⟨(R u108 Z2265 108),(R Z5481 u22 22),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),Z6824,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,Z7210,(R u65 Z29 65)⟩,⟨Z935,Z4220,Z935,Z935⟩,⟨Z1649,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1649,Z1649⟩,⟨(R u110 (R u108 Z2472 108) 110),Z5990,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z3602,Z7522,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨Z1180,Z4396,Z1180,Z1180⟩,⟨(R u101 Z1892 101),(R Z5089 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2786,(R (R Z6336 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R Z587 u44 44),Z3839,(R (R Z7793 u52 52) u116 116),(R Z587 u44 44)⟩,⟨(R u91 Z1379 91),Z4556,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2137,Z5370,Z2137,Z2137⟩,⟨(R u57 Z2948 57),Z6688,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z776 u77 77),Z4054,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1533,Z4702,Z1533,Z1533⟩,⟨(R u37 (R u13 Z2296 13) 37),Z5509,(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨(R u110 Z3198 110),Z6860,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3380,Z7257,(R u1 Z45 1)⟩,⟨Z990,Z4264,Z990,Z990⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4827 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2529 121),Z6026,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3661,(R (R Z7563 u52 52) u116 116),(R u13 (R u1 Z417 1) 13)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4446,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1937 101),Z5132,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u55 Z2813 55),Z6474,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u108 Z609 108),Z3876,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),Z4590,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2159 108),(R Z5425 u22 22),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2980 121),Z6740,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z807,Z4094,Z807,Z807⟩,⟨Z1549,Z4732,Z1549,Z1549⟩,⟨(R u110 Z2372 110),Z5578,(R u110 Z2372 110),(R u110 Z2372 110)⟩,⟨(R Z3262 u119 119),Z7073,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3469,Z7424,(R u65 Z115 65)⟩,⟨Z1032,Z4310,Z1032,Z1032⟩,⟨Z1786,(R (R Z4858 u8 8) u72 72),Z1786,Z1786⟩,⟨Z2585,Z6166,Z2585,Z2585⟩⟩,⟨⟨Z498,Z3716,Z7692,Z498⟩,⟨(R Z1253 u72 72),Z4480,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z1995 101),Z5175,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2874,Z6549,Z2874,Z2874⟩⟩,⟨⟨(R u13 Z677 13),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u91 Z1428 91),Z4622,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2222,(R Z5452 u22 22),Z2222,Z2222⟩,⟨(R (R Z3077 u44 44) u52 52),Z6784,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4128,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1584 91),(R (R Z4764 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,Z5748,Z2404,Z2404⟩,⟨Z3278,Z7119,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3306,Z7190,(R u1 Z16 1)⟩,⟨Z922,Z4178,Z922,Z922⟩,⟨Z1631,(R (R Z4789 u8 8) u72 72),Z1631,Z1631⟩,⟨(R Z2460 u44 44),Z5870,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z183,Z3564,Z7465,Z183⟩,⟨Z1148,(R Z4360 u22 22),Z1148,Z1148⟩,⟨(R u108 Z1853 108),(R Z4965 u22 22),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6304,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R u91 Z554 91),Z3811,Z7760,(R u91 Z554 91)⟩,⟨Z1353,Z4532,Z1353,Z1353⟩,⟨(R u57 Z2070 57),(R Z5318 u22 22),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2935 121),(R (R Z6613 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z755,(R (R Z4028 u8 8) u72 72),Z755,Z755⟩,⟨Z1512,Z4666,Z1512,Z1512⟩,⟨(R u108 Z2269 108),(R Z5492 u22 22),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,Z6839,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3335,Z7230,(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4230,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1653,Z1653⟩,⟨(R u110 Z2476 110),Z5996,(R u110 Z2476 110),(R u110 Z2476 110)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3615,Z7528,(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4416,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1896 101),(R Z5093 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2793,Z6366,Z2793,Z2793⟩⟩,⟨⟨(R Z591 u44 44),Z3858,(R (R Z7812 u52 52) u116 116),(R Z591 u44 44)⟩,⟨(R u91 Z1383 91),Z4564,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2141 u44 44),Z5393,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z6692 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z783,Z4068,Z783,Z783⟩,⟨Z1537,Z4710,Z1537,Z1537⟩,⟨(R u101 Z2313 101),Z5521,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3202,Z6877,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7264,(R u65 Z69 65)⟩,⟨Z1006,Z4276,Z1006,Z1006⟩,⟨(R Z1734 u38 38),(R (R Z4836 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2547,Z6112,Z2547,Z2547⟩⟩,⟨⟨Z459,Z3668,Z7644,Z459⟩,⟨Z1232,Z4456,Z1232,Z1232⟩,⟨(R u37 Z1960 37),Z5153,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u55 (R Z2828 u53 53) 55),Z6494,(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨(R u13 Z621 13),Z3882,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u27 Z1400 27),Z4598,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2170,(R Z5431 u22 22),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6747,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z815,Z4102,Z815,Z815⟩,⟨Z1553,(R (R Z4747 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u110 Z2378 110),Z5649,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3266,Z7085,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,Z7431,(R u65 Z125 65)⟩,⟨(R Z1039 u116 116),(R Z4320 u22 22),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1799,(R (R Z4867 u8 8) u72 72),Z1799,Z1799⟩,⟨(R Z2589 u116 116),Z6178,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z506,Z3752,Z7702,Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4492,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2011,Z5180,Z2011,Z2011⟩,⟨Z2900,(R (R Z6554 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u6 Z688 6),(R (R Z3996 u8 8) u72 72),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u21 Z1449 21),Z4630,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2253 108),(R Z5460 u22 22),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3100 u116 116),Z6790,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z878 u85 85),Z4134,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),(R (R Z4768 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2415,Z5752,Z2415,Z2415⟩,⟨Z3282,Z7132,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3311,Z7194,(R u65 Z21 65)⟩,⟨Z926,Z4186,Z926,Z926⟩,⟨Z1640,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1640,Z1640⟩,⟨(R u110 Z2464 110),Z5960,(R u110 Z2464 110),(R u110 Z2464 110)⟩⟩,⟨⟨(R Z190 u72 72),Z3570,(R (R Z7485 u52 52) u116 116),(R Z190 u72 72)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z4368 u22 22),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u108 Z1862 108),Z5065,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),Z6312,(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z560,Z3818,Z7771,Z560⟩,⟨Z1357,Z4540,Z1357,Z1357⟩,⟨(R u121 Z2093 121),(R Z5323 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),Z6617,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z760,(R (R Z4038 u8 8) u72 72),Z760,Z760⟩,⟨(R Z1521 u22 22),Z4676,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 Z2273 108),(R Z5496 u22 22),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3173,Z6847,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,Z7239,(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z4242,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1657,(R (R Z4816 u8 8) u72 72),Z1657,Z1657⟩,⟨(R u108 Z2480 108),Z6000,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z346,Z3632,Z7536,Z346⟩,⟨Z1201,Z4428,Z1201,Z1201⟩,⟨(R u101 Z1901 101),(R Z5101 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R (R Z6385 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u108 Z600 108),Z3862,(R (R Z7850 u52 52) u116 116),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),Z4572,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2147 108),Z5401,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2956 57),(R (R Z6700 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z790,Z4076,Z790,Z790⟩,⟨Z1541,Z4718,Z1541,Z1541⟩,⟨(R u110 Z2361 110),Z5538,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3211,Z7038,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3432,Z7271,Z88⟩,⟨(R Z1014 u52 52),Z4284,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1752,(R (R Z4845 u8 8) u72 72),Z1752,Z1752⟩,⟨Z2561,Z6134,Z2561,Z2561⟩⟩,⟨⟨Z475,Z3691,Z7652,Z475⟩,⟨Z1240,Z4464,Z1240,Z1240⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5159,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2859,(R (R Z6517 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R Z3974 u8 8) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u27 Z1404 27),Z4606,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2194 u44 44),(R Z5440 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6754,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4110,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1560 27),(R (R Z4754 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2382,Z5704,Z2382,Z2382⟩,⟨Z3270,(R (R Z7091 u52 52) u116 116),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R (R Z7440 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z4332 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1814,(R (R Z4886 u8 8) u72 72),Z1814,Z1814⟩,⟨(R Z2593 u116 116),Z6196,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z510,Z3762,(R (R Z7727 u52 52) u116 116),Z510⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4506,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5189,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R Z2907 u116 116) u119 119),Z6569,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4004 u8 8) u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1494 u77 77) u85 85),Z4638,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u108 Z2257 108),(R Z5464 u22 22),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3112 57),Z6796,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z897,Z4148,Z897,Z897⟩,⟨(R u91 Z1598 91),(R (R Z4773 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z5785,Z2430,Z2430⟩,⟨Z3292,Z7137,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,Z7204,(R u65 Z25 65)⟩,⟨Z931,Z4210,Z931,Z931⟩,⟨Z1644,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1644,Z1644⟩,⟨(R u108 Z2468 108),Z5970,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3577,Z7509,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1162 21),Z4382,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z5071,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨Z2780,Z6320,Z2780,Z2780⟩⟩,⟨⟨Z576,Z3825,(R (R Z7787 u52 52) u116 116),Z576⟩,⟨(R u27 Z1372 27),Z4548,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2106 121),Z5337,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2944 121),(R (R Z6674 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4046 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1527,Z4692,Z1527,Z1527⟩,⟨(R u37 Z2287 37),(R Z5505 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u110 Z3192 110),Z6853,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,Z7252,(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z980 91),(R Z4254 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4823 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2497 57),(R (R Z6014 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R Z350 u72 72),Z3641,Z7543,(R Z350 u72 72)⟩,⟨Z1219,Z4436,Z1219,Z1219⟩,⟨(R u101 Z1932 101),Z5123,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2803,Z6390,Z2803,Z2803⟩⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,⟨(R u91 Z1392 91),Z4582,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5416,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2976 121),Z6736,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4084,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1545,Z4724,Z1545,Z1545⟩,⟨(R u110 Z2368 110),Z5568,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3247,(R (R Z7049 u52 52) u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3441,(R (R Z7289 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z1021,Z4296,Z1021,Z1021⟩,⟨Z1762,(R (R Z4852 u8 8) u72 72),Z1762,Z1762⟩,⟨Z2573,(R (R Z6153 u52 52) u116 116),Z2573,Z2573⟩⟩,⟨⟨Z484,Z3707,(R (R Z7678 u52 52) u116 116),Z484⟩,⟨Z1249,Z4472,Z1249,Z1249⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5169,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u55 Z2867 55),Z6522,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z3982 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u91 Z1424 91),Z4614,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2201 108),(R Z5444 u22 22),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3052,(R (R Z6760 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z828 u72 72),Z4118,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1570 27),(R (R Z4758 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2389,Z5735,Z2389,Z2389⟩,⟨Z3274,Z7113,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3519,(R (R Z7449 u52 52) u116 116),(R Z162 u8 8)⟩,⟨Z1134,(R Z4342 u22 22),Z1134,Z1134⟩,⟨Z1819,(R (R Z4898 u8 8) u72 72),Z1819,Z1819⟩,⟨(R Z2618 u52 52),Z6214,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3776,(R (R Z7737 u52 52) u116 116),(R u27 Z518 27)⟩,⟨Z1329,Z4514,Z1329,Z1329⟩,⟨Z2054,(R Z5213 u22 22),Z2054,Z2054⟩,⟨(R u57 Z2917 57),(R (R Z6585 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u13 Z726 13),(R (R Z4012 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R (R Z1499 u77 77) u85 85),Z4648,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u108 Z2261 108),(R Z5470 u22 22),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3136 121),(R (R Z6802 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z906 u22 22),Z4158,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1620,(R (R Z4778 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2434,Z5847,Z2434,Z2434⟩,⟨Z3297,(R (R Z7148 u52 52) u116 116),Z3297,Z3297⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38064 ok38064)
