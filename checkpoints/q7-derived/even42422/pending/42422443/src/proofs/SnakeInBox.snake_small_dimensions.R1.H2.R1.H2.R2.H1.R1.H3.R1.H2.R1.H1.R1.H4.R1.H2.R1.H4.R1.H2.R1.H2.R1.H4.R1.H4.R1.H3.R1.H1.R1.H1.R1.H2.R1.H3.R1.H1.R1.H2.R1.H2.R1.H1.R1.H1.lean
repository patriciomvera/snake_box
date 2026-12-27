import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s26963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 1071953475719790628) (lf 57349)) (node (lf 1008911880453079192) (lf 125354526933016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15906480269) (lf 1153057303689166860) (lf 15906480269) (lf 15906480269)) (node (lf 8389566517) (lf 84671790792716) (lf 8389566517) (lf 8389566517))) (node (node (lf 900812294652502148) (lf 774704907143184412) (lf 140746078945350) (lf 900812294652502148)) (node (lf 1071961176731410598) (lf 1966280) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794139) (lf 792721498770374688) (lf 1794139) (lf 1794139)) (node (lf 141304358887647) (lf 693632410356760590) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429708439) (lf 1035935128222482476) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 9371972895929856196636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010214945) (lf 130853897093190) (lf 70925010214945) (lf 70925010214945)) (node (lf 3326221) (lf 9445453623052120358932) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682637) (lf 125357748478052) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 8412724220483030745172) (lf 12953575611) (lf 12953575611)) (node (lf 68726792429613) (lf 9445453616455050592264) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293511) (lf 8707655920994969059354) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 13087703092) (lf 1062971565098647588) (lf 1204363)) (node (lf 3154452519) (lf 92369580261406) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580942) (lf 999897533097164814) (lf 184724396580942) (lf 184724396580942)) (node (lf 2040055) (lf 76970511859724) (lf 2040055) (lf 2040055))) (node (node (lf 7527046286980775231620) (lf 131954482839580) (lf 1153051255569743952) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 16107962464) (lf 132504104607919) (lf 132504104607919)) (node (lf 51133398294557) (lf 12013142052) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889394241) (lf 792711602964299790) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10268893321) (lf 109963243511860) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 900814494748737576) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 1071977669606621276) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 130851816718356) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550765582) (lf 1026937272601968724) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11806492703664705568816) (lf 135799215906830) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9298240007367613317292) (lf 130851011411976) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408215) (lf 8781713113267584204826) (lf 3408215) (lf 3408215)))) (node (node (node (lf 172037) (lf 1966219) (lf 15972810822) (lf 172037)) (node (lf 3288670245) (lf 16107503656) (lf 3288670245) (lf 3288670245)) (node (lf 134705007206549) (lf 1112518860265586708) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598971) (lf 8117360102938608271372) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1080959578281459736) (lf 1466531) (lf 1466531)) (node (lf 8265136760400524181660) (lf 655411) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224555201) (lf 8707655914397899292686) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 85232590957989897410068490) (lf 1144021519816441908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550840493) (lf 1035937877001551916) (lf 12550840493) (lf 12550840493)) (node (lf 16376439010) (lf 78074452492296) (lf 16376439010) (lf 16376439010)) (node (lf 3309873) (lf 8191345242015231868948) (lf 3309873) (lf 3309873))) (node (node (lf 122608365592719) (lf 1144031962425442390) (lf 122608365592719) (lf 122608365592719)) (node (lf 1859779) (lf 98415418064904) (lf 1859779) (lf 1859779)) (node (lf 132507192107185) (lf 1071931485487497224) (lf 132507192107185) (lf 132507192107185)) (node (lf 3228009) (lf 130852622024736) (lf 3228009) (lf 3228009)))) (node (node (node (lf 747680011046158471) (lf 109964250251288) (lf 990888681219342384) (lf 747680011046158471)) (node (lf 59926403915789) (lf 136351119769646) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711868569) (lf 135800021450778) (lf 16711868569) (lf 16711868569)) (node (lf 16980599021) (lf 8707863078881247084556) (lf 16980599021) (lf 16980599021))) (node (node (lf 117110136316053) (lf 1008913530189774888) (lf 117110136316053) (lf 117110136316053)) (node (lf 516119) (lf 954873082634993692) (lf 516119) (lf 516119)) (node (lf 9371954918371161194702) (lf 98418102501424) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3416479) (lf 5903651739295679725588) (lf 3416479) (lf 3416479))) (node (node (lf 51129505521677) (lf 1008911878976176192) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671697354924) (lf 1135039060378615872) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 197918938923048) (lf 6493947543058389352456) (lf 197918938923048) (lf 197918938923048)) (node (lf 3522875) (lf 999883785980117018) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 1117018065000661092) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679555) (lf 98415686221836) (lf 1679555) (lf 1679555)) (node (lf 2056439) (lf 8190993956846249820172) (lf 2056439) (lf 2056439)) (node (lf 3252619) (lf 8707863089876363362336) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 13087473688) (lf 129749620408356) (lf 155655)) (node (lf 29139809902627) (lf 94568469331996) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449747535) (lf 806229005224329230) (lf 7449747535) (lf 7449747535)) (node (lf 16712114405) (lf 8117261023746805940236) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155211) (lf 878304192388087836) (lf 1062971565098647622) (lf 1155211)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 1112510064977739808) (lf 6241869851) (lf 6241869851)) (node (lf 9445881521099733975230) (lf 693632413309550606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143619768329) (lf 1144008872681259052) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639449) (lf 1117024659453181980) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 122052099571763) (lf 141302345490653) (lf 141302345490653)) (node (lf 3260687) (lf 81369229459476) (lf 3260687) (lf 3260687))) (node (node (lf 14832345237) (lf 16107765899) (lf 14832345237) (lf 14832345237)) (node (lf 12819325103) (lf 1117024663211278420) (lf 12819325103) (lf 12819325103)) (node (lf 13429788191944845590572) (lf 74772159692808) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293515) (lf 1062934181703106586) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 13087801408) (lf 1153052355081388068) (lf 1597587)) (node (lf 11745435815) (lf 123155906297886) (lf 11745435815) (lf 11745435815)) (node (lf 5839167571) (lf 98416223092756) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 1062926485121433612) (lf 2039929) (lf 2039929))) (node (node (lf 9961593105863866925062) (lf 1144021518205829148) (lf 9445732885811436437596) (lf 9961593105863866925062)) (node (lf 864788446912544936) (lf 126459138850916) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725718556701) (lf 120958292295716) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304359002337) (lf 999877188910350350) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10268876937) (lf 963869285632622644) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 1008916278968844328) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 1153057309192093790) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490079) (lf 8191147083631627206676) (lf 3490079) (lf 3490079))) (node (node (lf 105014166282395) (lf 1135023663659057236) (lf 105014166282395) (lf 105014166282395)) (node (lf 17248559295) (lf 666607515064238088) (lf 17248559295) (lf 17248559295)) (node (lf 13503584176538450182222) (lf 8117360100739585015816) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3178845) (lf 87966299226144) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10000375941) (lf 16912572540) (lf 15838576720) (lf 10000375941)) (node (lf 97318121824393) (lf 102266124582956) (lf 97318121824393) (lf 97318121824393)) (node (lf 14967038163) (lf 720660606197432346) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034554964132026) (lf 1062926485121712140) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1220629) (lf 1144001176099864606) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 8412426952121298173980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9298167940976408625308) (lf 14765416540) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9482770506747171700960) (lf 999877188910628878) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8043618172539944263818) (lf 954865384912748602) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980074653) (lf 9150539918246993887276) (lf 16980074653) (lf 16980074653)) (node (lf 7449927751) (lf 8190993954647226564616) (lf 7449927751) (lf 7449927751)) (node (lf 3506485) (lf 8781650059574266019860) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627843104910) (lf 1035951072684589152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178127595274244) (lf 990866690986631176) (lf 178127595274244) (lf 178127595274244)) (node (lf 132507124990128) (lf 9445723832432693313544) (lf 132507124990128) (lf 132507124990128)) (node (lf 3195245) (lf 8191147090228696973344) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740061028098481635332) (lf 1008913529116033048) (lf 990888681219424304) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 116560715481146) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711852233) (lf 999897533902471194) (lf 16711852233) (lf 16711852233)) (node (lf 141304224653533) (lf 9445795892225754628108) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7822230218758660702340) (lf 131954482937896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 1144024266984898588) (lf 1564857) (lf 1564857)) (node (lf 9371954918370892693662) (lf 999897535378866224) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3358983) (lf 693635711173345300) (lf 3358983) (lf 3358983))) (node (node (lf 10805813403) (lf 131954281373760) (lf 10805813403) (lf 10805813403)) (node (lf 1135012671294636188) (lf 1135023667752697940) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 7449976939) (lf 8707556831907562078216) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 96767358402586) (lf 3440961) (lf 3440961))) (node (node (lf 10625756967207516225564) (lf 131956831969382) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1695939) (lf 806241099718197260) (lf 1695939) (lf 1695939)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419)) (node (lf 3449251) (lf 11811553316) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 13087522846) (lf 122052099571748) (lf 1106053)) (node (lf 55528894341157) (lf 117658213859356) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302181903) (lf 9529876494) (lf 5302181903) (lf 5302181903)) (node (lf 16980549845) (lf 87970325725196) (lf 16980549845) (lf 16980549845))) (node (node (lf 1206980094170578948) (lf 954848892238331932) (lf 1153051255569743942) (lf 1206980094170578948)) (node (lf 11215908654132681343016) (lf 138552693194836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832853203) (lf 1153057305031344160) (lf 14832853203) (lf 14832853203)) (node (lf 70927023841401) (lf 720654008121032718) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10330428900450345598996) (lf 963865987097739310) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 7822194193255813709854) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490593) (lf 130849266335795) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326229) (lf 1071938082556903444) (lf 3326229) (lf 3326229))) (node (node (lf 18144022454287) (lf 138551888011388) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 1144046261780856928) (lf 17114325167) (lf 17114325167)) (node (lf 132507057823917) (lf 1071931485487136776) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244369) (lf 999883785980477466) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 14228676692) (lf 122057602613296) (lf 872488965)) (node (lf 15503515811) (lf 139648580960286) (lf 15503515811) (lf 15503515811)) (node (lf 7852499029) (lf 806241100255068180) (lf 7852499029) (lf 7852499029)) (node (lf 17249018041) (lf 9395814412) (lf 17249018041) (lf 17249018041))) (node (node (lf 927828394254614662) (lf 878300893987373086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 16108011622) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492372788973043740) (lf 130849870561316) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358904033) (lf 9530114062) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12416393353) (lf 1026919680415924276) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751532957909018) (lf 1117002670025932840) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693605) (lf 630578719320277000) (lf 7315693605) (lf 7315693605)) (node (lf 3277089) (lf 990873288056553492) (lf 3277089) (lf 3277089))) (node (node (lf 105014166282383) (lf 1008923973604081750) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953460897) (lf 720650710592782344) (lf 12953460897) (lf 12953460897)) (node (lf 140203907735727) (lf 990866690986786824) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162463) (lf 1071944679626670112) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 129757136912476) (lf 4764803079)) (node (lf 96768366002312) (lf 123156845821996) (lf 96768366002312) (lf 96768366002312)) (node (lf 14430150857) (lf 10335182874) (lf 14430150857) (lf 14430150857)) (node (lf 68727329366109) (lf 999876089399083020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801187861) (lf 810740301231980584) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 900812294920142876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332689936415) (lf 15839158380) (lf 53332689936415) (lf 53332689936415)) (node (lf 9482770504547611443392) (lf 1062927584633421838) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 18143888236565) (lf 1008913531397734458) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953428125) (lf 1080987067548958766) (lf 12953428125) (lf 12953428125)) (node (lf 135255434215590) (lf 5903624711100845686792) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424567) (lf 87971265249306) (lf 3424567) (lf 3424567))) (node (node (lf 18144022470681) (lf 1135030260728823904) (lf 18144022470681) (lf 18144022470681)) (node (lf 1468229558850871302) (lf 1062947927477813256) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1007733) (lf 9445795890026731372552) (lf 1007733) (lf 1007733)) (node (lf 3309935) (lf 990879885126402080) (lf 3309935) (lf 3309935)))) (node (node (node (lf 110511187370117) (lf 131954482806808) (lf 8191345257408394657840) (lf 110511187370117)) (node (lf 11142328850567662002214) (lf 136351925076026) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15101141145) (lf 1071955127940530202) (lf 15101141145) (lf 15101141145)) (node (lf 16980549869) (lf 666610812592488462) (lf 16980549869) (lf 16980549869))) (node (node (lf 2080579607) (lf 878300894926897196) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 5369282611) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211529) (lf 720657306655916052) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 1144019867797536832) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592287) (lf 1117018065336205412) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 87970057289736) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 122056126218266) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454623) (lf 138554572824700) (lf 123708011454623) (lf 123708011454623)) (node (lf 1794243) (lf 990890333708189708) (lf 1794243) (lf 1794243)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763)) (node (lf 3375485) (lf 14898937892) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 999920069864292388) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 16107405340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040845519) (lf 78073312100366) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 8191075021639542636556) (lf 991351) (lf 991351))) (node (node (lf 774704907278172292) (lf 1008913529384468508) (lf 1071977664975962192) (lf 774704907278172292)) (node (lf 1369129474381414440) (lf 16107880534) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16846151899) (lf 98418102239268) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808577) (lf 8191075022739054264334) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 84122774184073) (lf 1035923581135798318) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9298185920734395400222) (lf 12953526453) (lf 12953526453)) (node (lf 17248821409) (lf 999920075568562268) (lf 17248821409) (lf 17248821409)) (node (lf 3490073) (lf 9932767252) (lf 3490073) (lf 3490073))) (node (node (lf 52228882915351) (lf 963886877818667092) (lf 52228882915351) (lf 52228882915351)) (node (lf 70922862583841) (lf 1135039062928752742) (lf 70922862583841) (lf 70922862583841)) (node (lf 9298240007368016167084) (lf 9127460872) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391829) (lf 8191345245313766752282) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 655430) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 116559507521576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916693) (lf 98416223453204) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 129751768203276) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 954849991749959710) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 16913399932) (lf 417827) (lf 417827)) (node (lf 139103322218701) (lf 16577331248) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224751841) (lf 130851414065166) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 85231410240267290920763402) (lf 1116999922052169780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953542837) (lf 900815594528817196) (lf 12953542837) (lf 12953542837)) (node (lf 7852564517) (lf 9445363544462503018504) (lf 7852564517) (lf 7852564517)) (node (lf 3440941) (lf 999880487445594132) (lf 3440941) (lf 3440941))) (node (node (lf 105014032031887) (lf 131955757768790) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197695649) (lf 9127223304) (lf 141300197695649) (lf 141300197695649)) (node (lf 9372026984762365821102) (lf 1152996279988043784) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3514795) (lf 10738073632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 810731505138958360) (lf 130856782774366) (lf 10134560903)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 16711950551) (lf 84667093377050) (lf 16711950551) (lf 16711950551)) (node (lf 14020088513050675347548) (lf 8191345237617185357836) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99516071190675) (lf 109962438205480) (lf 99516071190675) (lf 99516071190675)) (node (lf 974905) (lf 9150341751067296202780) (lf 974905) (lf 974905)) (node (lf 105785658228184424664121374) (lf 16577839214) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 8781641049076476379150) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069845) (lf 1144021520219095098) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980025517) (lf 1117024661466447930) (lf 16980025517) (lf 16980025517)) (node (lf 6913040425) (lf 8191020976244990836744) (lf 6913040425) (lf 6913040425)) (node (lf 3391803) (lf 792718200034066458) (lf 3391803) (lf 3391803))) (node (node (lf 53328528793625) (lf 1035953265466703883) (lf 53328528793625) (lf 53328528793625)) (node (lf 647179) (lf 806225706555179020) (lf 647179) (lf 647179)) (node (lf 2056437) (lf 78074720927756) (lf 2056437) (lf 2056437)) (node (lf 3424627) (lf 8191345248612301635616) (lf 3424627) (lf 3424627)))) (node (node (node (lf 900803497552822404) (lf 1144021517937393688) (lf 120952453726278) (lf 900803497552822404)) (node (lf 131403519221903) (lf 14362935382) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008923978503880856) (lf 10737836064) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089087) (lf 8117234003248553295886) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 1008913530458210348) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 8486529180390187106332) (lf 1564823) (lf 1564823)) (node (lf 70925010329633) (lf 135804450734150) (lf 70925010329633) (lf 70925010329633)) (node (lf 3195149) (lf 8117288049742616723476) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 117661167083606) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341883) (lf 136355549610104) (lf 8523341883) (lf 8523341883)) (node (lf 16846282987) (lf 8117288043145546956808) (lf 16846282987) (lf 16846282987)) (node (lf 3342661) (lf 792718201510559770) (lf 3342661) (lf 3342661))) (node (node (lf 864779649745649816) (lf 1144052853146370172) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1925259) (lf 1062947927746248716) (lf 1925259) (lf 1925259)) (node (lf 8121131093) (lf 8707529812508821061644) (lf 8121131093) (lf 8121131093)) (node (lf 3539325) (lf 96761721258020) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 5369282596) (lf 90117)) (node (lf 1008911880453062808) (lf 16107372568) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1695823) (lf 666610813599121422) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 6493947545257412608012) (lf 7852564565) (lf 7852564565))) (node (node (lf 106507) (lf 810733704162213916) (lf 1062970465587003462) (lf 106507)) (node (lf 1071953480082833550) (lf 16644636792) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376104027) (lf 87965628260384) (lf 6376104027) (lf 6376104027)) (node (lf 140203773386943) (lf 84671925010446) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7895918115861830975622) (lf 131952939196460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1080990364875931676) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 140749501890630) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162383) (lf 9932406804) (lf 3162383) (lf 3162383))) (node (node (lf 14832378013) (lf 125357748936804) (lf 14832378013) (lf 14832378013)) (node (lf 12953575599) (lf 1080989269122383956) (lf 12953575599) (lf 12953575599)) (node (lf 1639378441399517284) (lf 9127100424) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 8781442897289941483546) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 12483387450) (lf 1071978764487606308) (lf 1335435)) (node (lf 6912548903) (lf 94568603549726) (lf 6912548903) (lf 6912548903)) (node (lf 22549241934) (lf 1153019920428040206) (lf 22549241934) (lf 22549241934)) (node (lf 2089207) (lf 76971182948364) (lf 2089207) (lf 2089207))) (node (node (lf 1171471) (lf 1116978478823964700) (lf 1153052355081388112) (lf 1171471)) (node (lf 132503030833321) (lf 136354475212896) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057749) (lf 7986610212) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926620958785) (lf 78070023487502) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88520954912905) (lf 109964250480692) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 7822194198753371848744) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 1112519964609069148) (lf 15772459235) (lf 15772459235)) (node (lf 3277083) (lf 140747421515796) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572064459407374) (lf 1035944471856726100) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806492703664705568800) (lf 2023475) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1957999) (lf 140746616209416) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 9445804907121590779930) (lf 3424599) (lf 3424599)))) (node (node (node (lf 303109) (lf 1966275) (lf 17180917830) (lf 303109)) (node (lf 2751766537) (lf 136350717116456) (lf 2751766537) (lf 2751766537)) (node (lf 1098999269653364884) (lf 1071938082557026324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114816747) (lf 76971183226892) (lf 17114816747) (lf 17114816747))) (node (node (lf 14161191059) (lf 1035914785042776094) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 8486511163792654336024) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344028) (lf 1466448) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956250849) (lf 8781442890692871716878) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 102815008792731) (lf 864793392365174842) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980074677) (lf 1135017068803883052) (lf 16980074677) (lf 16980074677)) (node (lf 134156258156770) (lf 6493893499862860808200) (lf 134156258156770) (lf 134156258156770)) (node (lf 3375413) (lf 8707854076080038838292) (lf 3375413) (lf 3375413))) (node (node (lf 7010483411371519295630) (lf 1026943869671735392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 21744091220) (lf 74772159815688) (lf 21744091220) (lf 21744091220)) (node (lf 141303419363505) (lf 8191345235418162102280) (lf 141303419363505) (lf 141303419363505)) (node (lf 3309929) (lf 140748226822176) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 999895880608301104) (lf 1122313)) (node (lf 1351139265060642852) (lf 125356405981236) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 15101239497) (lf 990890334647713818) (lf 15101239497) (lf 15101239497)) (node (lf 16980599005) (lf 8781650055176219508748) (lf 16980599005) (lf 16980599005))) (node (node (lf 6641530511650192507012) (lf 1026913083346157608) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 974871) (lf 1026930676673052700) (lf 974871) (lf 974871)) (node (lf 8265145767599913156766) (lf 990888681219186736) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3449251) (lf 693635708891643924) (lf 3449251) (lf 3449251))) (node (node (lf 51129237020685) (lf 1008913531800387648) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671697354908) (lf 1144046259633373248) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 197920146898984) (lf 693629114774667272) (lf 197920146898984) (lf 197920146898984)) (node (lf 3350935) (lf 1062934181702828058) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 1135032459752079460) (lf 53330676293657) (lf 53330676293657)) (node (lf 1794253) (lf 135799081566220) (lf 1794253) (lf 1794253)) (node (lf 2023651) (lf 8707502790911056789516) (lf 2023651) (lf 2023651)) (node (lf 3375481) (lf 8781650066171335786528) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286727) (lf 10470121500) (lf 130849266253860) (lf 286727)) (node (lf 29140078370853) (lf 102265050841116) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465167) (lf 720654009127665678) (lf 5436465167) (lf 5436465167)) (node (lf 16712114389) (lf 8707556834106585333772) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171595) (lf 864776899690758172) (lf 1071978764487606342) (lf 1171595)) (node (lf 26941189365801) (lf 125358553464916) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255168603) (lf 999887084515123232) (lf 8255168603) (lf 8255168603)) (node (lf 9445881518900173848766) (lf 8117261024846317568014) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 18143619751945) (lf 1144021519279570988) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639541) (lf 1135039057962696732) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212065) (lf 122057803939920) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326223) (lf 990873288056274964) (lf 3326223) (lf 3326223))) (node (node (lf 14832345229) (lf 16107765955) (lf 14832345229) (lf 14832345229)) (node (lf 12819325087) (lf 1135039061720793172) (lf 12819325087) (lf 12819325087)) (node (lf 1639378441399468076) (lf 990866690986508296) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3342667) (lf 1071941381092065306) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 1638539) (lf 11811733552) (lf 1597603)) (node (lf 11342766215) (lf 125354929586206) (lf 11342766215) (lf 11342766215)) (node (lf 8043744303020015894674) (lf 9932529684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 1071933684510392332) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9961593105864873598986) (lf 756691608145297438) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8855301943827497320616) (lf 16107995236) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492374438441861204) (lf 135804450734116) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304359002305) (lf 1062927584633061390) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 101715631349897) (lf 963877534721294388) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 1026930677478359080) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 8707655917696434176020) (lf 3522847) (lf 3522847))) (node (node (lf 122606352326811) (lf 1135023667417153620) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691323553) (lf 806225706286743560) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503516619794991923246) (lf 8191147077034557440008) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195229) (lf 990879885126041632) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1105927) (lf 16913031292) (lf 15972810832) (lf 1105927)) (node (lf 101716705222793) (lf 13423181868) (lf 101716705222793) (lf 101716705222793)) (node (lf 14967038103) (lf 84665818185754) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 1071933684510670860) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 1144021518340046878) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568007182266614972436) (lf 1080950782456741916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1826911) (lf 14898937907) (lf 1826911) (lf 1826911)) (node (lf 9482770506747171700928) (lf 1062927584633339918) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8043618171440365453450) (lf 963872584167505978) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953493677) (lf 9371900847131911159852) (lf 12953493677) (lf 12953493677)) (node (lf 6912794663) (lf 8707502788712033533960) (lf 6912794663) (lf 6912794663)) (node (lf 3522869) (lf 8781713109969049321492) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843072142) (lf 131956428857440) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178127595274244) (lf 990890333439754248) (lf 178127595274244) (lf 178127595274244)) (node (lf 1153054011731837104) (lf 8707863076682223829000) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3244397) (lf 87966299504672) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188972293469052934) (lf 1026904287253135384) (lf 999895880608383024) (lf 1188972293469052934)) (node (lf 15906218125) (lf 123157785346106) (lf 15906218125) (lf 15906218125)) (node (lf 14295834777) (lf 1112511164086730778) (lf 14295834777) (lf 14295834777)) (node (lf 17249050861) (lf 9445804899425009385484) (lf 17249050861) (lf 17249050861))) (node (node (lf 7822230220957683957892) (lf 1134999474403246120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 8412670146501176623132) (lf 1515687) (lf 1515687)) (node (lf 9371950412022486253726) (lf 1112511165563125808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3383707) (lf 693635711844433940) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682651) (lf 1116999922857476160) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 131956429357152) (lf 1564735) (lf 1564735)) (node (lf 7315742819) (lf 8781343808202534502408) (lf 7315742819) (lf 7315742819)) (node (lf 3522881) (lf 10335338522) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225560) (lf 1135033559263707238) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1794255) (lf 98415686500364) (lf 1794255) (lf 1794255)) (node (lf 2056403) (lf 5903624713299868942348) (lf 2056403) (lf 2056403)) (node (lf 3506553) (lf 573476) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 11275427880) (lf 129749620490276) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 123155772080156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 12013649934) (lf 7449862223) (lf 7449862223)) (node (lf 16980549813) (lf 6493974566855176880140) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206988890263601156) (lf 954870333855924252) (lf 1153052355081388102) (lf 1206988890263601156)) (node (lf 1369121227842879528) (lf 139652204838996) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16846135515) (lf 417828) (lf 16846135515) (lf 16846135515)) (node (lf 70927023841377) (lf 87970459942926) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10330428896601853558792) (lf 1008901983371526190) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 8412490003615593103390) (lf 3825541145) (lf 3825541145)) (node (lf 17248821469) (lf 135805658841168) (lf 17248821469) (lf 17248821469)) (node (lf 3375385) (lf 1153002877057531924) (lf 3375385) (lf 3375385))) (node (node (lf 52229017165851) (lf 138551888470140) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091565) (lf 1152996279987765256) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260753) (lf 1062934181703188506) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409359877) (lf 14362435670) (lf 129754184122416) (lf 1409359877)) (node (lf 11745419399) (lf 94569274638376) (lf 11745419399) (lf 11745419399)) (node (lf 6241820693) (lf 81368558493716) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284664) (lf 9395896332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 927837190347636870) (lf 837756401438113822) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441811996) (lf 135805658841124) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358904001) (lf 120955809267726) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6789122479188201341064) (lf 1035926879670681652) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325083) (lf 1135017068535447592) (lf 12819325083) (lf 12819325083)) (node (lf 958565) (lf 630578719991365640) (lf 958565) (lf 958565)) (node (lf 3457315) (lf 1062930883168223252) (lf 3457315) (lf 3457315))) (node (node (lf 122606352326799) (lf 1008923977362178134) (lf 122606352326799) (lf 122606352326799)) (node (lf 17248559281) (lf 74770213535752) (lf 17248559281) (lf 17248559281)) (node (lf 9372026984762366017742) (lf 999873890375745544) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3277151) (lf 1153009474127298592) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4764852231) (lf 756688309610414104) (lf 130856648556636) (lf 4764852231)) (node (lf 101166412513416) (lf 125355869110316) (lf 101166412513416) (lf 101166412513416)) (node (lf 16711868629) (lf 12013748250) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227619436) (lf 1062926485121794060) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 83417800140907063963435012) (lf 878300894658461736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466995) (lf 8412471988117571960860) (lf 466995) (lf 466995)) (node (lf 69825498701855) (lf 16577822828) (lf 69825498701855) (lf 69825498701855)) (node (lf 9482761497348356702400) (lf 1071934784022380558) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 18143888236557) (lf 1035930178205564986) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980123821) (lf 1135039059170656302) (lf 16980123821) (lf 16980123821)) (node (lf 135255904018598) (lf 666607514057605128) (lf 135255904018598) (lf 135255904018598)) (node (lf 3473719) (lf 8117288053041151606810) (lf 3473719) (lf 3473719))) (node (node (lf 35736342749213) (lf 1135030264486920288) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646728) (lf 1153019920025387016) (lf 1646728) (lf 1646728)) (node (lf 1007699) (lf 9445804897225986129928) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 999887084515360800) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261111941) (lf 1134990678310223896) (lf 8707854091473201627184) (lf 110512261111941)) (node (lf 97318524477583) (lf 138550948364346) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711950489) (lf 1112519960179884058) (lf 16711950489) (lf 16711950489)) (node (lf 16980549853) (lf 81373390077966) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838675991) (lf 864785695783780396) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 9371909845535072895004) (lf 1466535) (lf 1466535)) (node (lf 53332690051105) (lf 12013142086) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 87970862596116) (lf 3227913) (lf 3227913))) (node (node (lf 10537361549) (lf 1144021520621748288) (lf 10537361549) (lf 10537361549)) (node (lf 8523358271) (lf 1135032463845720164) (lf 8523358271) (lf 8523358271)) (node (lf 15906726115) (lf 6493974564656153624584) (lf 15906726115) (lf 15906726115)) (node (lf 3227973) (lf 129752707727386) (lf 3227973) (lf 3227973))) (node (node (lf 106113677893785) (lf 139654084452478) (lf 106113677893785) (lf 106113677893785)) (node (lf 1925315) (lf 1112510063635562508) (lf 1925315) (lf 1925315)) (node (lf 9224480056518695862450) (lf 666609715362562060) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3391869) (lf 15838576676) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 11678081070) (lf 1062970465587003428) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 136349911810076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972559) (lf 78070694699022) (lf 14966972559) (lf 14966972559)) (node (lf 1040503) (lf 8707583855704349605900) (lf 1040503) (lf 1040503))) (node (node (lf 918820095354028164) (lf 1026906486276390940) (lf 1153042459476590672) (lf 918820095354028164)) (node (lf 97318524526761) (lf 139652339056726) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070875) (lf 12013060132) (lf 14967070875) (lf 14967070875)) (node (lf 70927023611969) (lf 8781370833098833657870) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10268893333) (lf 131953073414190) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 9371972897029367824414) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564941984) (lf 1112511168515915868) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522841) (lf 120956211920916) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870927) (lf 963886881576763476) (lf 34636696870927) (lf 34636696870927)) (node (lf 35737953509409) (lf 1135043461646352504) (lf 35737953509409) (lf 35737953509409)) (node (lf 8855504637150434525356) (lf 120955406614536) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3424597) (lf 9445723842328297963546) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 15301959780) (lf 14764703814) (lf 2483134469)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 16443482325) (lf 990890334245060628) (lf 16443482325) (lf 16443482325)) (node (lf 8523833403) (lf 130851279847436) (lf 8523833403) (lf 8523833403))) (node (node (lf 1812111379) (lf 954870333990141982) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 17047617662) (lf 417811) (lf 417811)) (node (lf 139103322218653) (lf 573491) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224751809) (lf 792711604440793102) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 85232590831888008332066826) (lf 1135006071473012788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953542829) (lf 7822257251347178405932) (lf 12953542829) (lf 12953542829)) (node (lf 134156258156770) (lf 5460875831733246869512) (lf 134156258156770) (lf 134156258156770)) (node (lf 3457325) (lf 1062930883168305172) (lf 3457325) (lf 3457325))) (node (node (lf 122606218076303) (lf 131955758227542) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197630113) (lf 12013600776) (lf 141300197630113) (lf 141300197630113)) (node (lf 9372026984762097385646) (lf 990866690986868744) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3539297) (lf 120957017227296) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 878300893584719896) (lf 130857722298476) (lf 11208302727)) (node (lf 26941055082509) (lf 138550008840236) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101255833) (lf 98416626024474) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025498824900700) (lf 8707854071681992327180) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 99516339658901) (lf 109964250382376) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 1080959578549895196) (lf 516147) (lf 516147)) (node (lf 140202833862871) (lf 17180917811) (lf 140202833862871) (lf 140202833862871)) (node (lf 3252619) (lf 8707863079980758712334) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 109964048818240) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980025501) (lf 1135039059975962682) (lf 16980025501) (lf 16980025501)) (node (lf 8121016361) (lf 8707529810309797806088) (lf 8121016361) (lf 8121016361)) (node (lf 3440955) (lf 84667093254170) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293663) (lf 1035953267949748324) (lf 53330676293663) (lf 53330676293663)) (node (lf 876635) (lf 806229005090111500) (lf 876635) (lf 876635)) (node (lf 2007267) (lf 639588117598289932) (lf 2007267) (lf 2007267)) (node (lf 3473779) (lf 8707854082677108604960) (lf 3473779) (lf 3473779)))) (node (node (node (lf 900812293645844612) (lf 711654512359882780) (lf 122052099571782) (lf 900812293645844612)) (node (lf 131403384938639) (lf 15034024032) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867253227672) (lf 12013797408) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023726687) (lf 8191020979543525720078) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10268893319) (lf 1026915282369413164) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 1080989265364287516) (lf 2023615) (lf 2023615)) (node (lf 70925010313297) (lf 122052099489843) (lf 70925010313297) (lf 70925010313297)) (node (lf 3244301) (lf 8191075026037589147668) (lf 3244301) (lf 3244301))) (node (node (lf 10805813397) (lf 117661167542358) (lf 10805813397) (lf 10805813397)) (node (lf 4228243487) (lf 138554572865660) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 8191075019440519381000) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 792718202181648410) (lf 3162439) (lf 3162439))) (node (node (lf 1008894837821505688) (lf 1144052856904466556) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8634058124478226382986) (lf 1112518859728715788) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8121131061) (lf 9445399575458545303564) (lf 8121131061) (lf 8121131061)) (node (lf 3359103) (lf 96762392346660) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3309953) (lf 120952453644324) (lf 155653)) (node (lf 10699552943005363372067) (lf 86871887822876) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 5436465223) (lf 806225706689396750) (lf 5436465223) (lf 5436465223)) (node (lf 7852433461) (lf 693631313126834188) (lf 7852433461) (lf 7852433461))) (node (node (lf 122891) (lf 878300893853155356) (lf 1071977664975962182) (lf 122891)) (node (lf 1071961176731410574) (lf 16913072252) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241869907) (lf 87966299349024) (lf 6241869907) (lf 6241869907)) (node (lf 9445881521099734106334) (lf 6493947546356924235790) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253401) (lf 131954482970668) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 9150620974244193681436) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450596896) (lf 120952453726259) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211535) (lf 792714901499183124) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 126457260105830) (lf 10537312397) (lf 10537312397)) (node (lf 12953575583) (lf 9298185950421209350228) (lf 12953575583) (lf 12953575583)) (node (lf 1639370194860933164) (lf 792708304429416456) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3195211) (lf 84667764621338) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 13087752250) (lf 1071986461069115428) (lf 1597579)) (node (lf 6912598055) (lf 13423067166) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 806229005626982420) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023655) (lf 990868890009763852) (lf 2023655) (lf 2023655))) (node (node (lf 25840603750407) (lf 1134992877333479452) (lf 8707863122861712195676) (lf 25840603750407)) (node (lf 132504104607917) (lf 138553498501216) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332555767837) (lf 16576544804) (lf 53332555767837) (lf 53332555767837)) (node (lf 14167680481138641207360) (lf 78070694576142) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10805780629) (lf 954862086377865268) (lf 10805780629) (lf 10805780629)) (node (lf 16711688377) (lf 7895981175048344272936) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 1153042462899437660) (lf 15369789603) (lf 15369789603)) (node (lf 3408159) (lf 792714902975676436) (lf 3408159) (lf 3408159))) (node (node (lf 88521357615255) (lf 131955623551060) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575601) (lf 135805658841139) (lf 12953575601) (lf 12953575601)) (node (lf 61030076833839) (lf 792708305905909768) (lf 61030076833839) (lf 61030076833839)) (node (lf 3490135) (lf 10737713184) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 14764703824) (lf 9463472261)) (node (lf 3288670217) (lf 138549740404776) (lf 3288670217) (lf 3288670217)) (node (lf 1761367) (lf 1153019920830693396) (lf 1761367) (lf 1761367)) (node (lf 17114816731) (lf 990868890010042380) (lf 17114816731) (lf 17114816731))) (node (node (lf 10403111059) (lf 131954482855966) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811278492) (lf 2023504) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956250817) (lf 78070694854670) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6862900449933387776138) (lf 109963646165050) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550774941) (lf 1144024268058640428) (lf 12550774941) (lf 12550774941)) (node (lf 16376496357) (lf 639585919246123016) (lf 16376496357) (lf 16376496357)) (node (lf 3391797) (lf 9445723839029763080212) (lf 3391797) (lf 3391797))) (node (node (lf 8191075032088930599054) (lf 1026943873429831776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 21743960068) (lf 98415418146824) (lf 21743960068) (lf 21743960068)) (node (lf 141303419347121) (lf 8707854069482969071624) (lf 141303419347121) (lf 141303419347121)) (node (lf 3539307) (lf 792721500716531744) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1188963496369373188) (lf 963853892469833752) (lf 1062946276331012144) (lf 1188963496369373188)) (node (lf 11879686285) (lf 16107601972) (lf 11879686285) (lf 11879686285)) (node (lf 16711950549) (lf 1112510064575086618) (lf 16711950549) (lf 16711950549)) (node (lf 141304224719069) (lf 9445732841830971326476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7822122132367603810436) (lf 1035920282600914984) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 131954818383900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161194654) (lf 990890336124108848) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3514795) (lf 84672327663636) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 1026926277485690944) (lf 88521223397525) (lf 88521223397525)) (node (lf 1135012671697289372) (lf 1026937276695609428) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 197920146882600) (lf 8117261021547782684680) (lf 197920146882600) (lf 197920146882600)) (node (lf 3375425) (lf 1071941381091786778) (lf 3375425) (lf 3375425))) (node (node (lf 10625756950164884652056) (lf 1144039659006836836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925325) (lf 12013633548) (lf 1925325) (lf 1925325)) (node (lf 2023635) (lf 8781289767206029213708) (lf 2023635) (lf 2023635)) (node (lf 3408249) (lf 9445732852826087604256) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 13087506460) (lf 140746078863396) (lf 286739)) (node (lf 55528357437477) (lf 13423050780) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 78068748419086) (lf 6375989319) (lf 6375989319)) (node (lf 16712114357) (lf 9445426597056309575692) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269899) (lf 109961632899100) (lf 1153043558988234822) (lf 1269899)) (node (lf 35737416622125) (lf 16107864148) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087579) (lf 1112511164489383968) (lf 6376087579) (lf 6376087579)) (node (lf 9408965512754617893054) (lf 8707556835206096961550) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759285257) (lf 837765197531136046) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 1144046257217454108) (lf 4362543145) (lf 4362543145)) (node (lf 17248821471) (lf 135804584968272) (lf 17248821471) (lf 17248821471)) (node (lf 3227925) (lf 999880487445233684) (lf 3227925) (lf 3227925))) (node (node (lf 8117288054694580748428) (lf 136352864755832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325179) (lf 9298185957018279116896) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091627) (lf 999873890375467016) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178833) (lf 1153006175592693786) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 1638595) (lf 11811815472) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 136350046027806) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 12013699092) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 1152998479011020812) (lf 17249018101) (lf 17249018101))) (node (node (lf 96217938911367) (lf 878296495940796446) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080961229026328744) (lf 136354743648356) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12839366271999406669852) (lf 122057803939876) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358969585) (lf 1152999578522648590) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10805780617) (lf 1008905281906409524) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 1035937876733116456) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 630578717038575624) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 8781442893991406600212) (lf 3178785) (lf 3178785))) (node (node (lf 88521357582479) (lf 1144030862913814612) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744801) (lf 693629112828510216) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203907735783) (lf 8707655911099364409352) (lf 140203907735783) (lf 140203907735783)) (node (lf 3277149) (lf 999887084515000352) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1006706695) (lf 17046790270) (lf 17180917840) (lf 1006706695)) (node (lf 828759099802173576) (lf 116559775957036) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1108007568553951382) (lf 98416625745946) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889607261) (lf 1152998479011299340) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 46731190542357) (lf 774711504212951080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622741) (lf 9150296715071022415900) (lf 12416622741) (lf 12416622741)) (node (lf 69825498701911) (lf 14899634270) (lf 69825498701911) (lf 69825498701911)) (node (lf 9482770506747171569856) (lf 1071934784022298638) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8043618172539877081226) (lf 963877535123947578) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953493661) (lf 9372062976718496792620) (lf 12953493661) (lf 12953493661)) (node (lf 135255904018658) (lf 8781289765007005958152) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359031) (lf 9445804903823055896596) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140077751713934) (lf 131956429316192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1468229559387799623) (lf 999873890375589896) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 140753663541424) (lf 8781650052977196253192) (lf 140753663541424) (lf 140753663541424)) (node (lf 3309933) (lf 1062937480237989920) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1188972293469052932) (lf 1035911486507892760) (lf 1062946276331094064) (lf 1188972293469052932)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 16711852185) (lf 1062947928685772826) (lf 16711852185) (lf 16711852185)) (node (lf 17249050845) (lf 5682263785514463297550) (lf 17249050845) (lf 17249050845))) (node (node (lf 7822230220957885309060) (lf 1144006673658003496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 1080980469271134236) (lf 1515671) (lf 1515671)) (node (lf 1843297) (lf 1062947930162167856) (lf 1843297) (lf 1843297)) (node (lf 3424519) (lf 8117261028144852451348) (lf 3424519) (lf 3424519))) (node (node (lf 86322065875085) (lf 1135012668542779456) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 1035953272043389028) (lf 4362592315) (lf 4362592315)) (node (lf 8255299691) (lf 9445426594857286320136) (lf 8255299691) (lf 8255299691)) (node (lf 3547567) (lf 10335420442) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 136355549569144) (lf 106113677910173) (lf 106113677910173)) (node (lf 1925327) (lf 135799081844748) (lf 1925327) (lf 1925327)) (node (lf 2056371) (lf 666609713080860684) (lf 2056371) (lf 2056371)) (node (lf 3187075) (lf 655396) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 130849266335780) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 125354795368476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6375989263) (lf 806241099852414990) (lf 6375989263) (lf 6375989263)) (node (lf 16443547829) (lf 720652911562194956) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206988891270258698) (lf 963877533110681628) (lf 999920069864292432) (lf 1206988891270258698)) (node (lf 1369129474381430828) (lf 123159664394326) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832853147) (lf 1466404) (lf 14832853147) (lf 14832853147)) (node (lf 70927023841345) (lf 6493974567954688507918) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10330428900450345598984) (lf 1008913530592428078) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639529) (lf 1080989265498505246) (lf 8120639529) (lf 8120639529)) (node (lf 15101304993) (lf 140746078945331) (lf 15101304993) (lf 15101304993)) (node (lf 3408153) (lf 96766955749396) (lf 3408153) (lf 3408153))) (node (node (lf 52229017165839) (lf 139651399639166) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 9372081019704308629600) (lf 1581121) (lf 1581121)) (node (lf 139104127590573) (lf 96766150443016) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293521) (lf 1071941381092147226) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 130853695766576) (lf 2483101701)) (node (lf 15503581351) (lf 102265856147496) (lf 15503581351) (lf 15503581351)) (node (lf 12544308438262509879316) (lf 98416223371284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 120955675049996) (lf 2056315) (lf 2056315))) (node (node (lf 927837191354310794) (lf 864777999202385950) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 434227) (lf 138553901154406) (lf 434227) (lf 434227)) (node (lf 139103322218715) (lf 11811577904) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358772929) (lf 122055320911886) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1269787) (lf 131953476067380) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 1144024267790204968) (lf 16845856923) (lf 16845856923)) (node (lf 827429) (lf 8117197971152999383048) (lf 827429) (lf 827429)) (node (lf 3195173) (lf 1071938082557181972) (lf 3195173) (lf 3195173))) (node (node (lf 122608365609119) (lf 1026938372113596502) (lf 122608365609119) (lf 122608365609119)) (node (lf 17248559265) (lf 98415417786376) (lf 17248559265) (lf 17248559265)) (node (lf 9372026984762366017710) (lf 1062924286098456584) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3318163) (lf 96767761055776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 774702708119928856) (lf 140752253354076) (lf 79187223900077411688054791)) (node (lf 828759099802173576) (lf 126455380754476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430150809) (lf 792718200235491354) (lf 14430150809) (lf 14430150809)) (node (lf 14020102025499227619420) (lf 1071933684510752780) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83418980732527781374738436) (lf 837761898996252712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516153) (lf 8486258964412544385052) (lf 516153) (lf 516153)) (node (lf 69825364418591) (lf 15972810803) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 8191345238716696985614) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521691) (lf 131954483085370) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980123805) (lf 1080980471284400186) (lf 16980123805) (lf 16980123805)) (node (lf 1108016365720846502) (lf 81372987424776) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506487) (lf 8781370839695903424538) (lf 3506487) (lf 3506487))) (node (node (lf 53328528793629) (lf 1144037459983581280) (lf 53328528793629) (lf 53328528793629)) (node (lf 745551) (lf 1153057303420731400) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 5903597691702104670220) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3359091) (lf 1062937480238071840) (lf 3359091) (lf 3359091)))) (node (node (node (lf 110512261243017) (lf 1135014318682636312) (lf 8781641067768174051376) (lf 110512261243017)) (node (lf 105015240155279) (lf 123158187999296) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711753881) (lf 98417028399136) (lf 16711753881) (lf 16711753881)) (node (lf 16980484317) (lf 6493920524759159963662) (lf 16980484317) (lf 16980484317))) (node (node (lf 5838725143) (lf 954870334929666092) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 8412724189696705167388) (lf 1466519) (lf 1466519)) (node (lf 70925010329681) (lf 16576544838) (lf 70925010329681) (lf 70925010329681)) (node (lf 3326217) (lf 6493974571253223391252) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 116561655455828) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 131956832010342) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 720650711867850760) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 130852219371546) (lf 3260741) (lf 3260741))) (node (node (lf 123708011454621) (lf 1135043458626453624) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925339) (lf 999897532962947084) (lf 1925339) (lf 1925339)) (node (lf 2007157) (lf 666609716033650700) (lf 2007157) (lf 2007157)) (node (lf 3416479) (lf 15972810788) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 13087653934) (lf 1071977664975962148) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 138548935098396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16040714383) (lf 990890333842407438) (lf 16040714383) (lf 16040714383)) (node (lf 974951) (lf 9445453618654073847820) (lf 974951) (lf 974951))) (node (node (lf 918828891447050372) (lf 1035913685531148316) (lf 1062971565098647632) (lf 918828891447050372)) (node (lf 106114751783081) (lf 125359358771296) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846119067) (lf 16576462884) (lf 16846119067) (lf 16846119067)) (node (lf 70926889590881) (lf 9445453619753585475598) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88520954929289) (lf 1135002772938129454) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 1117024659587399710) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 1062970470351863900) (lf 6913040483) (lf 6913040483)) (node (lf 3162395) (lf 122055723565076) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915343) (lf 1008922874092453972) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862469153) (lf 1144050660901109880) (lf 70922862469153) (lf 70922862469153)) (node (lf 9298240007368015970476) (lf 122054918258696) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3490133) (lf 8707863086577828479002) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106501) (lf 15302418532) (lf 14898937926) (lf 106501)) (node (lf 2751782921) (lf 125355600674856) (lf 2751782921) (lf 2751782921)) (node (lf 14832803989) (lf 999897533499818004) (lf 14832803989) (lf 14832803989)) (node (lf 8255266875) (lf 140746884644876) (lf 8255266875) (lf 8255266875))) (node (node (lf 1812127763) (lf 963857191004717086) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 138555109113976) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 1466438) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224686305) (lf 792711605111881742) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 85232590957989897477251082) (lf 1135014320561684532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953542813) (lf 963880282963492908) (lf 12953542813) (lf 12953542813)) (node (lf 134156258156770) (lf 5903597689503081414664) (lf 134156258156770) (lf 134156258156770)) (node (lf 3457327) (lf 1071938082557263892) (lf 3457327) (lf 3457327))) (node (node (lf 122608365592731) (lf 1135024763170685014) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445602264933327044768) (lf 16577003528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9372022478413690945710) (lf 999873890375827464) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3178857) (lf 122056528871456) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134610055) (lf 864774700667502616) (lf 140753327095916) (lf 10134610055)) (node (lf 59926672416805) (lf 139649520484396) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711868617) (lf 135800021368858) (lf 16711868617) (lf 16711868617)) (node (lf 141304224768221) (lf 8781641047976964751372) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 117108525703317) (lf 954855489308098600) (lf 117108525703317) (lf 117108525703317)) (node (lf 417831) (lf 900822190524940316) (lf 417831) (lf 417831)) (node (lf 140202833862815) (lf 17181335680) (lf 140202833862815) (lf 140202833862815)) (node (lf 3318163) (lf 8781650056275731136526) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 954868683447631936) (lf 18143888187405) (lf 18143888187405)) (node (lf 16979959965) (lf 9371954901322555981888) (lf 16979959965) (lf 16979959965)) (node (lf 8120999977) (lf 693629111821877256) (lf 8120999977) (lf 8120999977)) (node (lf 3473723) (lf 84667764342810) (lf 3473723) (lf 3473723))) (node (node (lf 35736342732825) (lf 131956697292900) (lf 35736342732825) (lf 35736342732825)) (node (lf 1486246157188972554) (lf 1112473779751305228) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2007251) (lf 639588118269378572) (lf 2007251) (lf 2007251)) (node (lf 3506547) (lf 8781641058972081029152) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7379454317793297612932) (lf 878288799225069596) (lf 129749620490310) (lf 7379454317793297612932)) (node (lf 131404458745999) (lf 15302459492) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117010369560772760) (lf 10738393120) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 115457138711704186634747966) (lf 8707529813608332689422) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671546515) (lf 1026927928967725100) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 9150611967044938924060) (lf 2023591) (lf 2023591)) (node (lf 53332555735073) (lf 122057803939910) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260685) (lf 8707583860102396117012) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682645) (lf 123158725222496) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341871) (lf 139654084493438) (lf 8523341871) (lf 8523341871)) (node (lf 59930565189677) (lf 8707583853505326350344) (lf 59930565189677) (lf 59930565189677)) (node (lf 3211591) (lf 8117360110635189665818) (lf 3211591) (lf 3211591))) (node (node (lf 8265006124671624773784) (lf 13423018008) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15906611405) (lf 1071955127001006092) (lf 15906611405) (lf 15906611405)) (node (lf 8389566565) (lf 5903651734897633214476) (lf 8389566565) (lf 8389566565)) (node (lf 3383707) (lf 990888681219162148) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 10201686040) (lf 122052099489828) (lf 286725)) (node (lf 124256760676515) (lf 92369446043676) (lf 124256760676515) (lf 124256760676515)) (node (lf 6376005711) (lf 693632411363393550) (lf 6376005711) (lf 6376005711)) (node (lf 16980582645) (lf 693631313797922828) (lf 16980582645) (lf 16980582645))) (node (node (lf 221195) (lf 837755301926486044) (lf 1153042459476590662) (lf 221195)) (node (lf 1071961176664227982) (lf 17047289982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255152219) (lf 98417028759584) (lf 8255152219) (lf 8255152219)) (node (lf 9445881521099734106302) (lf 693632412638461966) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 13745439023113) (lf 1116999921515298860) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639465) (lf 9371981903129110954012) (lf 3825639465) (lf 3825639465)) (node (lf 15101321437) (lf 135804450734160) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 81368558370836) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 126457260564582) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 1080990368634028116) (lf 17114341567) (lf 17114341567)) (node (lf 1639378441399517228) (lf 74771488604168) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3244363) (lf 999883785980395546) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 12886040640) (lf 1153051255569743908) (lf 1335443)) (node (lf 11342766243) (lf 117658348077086) (lf 11342766243) (lf 11342766243)) (node (lf 22549364817) (lf 720657307662549012) (lf 22549364817) (lf 22549364817)) (node (lf 2023639) (lf 999876089398722572) (lf 2023639) (lf 2023639))) (node (node (lf 9961593097067773902854) (lf 1144000076588236828) (lf 8781650099156684619868) (lf 9961593097067773902854)) (node (lf 132504104607913) (lf 139653010145376) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725987057693) (lf 120952453488676) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304359002353) (lf 990869989521391630) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 101715094446217) (lf 954870335466537012) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 900822191330246696) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 1153057309057876060) (lf 15504007331) (lf 15504007331)) (node (lf 3440927) (lf 8117360107336654782484) (lf 3440927) (lf 3440927))) (node (node (lf 88521357615247) (lf 131955624009812) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575585) (lf 806221308240166920) (lf 12953575585) (lf 12953575585)) (node (lf 69826438291503) (lf 792708306576998408) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539287) (lf 87965628137504) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 14898937936) (lf 10000343173)) (node (lf 3825541129) (lf 139649252048936) (lf 3825541129) (lf 3825541129)) (node (lf 12618104422856248672278) (lf 1153057304226037780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816699) (lf 999876089399001100) (lf 17114816699) (lf 17114816699))) (node (node (lf 7748434236364146507923) (lf 1134993976845107230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 8264852999531353325596) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298154428528259072156) (lf 14764703795) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303419248833) (lf 990869989521670158) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8043492070650799079562) (lf 109964250529850) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980074669) (lf 7896161321232462676012) (lf 16980074669) (lf 16980074669)) (node (lf 1892455) (lf 8117206978352254140424) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 8707863083279293595668) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104918) (lf 1035951068926492768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 21744091140) (lf 135798813491208) (lf 21744091140) (lf 21744091140)) (node (lf 140753663541484) (lf 8781641045777941495816) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178861) (lf 8117360113933724549152) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1188972292462395396) (lf 1008889888743620632) (lf 1071953475719970864) (lf 1188972292462395396)) (node (lf 15906250925) (lf 13423296570) (lf 15906250925) (lf 15906250925)) (node (lf 15101239449) (lf 999883785980239898) (lf 15101239449) (lf 15101239449)) (node (lf 17249050869) (lf 8781713105571002810380) (lf 17249050869) (lf 17249050869))) (node (node (lf 7822230220957885309074) (lf 131952670761000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515699) (lf 1117002669220626460) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161129118) (lf 999895880608145456) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3547567) (lf 6493947549655459119124) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 1035933476740448320) (lf 88521223397517) (lf 88521223397517)) (node (lf 1135009372759752860) (lf 131955624050772) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 1925227) (lf 8191047997842755108872) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 1153006175592415258) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919820312) (lf 1144039662764933220) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1679499) (lf 16577036300) (lf 1679499) (lf 1679499)) (node (lf 2023603) (lf 9445372553860781031436) (lf 2023603) (lf 2023603)) (node (lf 3424633) (lf 8781713116566119088160) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 9518673074317735018500) (lf 10604339230) (lf 120952453726244) (lf 9518673074317735018500)) (node (lf 55528894308389) (lf 116558702215196) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 98415820439566) (lf 7449731143) (lf 7449731143)) (node (lf 16980549861) (lf 720652908609404940) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 109964250284060) (lf 1071986461069115462) (lf 1155085)) (node (lf 35737416622121) (lf 136353669906516) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 1071944679626792992) (lf 14967087323) (lf 14967087323)) (node (lf 2105473) (lf 8781343811501069385742) (lf 2105473) (lf 2105473))) (node (node (lf 10330320810210796666888) (lf 954858787842981934) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362543129) (lf 900812295054360606) (lf 4362543129) (lf 4362543129)) (node (lf 15101321377) (lf 129754385449040) (lf 15101321377) (lf 15101321377)) (node (lf 3277077) (lf 1062930883167944724) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 136352865214584) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 1080990369439334496) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091621) (lf 1062924286098178056) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211601) (lf 990876586591518746) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 14228217940) (lf 120958090969136) (lf 1089541)) (node (lf 11745419427) (lf 138549069316126) (lf 11745419427) (lf 11745419427)) (node (lf 6241820755) (lf 792714901700608020) (lf 6241820755) (lf 6241820755)) (node (lf 16712114361) (lf 96766418878476) (lf 16712114361) (lf 16712114361))) (node (node (lf 783713206178758790) (lf 810734803673841694) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 138553766936676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839492374438441861148) (lf 129754385448996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358969537) (lf 9530032142) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12416458905) (lf 1008913530995081268) (lf 12416458905) (lf 12416458905)) (node (lf 1414197357364863026) (lf 131954818482216) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 893029) (lf 76974940848136) (lf 893029) (lf 893029)) (node (lf 3211553) (lf 81369229738004) (lf 3211553) (lf 3211553))) (node (node (lf 122606352326807) (lf 1144030866671910996) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526433) (lf 806229004821676040) (lf 12953526433) (lf 12953526433)) (node (lf 132507192058031) (lf 8781442887394336833544) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342685) (lf 1062937480237711392) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1543577607) (lf 17047249022) (lf 122060555403356) (lf 1543577607)) (node (lf 101166882300070) (lf 117659287601196) (lf 101166882300070) (lf 101166882300070)) (node (lf 15101255893) (lf 135800021090330) (lf 15101255893) (lf 15101255893)) (node (lf 70926889492573) (lf 990868890010124300) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801155093) (lf 783718703467708456) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 9371657643955939688476) (lf 16443154581) (lf 16443154581)) (node (lf 53332690001951) (lf 16577708126) (lf 53332690001951) (lf 53332690001951)) (node (lf 9482770506746634698944) (lf 1152999578522927118) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1286173) (lf 1008908580441292858) (lf 1286173) (lf 1286173)) (node (lf 16980123829) (lf 1080969475362652206) (lf 16980123829) (lf 16980123829)) (node (lf 1108016365720846502) (lf 5682263782215928414216) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408183) (lf 720660605190799386) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 1117015865977405536) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849094) (lf 999897532694511624) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 140753663525040) (lf 9445732839631948070920) (lf 140753663525040) (lf 140753663525040)) (node (lf 3285391) (lf 1071944679626948640) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92919001325701) (lf 131951597019160) (lf 1071953475720052784) (lf 92919001325701)) (node (lf 61026184060943) (lf 16107651130) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711950537) (lf 1071941381091909658) (lf 16711950537) (lf 16711950537)) (node (lf 139104664527069) (lf 5903624714399380570126) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 810742500255236140) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 9298113862040845713436) (lf 2023609) (lf 2023609)) (node (lf 53332690051153) (lf 1112518862144634928) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178761) (lf 9445426601454356086804) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 1135014321366990912) (lf 10537361557) (lf 10537361557)) (node (lf 4362592303) (lf 131956697792612) (lf 4362592303) (lf 4362592303)) (node (lf 13355992209000642732130) (lf 720650709586149384) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3178821) (lf 120956614574106) (lf 3178821) (lf 3178821))) (node (node (lf 106113677910169) (lf 138554572365948) (lf 106113677910169) (lf 106113677910169)) (node (lf 1695883) (lf 135799081926668) (lf 1695883) (lf 1695883)) (node (lf 1859795) (lf 81373255860236) (lf 1859795) (lf 1859795)) (node (lf 3219847) (lf 14764703780) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 11543863340) (lf 140746078945316) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 126454307012636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731087) (lf 98415820718094) (lf 7449731087) (lf 7449731087)) (node (lf 16443416757) (lf 8117288045344570212364) (lf 16443416757) (lf 16443416757))) (node (node (lf 9887652997285959254020) (lf 1008892087766876188) (lf 1062970465587003472) (lf 9887652997285959254020)) (node (lf 1369129474381430824) (lf 125358687682646) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967070931) (lf 2023460) (lf 14967070931) (lf 14967070931)) (node (lf 70927023808609) (lf 8117288046444081840142) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10330428900450345582600) (lf 1026916381881040942) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639513) (lf 9150611968144450551838) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474209) (lf 140754065293392) (lf 141302345474209) (lf 141302345474209)) (node (lf 3424537) (lf 9932685332) (lf 3424537) (lf 3424537))) (node (node (lf 17044242358287) (lf 139651400097918) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356162593) (lf 1080990369707769956) (lf 35738356162593) (lf 35738356162593)) (node (lf 9298240007368016167116) (lf 9127378952) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342673) (lf 1153006175592775706) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73733) (lf 15033524320) (lf 140749300564016) (lf 73733)) (node (lf 15503515783) (lf 13423149096) (lf 15503515783) (lf 15503515783)) (node (lf 14832804051) (lf 81369229582356) (lf 14832804051) (lf 14832804051)) (node (lf 8523849851) (lf 122055186694156) (lf 8523849851) (lf 8523849851))) (node (node (lf 7600842271574514024582) (lf 109961767116830) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 483379) (lf 16644964472) (lf 483379) (lf 483379)) (node (lf 139103322218709) (lf 12013928496) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224751857) (lf 129751902421006) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 32437673631771) (lf 131954483036212) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 1080980470076440616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 8707493781512778776584) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 990873288056635412) (lf 3309861) (lf 3309861))) (node (node (lf 87421577519247) (lf 1035945571368353878) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115288670369) (lf 135798813130760) (lf 106115288670369) (lf 106115288670369)) (node (lf 8855513644349823500462) (lf 1071931485487415304) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375457) (lf 10737991712) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 129757271130206) (lf 9597689991)) (node (lf 101166882300040) (lf 16107536428) (lf 101166882300040) (lf 101166882300040)) (node (lf 15101255881) (lf 806241100657721370) (lf 15101255881) (lf 15101255881)) (node (lf 14020102025499227553884) (lf 1152998479011381260) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 83418980840616371454885892) (lf 864783496760524840) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466967) (lf 1080956280014962716) (lf 466967) (lf 466967)) (node (lf 105784551419033653416149022) (lf 15973376110) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 8707854072781503954958) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1135009370007896122) (lf 15944730714125) (lf 15944730714125)) (node (lf 12148121757) (lf 1080990366889197626) (lf 12148121757) (lf 12148121757)) (node (lf 8121016421) (lf 666607517010395144) (lf 8121016421) (lf 8121016421)) (node (lf 3359035) (lf 10335059994) (lf 3359035) (lf 3359035))) (node (node (lf 35736342749209) (lf 1144037463741677664) (lf 35736342749209) (lf 35736342749209)) (node (lf 876623) (lf 806222408020246540) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 639588115316588556) (lf 2023669) (lf 2023669)) (node (lf 3391859) (lf 1071944679627030560) (lf 3391859) (lf 3391859)))) (node (node (node (lf 756688309476966532) (lf 1143997877564981272) (lf 8781650074967428808752) (lf 756688309476966532)) (node (lf 131404458762415) (lf 16107700288) (lf 131404458762415) (lf 131404458762415)) (node (lf 1117015867253227720) (lf 135800423743520) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9445872513900345131228) (lf 666610814874189838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893331) (lf 1008900883859898412) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 9371954881531346681884) (lf 1564839) (lf 1564839)) (node (lf 53332689952801) (lf 120958292295750) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 720657309608706068) (lf 3178765) (lf 3178765))) (node (node (lf 14832345243) (lf 116561655914580) (lf 14832345243) (lf 14832345243)) (node (lf 4228341791) (lf 1117019164847833190) (lf 4228341791) (lf 4228341791)) (node (lf 16040943843) (lf 720650712538939400) (lf 16040943843) (lf 16040943843)) (node (lf 3293509) (lf 140747824168986) (lf 3293509) (lf 3293509))) (node (node (lf 123708011454617) (lf 1144050657881211000) (lf 123708011454617) (lf 123708011454617)) (node (lf 1794187) (lf 1112511163147206668) (lf 1794187) (lf 1794187)) (node (lf 8389599349) (lf 8117234002149041668108) (lf 8389599349) (lf 8389599349)) (node (lf 3441021) (lf 17180917796) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 12080734260) (lf 1153042459476590628) (lf 1597575)) (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (node (lf 184724396580942) (lf 999877188910473230) (lf 184724396580942) (lf 184724396580942)) (node (lf 974935) (lf 9395535884) (lf 974935) (lf 974935))) (node (node (lf 918828892453707914) (lf 131951865454620) (lf 1071978764487606352) (lf 918828892453707914)) (node (lf 132503030849705) (lf 126458870415456) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810525) (lf 5369126948) (lf 1810525) (lf 1810525)) (node (lf 70926889590849) (lf 9529753614) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10805780631) (lf 864790093830291508) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 1135039058096914462) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 1112518865097424988) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 129752305074196) (lf 3195163) (lf 3195163))) (node (node (lf 86441664369572614550798358) (lf 1008922877850550356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238511067168) (lf 1144052859924365436) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9298226494919463764140) (lf 129751499767816) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359063) (lf 8781650062872800903194) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 15838576710) (lf 2483200005)) (node (lf 26940786647049) (lf 126455112319016) (lf 26940786647049) (lf 26940786647049)) (node (lf 16443416725) (lf 1062947928283119636) (lf 16443416725) (lf 16443416725)) (node (lf 17114833147) (lf 792710504929165324) (lf 17114833147) (lf 17114833147))) (node (node (lf 10134659219) (lf 1008893187278503966) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 139654620758136) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344076) (lf 2023494) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224686273) (lf 8191147080333092323342) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 85232590957988797898440714) (lf 1144013270727770164) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980123835) (lf 1026930677746794540) (lf 16980123835) (lf 16980123835)) (node (lf 15839568098) (lf 639585916293333000) (lf 15839568098) (lf 15839568098)) (node (lf 3211569) (lf 1153002877057892372) (lf 3211569) (lf 3211569))) (node (node (lf 122606218043535) (lf 1135024766928781398) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 806241099449761800) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 1062924286098538504) (lf 141303419363565) (lf 141303419363565)) (node (lf 3211625) (lf 129753110380576) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208351879) (lf 109961364463640) (lf 96762392526896) (lf 11208351879)) (node (lf 59926672416781) (lf 16107552814) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430052505) (lf 84667764465690) (lf 14430052505) (lf 14430052505)) (node (lf 17249050875) (lf 9445723834631716569100) (lf 17249050875) (lf 17249050875))) (node (node (lf 99516071190661) (lf 1008898684836642856) (lf 99516071190661) (lf 99516071190661)) (node (lf 417815) (lf 1080966175619760156) (lf 417815) (lf 417815)) (node (lf 140202699579551) (lf 98418102419504) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326211) (lf 9445804900524521013262) (lf 3326211) (lf 3326211))) (node (node (lf 51129505521685) (lf 963875882702389312) (lf 51129505521685) (lf 51129505521685)) (node (lf 864793395117523100) (lf 1117024661869101120) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 197920146899044) (lf 84671522357256) (lf 197920146899044) (lf 197920146899044)) (node (lf 3506491) (lf 990876586591158298) (lf 3506491) (lf 3506491))) (node (node (lf 53328528777241) (lf 131956697751652) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695949) (lf 1112477078286237708) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 8117206980551277395980) (lf 2007219) (lf 2007219)) (node (lf 3539315) (lf 9445723845626832846880) (lf 3539315) (lf 3539315)))) (node (node (node (lf 900812294652502150) (lf 756690508633669660) (lf 130849266335814) (lf 900812294652502150)) (node (lf 855780697969049742) (lf 15436677222) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1117015867253129368) (lf 16577200160) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 115457138711704186634616894) (lf 8781316789903305113614) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671546503) (lf 1035922481624170540) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 9298185919634883772444) (lf 2023575) (lf 2023575)) (node (lf 70925010313249) (lf 129754385449030) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293453) (lf 8781370836397368541204) (lf 3293453) (lf 3293453))) (node (node (lf 10805813389) (lf 123158725681248) (lf 10805813389) (lf 10805813389)) (node (lf 8523341855) (lf 1135043458961997944) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478765) (lf 8781370829800298774536) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227975) (lf 8191147086930162090010) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453079196) (lf 123155503644696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14832738445) (lf 1153019920293822476) (lf 14832738445) (lf 14832738445)) (node (lf 8389566549) (lf 693631310845132812) (lf 8389566549) (lf 8389566549)) (node (lf 3408255) (lf 999895880608120868) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p26963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44c1cc85948f3f18bc18386a1223e278c107879f222611d44c8479f856a03cc06781e305962444088462f87ce0fdc25f8013058a00844ae896112ca25b410784a312b611d40749113019e3c2a0e6c82b0c5e073238cc6eb0faa1752320c79f216118be03183d286570fdc1f38718839b0c0c222802500420fdc4158469085611bc195862f064a0bb417482e710260c1c31083f907de0f9c046808b0046073449486412226219c34d886f10ee18fc2f986890a52138c2c781c30cee1c660c184c08c830ba41738307056a187c04680f30e3226743208865223e1a6c08a89ad0e2618fc37583370e9a25241b682e48e3303cc15a8605019e1c6408949298c3e25744b0885d0852181406780f302261c4c38a86eb0dc21e7c3cc90b109e210d20e6c82b08d211bc195832505da0bac1748813060e0ad41818621122607344ae885d12ca181406780f3041e044c1658911921e1c520e6c02100260b140748307088a0fdc1f7808d011625140798929122213840e6895f0d3626b430280cf227d257e1fb844507de13844ce89c313aa22fc067820f09aa3c32494c9cb060e0ad40f18115134a277438a8605019e083c37087450595244e2908550922316b42a947678ece243e3fa87449173191c344486585da0ba4046808b039e075c0e188b88c83088c11089a3121e44ec4d24595860e0ad4121823d21820b2a2a2c6eb0e9a0b92181c30308b2244a181c6210b2a18cc2a282e105be0c7c195832506060ba4409891108d211744cc892912be21944d88605019e1a8434d81e3137a26e44e082c90c7e1d1434386e10b621d9c32049118c4216543198545122225f43108633065611e419282ed05d244f43108633064a256c310863305d21a6c8a0832b10bd450607889950c7e1a2426f88b6a27b0234045911301e244f44b688c70d36073426f89f8a27b1a844ad511f93521a844ae494b92761a8448f45958c1a165430680130c12182c303881307ee0f9c010894b08ba116423084bf01d225f44ba911f041e260288fc85f019e3c2c2518990936b21dc349887292f33c2c27d8f08929f008c00d86870d1216c42d6844b223d252e30486070bb2188440989b5137a244c4d886a10d26257c4dc89c1070e156434385ad136d244e23789788a8b1514234891188a625e2320c913122115163208545133211744ba4913851e0e7a320c31f0b2b24a422e89208a8b0c9430285450c3a252c067859508ba20aa2cac2b506060bb4174808d0116257c16487450dc21c5408881cf03ae070c45e4545864a0bac174881301161654489895f0c8215141108911050e16bc4dc4913864a11744ad88130b2a0bac31089130bd215422cac5952279244e17482e7011a0cdc22c88130b2a252c067860506060bac045913f129e15144e58221122616bc143513f856a078c08887198e320b24372874892970cac19282e90c422174436886508b2251643391130d3621bc43b863f0b5a1a1a2cac2230b2a15144a2864185d20b9c046894b066e191c32089c10d2a26f289ec9b708ba26124a2c2e905ce023422e845912fa251434d83370c8e26522cac32512be11744ad45458c0a0ad4195862f064a0c0c1b682e50e9a1bac3a182c9058e033c105820f10ca21544358459222616542a250bf82220b9485f8712a27708d42d78552a2731c5c3f48768a26f181c3195135870e18fc899d12d0d1144c60b08ee0a24320bc40380210026202c0729121019a143c0f88d4f101d44be2f68300835f008400d844b035e040a896c3f707de023404580250046006c00984e301ee07bc0e1512b8c2a0b42894c08d01120084009834d01d206326a7c08d011634ec6ac819d1a9d449e2398844a24b070c271512382060c02890c0cd1a55447e11c8300a23b3b840b08de8a23744646f581551bed44660ad81531df134ae04680891a9e35440a98d2aa22f1b9438c511589be073247dc8fb041a082c49848fb91f6083c47742d1857a0b42889c86710e61a8442e51118112443e7f4903304c238ba886c375221718e4197c2b7065d44263fe879e850b18fc343428385060bdc14251078a2a04940be8202a20b0354881c7750e1f1f3c3875101892a051a87fc5e90a791d9617290bf0ec914fe29f85db0a892e6e17482f704a52d7e5af8b9b0d2a2e7287ec6b5070e1a2287dc17921f30224024809a8f871ddc2b086dd8dba1f0a87bd0e121ca43d63e587738fc21dca879c3ff0092061c04d50f18fd21d4239ec7d30e7943be116855284a30944175825681ef03e407b84e307ee00b2876c08b016543ae46c855b1309233647f855b119943a601d825b0e7f024c14986f90fde1cfa873c14f098d43962978037078d438e04986db8df61b6c3b983c6a1c314bc2c250df8dfa43763e787aca1b714dc86cc043078d435e01a824300cd43562b883faa1a7048c07150d18eee1cde3da8736a19f10cc25850cd84de02a2865c49b07f5024e0418092a193010c11f90c780a2019a054c0850151431602182410a6a085a861c4470baa1e843ebc7f50fad1dee3f6877aa1830b943a190bf8ffa1d3285ec053015142ee2a48b40a15f0e4c31f90aea1731bdc381c7ed0e05047608e8300a16f1fb438e50b58e3e1fbc38250b385ae0b841d150b18852111a857c62309ba1aa434450ad8c4a08b418050ab883a02da2aac2350aa9) (q (ReplayFast.packedGroup 6 0x23b6046808b09ba0712468c6230042006c3438689129e1e7c26e9122919b0234437c2bf0c8e0cda433c0cf1122118c446435981961902195c45710550c1e07980f1117906be41b81af039a1a5c183832b10de0d4c484432b839a1a744248307035e0cac1a9890286570c1c1c386230c7e1a1c0d781cd0b5a0d4c4664307839a1a8c34b81af065618a40108013125223cc4b488d712e2164c18a863f0cee0d741ac861101c611ec4cc830703f906be0e681af11de219c44fc9710d462752433c1cd035e219c46f889f13951da63b487e78fd21f9a433c1cd125218fc35189690703235c311855b0aba259c4b2820b8b5a14842a782f70d0d06be19581cd035e2204468869d04160d3443388a4841712f44408859123a0e1c31188eb062a24ec1c082b50bf6082c45282c70ab60cf43a189eb12ae1bac2d683750eae1a1c31a832e91a307340d78881097a23ac44fc6230ab615744e389c30b5a14842a6488190de275434889d090df1a7434b89f890cf12f4475808d011220dc34e887303be216448e886707623eec7a8815b1c21216604582a110b1219e0468089051640bc7b4815b1c5d1e7e011801b0b5a16c411c44bd93961a744f74381829e23ac12c80210026038c49d8367097a1e7c1c086230c8e1a1a0d7c1cd06560d541a781af10de12f6009802101c6220444f869710ce12f4496489f90ee24fc25ec0cb041612f2440c8970d2e229a437c0130042038c31183870c7e1a1c437879f0ab6227c2d6889c90df24d42d6885d8ab624ca3cfc20b0ab612f4065879f10dd12f604680891e163b8c0ad8dec835f004c01081cd06560d541a780e310a6237c43f88d10d2e032c4768641070e18fc1d781ae86570fdc1f384bd09820624195439f906e1a5c426432b839a12f41f383f7097e1304195835506ba25f2195c1cd0c5212f423d83e707ee12fc260832b073e0d5433a88ef11021a8c48f895d11ae21744b8820b019e0c1c77881d9116916560788594922f045447bd1170fd521562ae883a897b073421b843d087612f40c189450cc619d442a81fd11de23dc35188d712d225c431183930d0e16b44c448f7839a23bc46f89d50c460e4c4e586870b5a2642477c6970d32258242ac1cd069e0d4c1d883a7075e215447b86971206242431186870b5a233242ac1cd10aa1a5c440c94b11bd215688881af0516215242cc5b105052156045855b0aba14fc4ed891713ca27742d68282835f008c00d885311a2239c476887f0c461a240658687035e16b42d88239185a0c0225ec945097a198c33a885510a6237c43f86a303be235c1a789a111a1215642c835910aa24b443388f7112e032c1a9896103ba3bca42ac3150d2e1a8c4cc83531102215447781df1343032c7794999811a022c48f88f312e2217444582b50bf60d1c06581df12860b247708745026e1b8445a87150726070c077811086b30d3c1ac897d91e61a8c47b485987f200940118859057a0d3c1a1897d12c21a644e589d50c4617cc16882e90d0e16b429f85289323156c4e3497d8d4621744a1888b03be25f416849898ab6259a4bec08d01160ba417681c3116a25d609b8f5090b321644a5c55d0a7e270a42cc0891296216444181df12bf3e947df82611c21252e105855d0a7e226c43581df01963bc24a2c91111d7237c34e88ea927724b434e893a9263243c3f249299252274434f896092531a74351896c9223156c2ae89110d3a270c47d89c69223278c47d89ea85f303e41c981c283930e140e141c5838a0be40e448fb8a421502317c62f02c61c5e0ac8dfc8c83023404487170c812196311913490bf1fbc39747d58c1e163c29d85e90ced0c1e1c983068ed71b9c3b54641811a02243204717a2364472320d11b1dd918be04680891c2e3be40ab8f52873f0fdc1f3808d011206341ad84be87330e7c89c8114863f1fa438b4307811a022c0809114839b0734422430380ee0f4a0e6c1cd041e0c0c23489208607083c0e68303088a188440983f707de02340458307125a0c7c304863305d20bb4192891f12961a6c49a893f0b1e18fc33b86890656449218fc20f125a1114012802107ee10ac31083f9004624c418f863305ce0ba4192891f12961a6c49a893f0c7e17cc34385ad0a510c7e31085d90c0e252c49d8693126a24fc1c386870b5a15644994307841e11bc490420f8c42183418f8632839b188440980210036004c16281cd0c66176c304860b060e11cc23780e900fa25d44c0820f10be033c6a985590a5e09144c489851e1e3c142e0854c860f18840e686330c12182c30385f50bb2204c18183990c5e0c1c4d489a10d2626944d683870d0e16b42ac89a2860f204c1818621039a18cc2fa86090c0e182c01182c5002618bc1cc83e707ee12fc2ef85d9060e1114010801b0faa278c34989dd13ca0e1c34386890b5a16c4896823901d221ac1808641035e23ec15283bc8fab0f9c1fb84bf088a18843ea847513221a4c4ca838722651f561078307058a008400980e90c8226d41c3868710de15643cfc5ad10d9190615a861f01e6033c1658f0b0e8613c437586408c5f0f9c1fb84bf00260c1c16282b50c3e00844ce89c313a210a4107897d08ea03a443380cf05963c2c3a1864d0a5a1c621ccc307056a187c317879f133a270c10782c70e8a1b8438a897d08ea444c07980cf0222) (ReplayFast.packedGroup 6 0x2e6c0318807104e0c3c183839889b7084403e81af0a1e136c311863f0d120ba419144db835e0844420807d06b212dc3a244bb871e09fa1acc50f07f20fbc19082a70b9a173c12782fd045208b42de866121f906be26d807d108212dc10886e10a5212ec1ac81ae8977023404581c50a3612ec0e941af811a022428381af0e9a063c0c681d28dc30fdc1f7835506420a9c1de879f070e0e1428d879909d6115c446452980fa210426d84b704221b94283852912b626343ea8699130226543a58557130914a6283808d011211c43a6818d0dcd06be283808d011214a4238874d031a06ba294c95b131a22dc34c90af132906be283874d0dc206bc445887b215e14a2372c08b011a071440782110a3612ec26d80210026202c417882b08e20394372880683a7074c405479f854e19d42e741d383a6203a3ccc021002606bc1a780ea8e97188c2d690ee823718fc08d832a89b7136c1084745904e206c4224715845a154233bc3830ced1b9e0d7880a8dc3023404485070a1e1d340d7818d114519de114829d04fd08461088840870304b403c42578c4244da108c381069e0d541a9807d054e0c8437087150cea163c127825705ee08b41de8677025a1b9c40f883b0422155c47f46e7903e1b9c4bc87451136155c44e4745819621b42ab886a8e2b0e0403e82a70b9d1bae09681fc87030e0437046e79386155c4e346e3886e17ca370c07d096e211233bc0210026190609280e28c670e442d88229050d12de3108329226d0e0641b86a3104d0c8e17b824e841718841948632839b1884319411b8b8219da03ec11b096e073403e83230c7e0e0446f89cb0c46156c2ae89c70416270a309c61305a10e060e686a300fa12dc08d832312d218fc1c044bd833e0b948788726864723bc44f407d80fa046c25b81cd06460e7e22f882a864721941cf411b896e01f40e6892911d612f44408323070e046c0f786e2823701f437081cd096e1b9c320811b125212f44408387119a216431183230046006c1de82a506ce0af418082390f3e1a1c2f4854c8237047c08d81ae8c83225c34e88a4835f06bc32046e78dc2073425b892911020e1c03e8323097a23ac046808b011207cc0c6811b03861b8e488862307ee0fbc2ec85df0d12253c27146e1839a12dc1fb83e7097e10ec4a2462f871a23322cac6e70e950b2615a82c8896f01f41acc47110550cae311863f0d09074e0e98826851f1fd43cc41af81920234044862f011a02243a2407d851e01f442640ef91ee044a03ec1cd00fa1a44424407d900e06bc4298355051e073430c807d069e03bc0f8881f0bf6204c405884d101e032c1bf859481df214c077834f035e0d54046808b10160cac28381c5103e032c371880e8657214c1aa880b01de0d3c25b8359065512de42980ef069e06bc1aa846312420d6444640ef90a60d54010801301c60d3c429407d90a60084009835500fa0d3c071407d835e214c0e68317096e1b841aa808d01160d3c375811301de03c403e81c910f501f6046808b0036004c3208d2b0a0e01f40e28457060d1bae0d78853039a0c5c25b86e106aa023404580890dd607141c28507038603bc08a87150e8b05740a8815f1c111c5643388828dd70c5c40580cb115e03c40e881148dc3073c0fa81f1022e0454078834f10f6032c45744b7839a214c0d7801b00261c543708745096e10b437581f500ee4482375c5f9062e0d541a7842d0042004c072808d0116217428381c510aa220c37588ae8dc70744371485d885a0cac42ac2b5019e0b2225bc85310aa12dc1aa80210036004c0728891069e249406580771a5512de42a8853035e0d54231888d08c612dc0108013069e038c1ac892090ab06bc429801b002601dc0f881f50a1e00844178463069e248445b888d01c6032c6a74853851e0734413881b8d3221323aac62512251d36010801301ca0d6c0744529811202340c6869910ee229c0ee85288dd70744372c0cd0dc50a3e0e681af051e206a294c62f0c810cae49288f311050a3e420863f0c460a3c28786890d0a0bc42d685150656183c29488e50aae238a294c60f10a90cae26d83f907ee009401180210cee163c29485f3065610aa26dc46310550a3e3aa88ed0c7e188c0108013051e141c25d84b70d121a14072838d0b5a136c48488c30dca075c0e8888a8dcb1b8c3728887019a2522372c08d12ea156c44e46e3811a022c7378efb033a3b8226dc02100260394046885311ae2354455887f11ba075c09b80cd1dc10a3e14786e30eaa136a371c6830a35136e1c885cd0b8e164c154428f8eaa23b431f86230c32233434386890b5a16c426584db123a0c5c18386e30dca0ad415b885d128624344598613051e075c33b85c119011b8e046808911ae235446788ab11ca0adc1b681d7044a0b943a687510dd61b8c38987270222067c0648137031a202a3aac8ed0c7e204c31190fd09b621641c388cd09961a1c2d6891d060e0c5c37282b3056a234418c885c8dcb18642ad891912a626dc110837505ca1d5437287a52162268c23190ea90671ff43f1481b903620ca48ec8531213156c43648c38ab6230a419c1cd10921a7c413481b908220cc42c881a906706bc0e68833100d23ce066864090670e1c46683170c32204c424882304420adc31c8375065e1d64370874f05ca03cc41584571065))) (q (q (ReplayFast.packedGroup 6 0x124c46b43ab8246233412582490c5e0eac0fc48ef84e60c023e8c7b50fa11b9620d848f0a161b921d5c62f01160eac14e830100ba02ba476c03d04c214dc87148eb810a1bc43828065014e04140c781fa80b3016402d830091cb0f1c87a858491c702241ff8181008a026a040c03d01011bd63b186f48103108c3c786f9012101fe03f80110101237e028880e8faf0b942ea87d70e9d02ce045805f04f602ca46ec1b70601235e24885f29137226c206840f213d217e09880768e3f1fbc38f47ab90be1eaa46ac24500d5234637886f98fde1be2422c08d1089233e4b189730d2e25aa3d6c7ad0f9e1dd2322c645073d233602b88c7808e01da461c4ff095d1b8628386e09173091486348b7809205b406080ea916b03e41c781c28e531ee439448b3885a21da457c03d0a5e438a3e4c7c90fde1e3a036c42d098d01ae036800100d51d2e870852f0e9522ae06b870d8fc21c3238ec71d0fda1dba3d1c7e90f452196340886485f3123c17c48a780ae011403d48a38a26131244fc5790aee17ca05ac08b016922760c781e89137225c83f841320f5225e20484072115222e3e787ad219d221e01483fa9107041407247fb8a221fea341c68309cd220634085b890ff0f042f9477189e212ba1ecc3d907aa1dc243dc12300f11c063b1870090ef00dc1e24873820a0192436c05721d91cc63e7873090cf1fbc3d548658a1a139a424c08910912176280842690a702340609100909b022c424c05701612116060849b028d21061ff808b0302026a419c031012520be313862309d520ae313862309c1209e29785352049153e17985f10a9d1f0e3e183c69047060c101481f87ce0f7c058480f8062019a403c1530d1202ec3a247238f9e1c8a3fdc68109cd197e32f86670be51f5613f85bc8f9b090487443b9880a101c81e43ad875a0ee4180478b87c20f9c3b3c2c3058200b23a3c23f04251d061228a368e7f00c4122873e8de71ed43a046e58366138a360c7970f5e10841ea84ac8d7300f43724689810600e40ae80908c5f06b40d8830089d313f421344e58f6a1f3226dc4e907d613921f7c3ed07ea138a1d0c623071a22e21cfc6230d110dc6709815b1f8d0c1e1fb83e7087a131a17cc50b098908463c583dc83b71d343c741d7807a074e04980db8842008638087630f2d006e28a84c48027006c06d90371092075c0fa81f703e2203c28a880b011a004c254882f0042208c09b8f68804318bc426869108ca2112009c80b011a022400980211c823df40ab813703a63c9a0ebc84901b640dc00d83f707ce20dc0eb84c51016129c81741d7830640b427d902e83a7208c19c80e283931f8437940db876a006e7da801b109207241aa80da8393074c06d81cf0422075c0ed80db039e1aac0e487668423136c0edc01b1092074c06d81cf0d82075e3a3880e83a71f540e9880b03aa20ac283883683a7036c00d83551091037641987fa81b7209c04681cf0116036c0e283f703b60fbc06e84e103a60e7c40341d383c620da0d7c7ef0f91037604681cf0116036c0e2801b10921434108903681b7076c00d81cf01b640dc06e81d3035e25b20e9d03700360fdc1f781d30faa13ac22d81d683a7073c0d788c681bb036c81b81db07ee0fbc27387d5117e22d434d88c881b7076c1fb83ef01b6139c3b340db904e075c347801b039e02340448767101e074c424850906e2063435c80c901ba036c422882f103e0c442fc83a083b7210400d81cf011a022c42986a70d6225b44e881db060e0be44634853a06e006c108884883930fdc04683ef0116139c270844b0391113e1c386b30779006e22781cf07ee02341f7808b106e006c3b38853100e076440783850e8e070c22584e10d662102429c7670036113c1cf881b87ee0fbc896838709c11d9e0e7808d0116071440d44db87ee0f9c40584c51055006e227808b039e20dc32583f7011a0fbc41386a10036136c0f190370d9a0714403846109c1113e3b3882710ca1f5442e8853039e0fdc1f78867077a0e1c275886d10e6141c405844f225121ce0e8880690db214c1fb88650faa0fbc42e81cf10ce0ef41c3886b88b613aa433c85d206e0c8403e486590a6203a42ec76710ba209a415c08d011220ac70181611ef92176363884086630adc09b833090b30adc1984853839e023404581c50a1a073c3b388270e8f023404587468ecf073c42990370d2a1d9c476884c8ecf1d9c40748538ece073c046808b101e14340e2482b82a60554720479f8ffa1fea3b3c79f072a073c0468089031e0dc4415868f03ae074c0c680c901b6037440f882f060a18141d0c2c90ece0e82415d0370d3e063c89381d68f3f141c3cf881b901e1f56046808b0faa3dfc0c88ebe8fab02340458193032a3a123cfc1cf011a022c47681c50a1240dc34a884c8f3312340ce813a8ee302ec09d475781ee024a3a6c7ef0ee11d2e87a83c68e8f0e141de82ed03851d1609d86e7a16e1bda372c52901211b8621e84c08a530f1407bc7010ec61de2011c77f0fc21c1a00dc1cf011a0094011801300360fbc04584db038a137c1c981c301ee20dc0f1880689b7203c0ed883683af203c0eb8806873304a403c436b8fd21d1a1acc7fd0ead0c1e4e881e310e50846415807d042221040d783590a1e073c25b847108ae136c3a282890c4618fc857868906d6) (ReplayFast.packedGroup 6 0x2c033515d8c96167a3a7c25d0e9d456e09488cca27f010c89f474f8ad21d3c88e5159a1a2085a8abc6f500cd45564779153837e02c23a7c4e50e9d454602185370795453e0298411014d45363bf83dca1871c14441c74d21c9121e01b83c511060192242c487090a00dc1e7806501e6430a441c42d1105430e1e283c7079e0f44218851d218526961e5842d13491b8624781870dc1452e424838f10d9070620d81c1109102ae13780aaa28b45141e250cd882e43328a4c3ff02ea026a8a3c433131245163d690f0a28709bc8a0c9130e0e1dfc46344b38c9e13fc259513f92d24344862513d8eea1de438786f5227744ec06a51358082014489a513b8012019289cc42d0789064e05d8192a26f013402091359dc244ce4798988a25b0e2c0a5498980822622894c41b03762122893c2690139449637791238ef6231a890d0f121961c2c3d7511f8066013477086f10dde1c7c38183d88a4f08c42938206a23b14dc889511580ae23bc3ee9114a237141c25f5119831e225a88ac1271199444e2b48584a22304c4090830090bf1f7442f51018df21a2287ec4130e6523be05888ef21d943ce2478507098123be1c788eea1e313cc09550ef82e243ae060814aa1d31be440349a58172003407582c50435237605c813a8327064c246813a8f4305744d28ee0837306e446e47858f3a1e12147c429088e10d414787a0a1c712240c8895302751fb609487eca197105486543d983220f6405350cf81760352865c195014d42f606090b9808e10f409480e4a1631124215507b82ba41ea857c053082206440a980a721720242220c3fd0cde1104263494b8ae202344a550ab8486431a84fc04d00c941ee01e852f1e4f1b6c0484ee182160192701c4f1095537f6022809a9a9f1004134809e9a5703dc4924b9b81221c3c37e49f984b6024a4f7c0e30c2e03924f5c1b3083621324f2c41d016618bc42649e38a2e13123fec41d0ff9277620785490799276e01e825b139714d487149c78aea15cc2f949bd87fa26f24e1c3d104da151c2db40ed81da084a4dec59b0b3e19a42e64967881e259a3aac7550b6d26e62368202934310544d049b784a228da011c3d10046244a076c2c501cf03b400a80e6906720cc468880e936b00c4121896911e6203a4d6c1a71269269646880909347058c21986b8934306740534999883a21224cac43301a926463ee8076931b0ff43348596931310cc1e249858da61b4431f868a871b0e34323868a918f103c463498187be0fb42cd497d8162017418049798ae217042cd497580a21b7c3bc83c492e304b403b413f891204fa095c48309590476095811c92db1c0404849678a6a259a4b5c77b0edd25a629a83c692cf0f1c2a4876f0ef60f424b2c6f9012125863bd86ee929f253c4ad495d8d0213824adc0bb02b204ea4abc703014d254e3918709014d15fe327858a8afb10cc020857f0afa12c43d68924929f1c74492494b8832432a4a4c0c7005925161ef809a928704b403f493f877607e249dc3bb040124d60b288969267122409e48038ec2200a496c1630072025a494c1650fd91f4e24d87d2924b10cc1e549218d021b3a2d5c7d10b55247e2448732923b122405d813e918f15241e8489b8ec20cba44bc0c1028d201e0188090900b048c46347fd84f243b23a2c48d0e891fee02680a68feb09e43f9c41d01691fbe02680a88fdb030407247e984de244a3f0c19d0f321f7e00480a68fbb092412583008d73020c35c47db810e201a3a2c0390e891f66202842282371a9c08d47d388321fea341c4190d051e6604387988f8b055c88c44478c3e111a3e0c61f216118ae30c862a8cff186c33f467d8c3619f20a0c087028104e60438138827f021c09f413d810e04f23dcc55716f104ee043813a8157021405542c7856a0b1a165c2b50595029e04280a68123020c04840958106025204bc083012d1e6e44d876d880a225a3b0c76d0ec11cae3b6872a8e371db438d47838fd21e0a376c7e90dd91b5e3f486d68ec71fa43cd46df8ec61b7a388c7630e211c2e3b1870a8ea31fbc3a8400f8fde003a39ac7ef0e691e963dc87a48f3b1ee43ce42058fa6081239dc7d30e751ed63fa87f28eb31fd43ac40558ffa01523d8c7b510091b663f086d88f131f843e0477f8fc21dfa399c7ed0e651b563f686d48f0f1fb43d845d58fbe17523c2c7dd0ba91e0e3ec85d48ea71f6c2ea456f8f8a15ba1eec78707b91d463c283dc8e9f1e241ee47338f060f72172c75305c91bb63a882e48dd31d3c17242058e66081202ac6e900a91b5e3768054801f1b5c00746df8dbe003a36cc6d9001d1b5636a800e9233059c04d83e3028d244e208808521791c563128714850b188c14249118c4643f2486c62521dd05260468148828b02340a2414b811a052a0a6c08d029902be04580ae8d1b022c85540b7811602da342c6230d090cde15f83368d17188c34646878c461a1a0a3c08d028d10ae1df842a813f022404f40a18112028204cc0890131179e311868a818f0b0c06345518c4a15422aac6250aa91536312854c8aa718942a942078582081a058c08b01610276044809c8137022404d444d8c4e1132059c41d0165153e2f3854e92131adc25b407d8d1e01f247fc08921e51f3e21684c08f671f3c3d947458106055c05d8745012d23ce3a686f091af)) (q (ReplayFast.packedGroup 6 0x19b42624b9ba2021e3a4e8c63b0cfd26a618d912a933b14ac79340a9882202a2448c89113a212a44ce49198b8a19ac2ce48a58cea1672069cb9b01a5224644884a5094e26a2448c891094622921eec77307b922f626684d3117920de41c88370059207e0d381671232026c00e881e8733011c1cc52a18c12082a94fc1a7133146d68da87d8a53b00ec4fc529b88160134122880ea53319cc2f940bd817a03c409d50f982da43e294bc5f3113e0f048dd529587e616f2942c051250a1f62934c10b24d14a4e02988c6a523131c23184c4a51f0fcc0165181a302107a4abc95700c94a360088098a15700d4855528b881e49ba4b0c5210a9901a64b08068a51304142768200a50f102c0268423250b45dc033480f884645dc407512587be0272863c051224a431a941c0570496092431780ae90470ec4411528182fe099404c41a587fe05d46fe40c5818a06940a3527f82de211293ec0db23b149ee2778407084948d61da83b10b9904262028108a34b0f8c8d2430b86160b2a8d5c4091312076c8d55219832a48d28b1c0370f1e1e343c8874d0ef607248b183c6910f023424e8335110d47b620891ec9387486491240a980a61c0c3bd89c3015149e6200826b013d49de2448155027547d6436914b23e949d601e83c4a3db1dec381805323da029c2229202a4e709d4139811f0c5e0802938c04d136916361fe83f50b1a131a937c05107a149b612f80928f9f053c3e7526b878a1eb4255496da1822db23d7c4af12da1eba934c23f00d5499e3738090a4cb19ac2cc5171891e0b5e1fe9170822f03d43e0410f822e0b5c0875263861618aa930c03124b1497e01c809100421f628d0c175234149760dd814ca4b7013420586f70df61c0c0e480a9014e019c91780f106f6088418990bea4b30134205812f825e019292bc05100c9495629a8f26a4a710a421a47d781b6024228ec51d0fad49460a991d0a49f286c926ca150aba281a443c8870295492e0218968a49310448f6524788161082922c55714fd490e1ff8181013d49060c480e6a47f17e4315523d89ba0e4c2f3523b8a6a14bc755523987fe062c05052378c320c5c07886eca46b01344ab8066a467060c1b25231899e0a3a910c0e1244148be01b8064a45b00f4049522b881602a2914c183244f19b426147e1a16e1c0c20a87e0a44b14bc1e352238b7e46fa868c3c721a20872479c8f3218d3c9e01e8f26a443185c16847ff8f6a1ffa90fc5950ba9487626687c0a437102c211521983b6108a90bc04107894856211804123a9484e12282411b1d48462ad8b0296af156c5ab520f86b21fc2906c03d0eae0f12905c40b1d7548261fa83eb0c4a188c2d95207809a019a85ad0b50f312de65978b6f0aba2de2902c56908121cca901c18f09c548063ef813aa3ff1be48e950df82c6476486f84aca3fb45ec3c7874d131147ee24184070ea147e637d86f90ee61e3c1e28421085a13b426144c980a60f42261c4c307c6132288fc151223d476e37c870323b602428fbc03d232147d603c807b045244428f9c0450b5d47c60c58265013d47be1d882aea3db014c1e7495b8912256a8f5c41d109947a63d684b0a3cf14641da8202a3cb0f148f1c7ad0959478606081a9034a477c02c8990836f06dc88a51df824e477616680e2a3b7000405351d98072058c04851d780a20f3a8eac1db0789474e0ad91d1807a0242893c07900f603e43ee4945808a251443645af8802449a2d0c41d10d916662cc83e50b4115562d78554a39f0454282871b0f75473624d8148a39700b43b3822f0601472607881d902290df61be867c84fb09f40d880b4a38f18ec42c4b778bfe12a432a4b718c6e19f25b6c5ff061e215247bc5f9022223dc3154b318b5a179a596cb6d16622cb42ab8b2a96db2dc42ae855b16d92dc65bb855916e1471634f83110c561da63b483a2a387439487b877307ae1e4421151c18816108c38580a8a37f15c42ce51bd8c7e0e7a3b8c4830ee10846042819d091a084405351bb891e10641fd51b98b8210742db51b78812108a8dac70b122546ce02891b1a35e231a3c0c5610dba1e028d7d16f0fb12e4633d8b90a2db05848b6917aa35b0e4c34551ab89f6107a8b8c51322e146a621589c68b0f130426484810c961ccc3e3858687df0fbc27083930d0d44b60e48486890b014424184848f4344b444b410980a21e8401b86f10efa1e3c03283cf0842042427b81df01221ae437d828f0ee6180c1e351a7836608028d2c3f50b35468e0b591a1892a13028cfc3f509814676284895ca33701240c380a09dc300cc7705199886e10ec4e35197893605b444b5195a32600848bd5193806246460b08090825f45dc210411f825e047c180495d883225724abc9570ddd05960b281ab112d463e36c86faa31b106c0d980b0a31706ac0ff518987760ac28c3c9570f19461627e81912307102c8bf84208e171c2c3cb51818e661e328bfc78d0e061fea8bec191014d45ee27e8420a29b231c2b4914ca2f31f648bbc6f50f2d458e8b183d0a2eb0eec101517380a21e8601887a0a2e319a425f516f8efe1e423aac5710b8209e420e80b30eaa166a8b6c021012145ae3ec91698042024a8b3c4890ea145960d987f4a2c7156486351618a1213128afc49b039508463858210908b06ec42242178eee1de439b86f5042e) (ReplayFast.packedGroup 6 0x120c36b80550e4e1c4c0d1811303c901b633a8cc6801f1b64608825300da170466a8cc105760ae401e8083236e1e3c0078bb900a232ea621c41b036602d209cc2bb056e00f40a992670271306e060814c980f0f7c1f6859e97372e6c2134bb182d20cda4bec5d90bd21502159c62f12f9094e60382b301fe01b401e8253055a0abc11d83b1191e2ec48638c8284a709cc603806d18f20ec415882b504a60c6c5324c07856603fc60d85990566301c07fc279083a15c48dc87fd055a0abc05a80ff06420e948564c1f8f2249ea60dc52b007a4bea605c62702020c02603ccd5007a19d46038c0a981b0d840a183689817024437c878f25e1301e0b08cc69807259c62c4ba58a6a2f325d1c3fd0cea060c17c4ba189ea4ba2199c60f0a8106de08c88cc823719ec55d40c5807a33c43ec406d823617040628675036e0ff401e806d1816167a036c3fd07ea01b20dbc11b0b82335208dc0c5007a19d42cc852b07fa46fc97d40c58db2331c08d83330189046e5d18cc717421704977813f007a06dc20183ed174a046c2cf852b19f6300c1d88169034e04b40fc4c03980632140b08f268237106c1f585c50ce2046c6288c2b1982336c66589ad09f619ec28d8aa6974b4bbc09f82b301062e946888c4318de05bc1d5808102c2323a5d0cc0d0db22e8429580c5827e301c01e80c51836126c60f9221878e34ae0ed927a97431b648d28ba0981b00f440181b707da166c605c52b25f5300e01e8bcc97470f7c66381b70db230420dbd2ef027e015c05890ed071e0acc6288ba3036e30aa5d0c0c5066714d460640c5827e34ac1598ba11806301c0b780c10296477c793833302c201640628c0aa2b3010c8ac4211882a08421ecc15107b125d601b8974a1c70554871494f8082253a48fc087123d0d961958364a433105490c4967880a45ea47bc31711ed15f6021896687b70f6c2be4747806a1d1a448c14f1121477e02391dea37309e48dc420585720812492c0411249274620091428993104426445fb86f22742185c5fb061547c628b9228a38f0ffc8f850b186f2471a13ec41d04f9125e24b90b08dc30ffc37047d383561f4a48ec1591239466e1ff919aa18b0c749104bb387da167236cc03d25fa1b6412c80930dfe1cdc377c2b9196a431464946d98db214ac01e92f719811b66377867507fa167c97e803d0ae233545d986d8a5fb1bbc97e857119aa0fd433a83fd00db33048db878f0df21d348e89275029e01b297ec67507fa099c01e859f0b3a14ac2e092fb99aa2f3466052f989da131236cc6d919694bde20592f4843700f410d52f599e2108a452c3fd11494bce1d882b0a5e346dc6604cfb979a317a678c1db078d327e0b890bc8ddf1bbc66348ab807a0aec15a88ab23a127e633a92ea843727e412d86ff0e6e086a5e6c3c71787076c8db44d78906135a36cc08505760ae436c4bb380a632ea5d4d2ef18551b6636c870721991b9e1d78202827f056c8e986e7027d1bbe67886ef02c2056c0b1814f007a021415d82b919822ea493a842d094a491c3c7800f00a630cc62c87ed808e1fb25d4c08505760ae43b787730daa1e44029927b186631640608c8325ca33ea377c16102b6058c01e808505760ae45d486d50dee1bbc3b7878d012649d41e384a5248e2f0c033820d193d2ea601e804d17862ea45d88bad02ca2f3493d878f0e9a0f1c29a8bb299e30214678918f23a24bbc02686f70df22f0c5d490b70f1e102c93d917b027e2f345d88165175933c697892f323ee1be43c792c519e14bce35c91d125de10b437b90b7027e31646198c831253011c0918928827f0aec15b813ea5e30214029918f85760ae401e918f23a1264628a812d10450316060814b112e0e2c0238123018a2642977c03d05760ad48ec843325dd34ae01e8d2b23b1086e15c82b50076086a977c163115722ac37d47cfa4ea1f3c8e847978816021415d82b9009a00dc21186df0f2d214e0b888528e8f0ae415a874681a70aec15a803901a548be028922ea4df1014937511d84ba4472976c3fd0cea4bac0e3911b891e446a975c49502ee131a974c40912d24b9e0ed841ea28f057c8a341a982d20ccc0d48144a5cb06ac24d8169028d450e135809c90f7011c43d492d80a6450a07bc0f712594b8e02b8380a5c315243e152df828e4b761f580b091d7013447552db87fa130296cc0d9005912d625a83faa5af10b490652c7880e4b1a96ac04d21954b4e24184ae8e331c643f88654a5a3097c457487f877e21fa8aec24522ae439289dc04d1dc1064e0a88192890f05b406084868e2312bc2b3915c8d8313f401b84330216057c36086f50e2244ea867c151219d1036241840d0e654b3e26e839e82cb126c0b252cd848600d4943517f881645fc8bd51a187fe4682965c0cb00d545668ac83c6a593262408852c789ee1082962c40b22f54b0e02480a0a2af455c3bc50fd890643f2401c0570ff916ee1bc863b065e200c33e45b58b760fb42da52c18802028295fc0c102890d962f383a1070e0d9295ec6390ca94aee2678116a573160432952b7862e48fa95ac7e70c554ace88487f0a56311b407152af8c0218e4329920f065d0e261c4827ea55b180416448b5811a022c45a52ab84c23fb2931c5fb24c54aa63cf8b70a54f0e442f352a58c6e19fa951c7b50fc947162fb91c4a203)))) (q (q (q (ReplayFast.packedGroup 6 0x3d647fe89c3000a49da0d7c6e1223a3c1203cc1c1035e0ee403c8075196a2a0420e85c880f306bc11d8057008a01e40e084230f2a1bcc2c283df083a37f404e85c9121a09645018ab105260a640f1861d044a0e6c1cb839d1542118c2378457151a2adc54c92b701e61f8c2a282b506ae29922c2c4230f2a1bcc11d804522962124436826d04520a4c12c8099049e0bb446b430b8a262a820d7c1c1008a015c03b81af08061014203876d229633f40599110835f229c02b804500ee11ac23881210382108c3c781af0616229c02b804500ee11c48ad853f22610c2e02283ff2342027412c829707d612fc325852f0b150a5e8a581c710910706022841b10da32d41368a9d047601d488c81c107ae10148a984fd09d245543c78795035e1bcc2c282931e0e096487741c1883621b4114823b04da320c0e0804500ae108c3c787950e9a1bcc36e90db052e0a4c1ce8259013a1e2c180831b0a7e14bc4e183c30aca298c5008041256e24c41854a9d808a015c03b915b08e211ac66d853f226210148a984fd22aa2a7429b8f06a2ab010421981a2a2a73604802513188461e3c3a690db223a3c2c29784fd15394476211878f0e9a01049124329865236da847c409080a423a88cc3ff195f062c6fe43299f7e42a43b9879106524b1c3ec9088865342a41949033083621b411d826d008a1dcc3c887770de6108c14984e9080a096491c90828653106c43681c1008a015c04588a7195e09ec2e48328995f01dc8888caf19d943c62a48826a1df061404c432980ae011420d886d0a7e2aac8778229049e0ca44868ab70aae2ac2877c53f155601dc52084750aba2ada854d24b1fe532d60228057011632d44168766a0ab3f947f94caf80ee44443b38caf0482205208cc047023202fc0724fe58fb23f3e0ed924a9b6f36dc71c4fa382de052a7a9c5690685373e07c83009b83010c4e14db79c5e387c6c0c52f008609744e183d711c934562b488e49a23010436c499582aa00dc08580bb132934266c4911d1b8133ee2448cfa9a0b14dc41e4cfb82aa12b2673c39d09f207a2671d2050f19336e28383ff091e062c2604ccb923e1e32663c495098d1ba63ac86e89977057c65d4cc1818205b40724cbb886643c21a1c0870685306e24d8c1a8b0b14dc12e8584996b015c02291f491af05cc0e34673994e130433988d6994f1314261843b11ad324e24a90ee991f492c7f64c8b87d60f7c94847c58f8a322c0ae81631ea5322e3e291311dd932167dc90471e32451c8224c8380ba454a640d00f228e404263cc48902b612ba637c3d31059319e1d8836898bf0f8c1fa859c98b3017c4774c55834e05222c6c3fd0b3216342cf4c518866478c4c44c4b9f3e13d47d145298a52025a624c275036202ba61bc9890e3a256a619c409080e429a617c409080a36da615c4ef09f6373a613d05509ea413a466c1231199304614f928281ff09e4621827d0ae210742e085b901fe0abc2f683bb073d300e13386750b3103de07b8988979300f45dcd16908452ece6c084fb1af12eb620484051f9d2ea627784fb1fc922ae13388a491030ff42cb83f5097d211663f8c7b222120161ef8bb28ee3102420f4747880a1bbe02891628db7171420d82790ae2220236cccf1258d1b5e7b68193208d0d0e246873285f3014446342df8912120c7c842dd8252233412582db8836015c8aa421b895e0f542104213857a0afc1b3411385860afc0a540d389ee1404854400f8226034c007413f89ea1082089c03d001e096404986ff0e6e0a2437740d384ce32d2036c41b037602c2007c6d9001e304202ac16f2231003e660800f00aa14ac01e806d07fa19d40c182f925ea101c665406d80aa14ac007803d078e1dcc3c8806d18a204fc663406d822605940368cc6801f034c02a8cc10cea0ff4295800f007a084c16d86db007a02440a7852b043619d41fe83c70ee61e4421384ed098a123c62581530846101c64542db8a5619d41fe803d02ee125497584c5085a13b409c83ca842732041098c5502a63c9a109d2eb085a10f416d40d380aa14ac01e86db198e47dc63c405580aa034c1fe86750306167c1fa801a83470f1409cc1db084d034e02a8cc101a6044e5d48cc681a7003c0698113027204fc625825b253a1bfc37c87370f1e1d1c93d8bad13d6319a09cc2bb05720ad401e8083194e096c94e86ff0dee1cdc36a87470426012c5e4823b1009044e62a813f19c5034e0bd800f034e26b40b292bf07c60fd4240859f0c960d0c0698cc702264a7464940d399c6339c277927b0f1e219c09284ab085a039a02ac05503460ff433a859f198215c416e82df18f230ac66a8c5102a604e406986890812076406d42df831210f42c642dd8cea0ff4975842d087a30ac455815d18f10b6e6178c8102ba22aa0d1c1a319810b4e1f1825387ea167a0d1ccc7027e094c0d18c4923ee1be43c78c0284a74bbc61391f70df21e3c4b38c32834705bc4228c7923ee044e37c878f00db49ec66540558b3201548d2806d027e4bbc62889ad185501b6036859880ab19ac33a864b00aa34546828c85027e4bbc8fb816118be30dc37e816f21ba21143b88d0880ab192c36c806d18f247dc0b084fd00aa1bf48ca90dd07aa12ba02ad2ef027e0b7c16982dd05b6020c8fb816109fa1bf437c918f0e6243743c784af12ce) (ReplayFast.packedGroup 6 0x112e22580ed05de0eb42c1cd9b24f61e3c3a690db1b050eb61e98d9b1b3a02cc13e841d0366143c6418bbd1776047c10083ad0b9e368c27d8b6a889703b41778d81016609f420e8bb5176e0f76159811f07b90bbe1488045103e238c4f5840508960bbc93d878f0f1a1d3486d8f528acb15a487e800324490bbe2028f6f20a6021c24682ef22a5112e82790591ee2454c043848905df00048a6429180ae04b4022807701660a44177824e8523112c022881f11c60a447b7927b0f1e1d3486d8f56852326640c7805711c60114148878b21f630b461b8cc88523112c2468999031e16841368057025a011403b823b25c6238c0e789e506420c6c13d829124f630dc3c7874d21b63c0a148c52f1e363fbc05d90db04ba1ddc148876e889726640c78045103e238c4f5904f199a3dc461b8ccf0737015c096804500ee4b8c4f589e506420c6c13d8f1c81db03b41cd8d9e87bb14540c086e68737238c828908924f50b1e02b804511c6207c4cc818f07ba0e6c66982c687bb31b468e878b186e43ec61f42c79332063c02b812d008a01dc971881f11c6279418d83211ec609ec163439ba4961dcc60f9050858f406c61b8f0e84f705e48b040ed9b3e01ae4f59056809f013c717405d87ba436a027c00d01da017471c827b07ae073c44186f10f1e1efc2138e35001313ec6c0803721ca14bc12287770eea1594033806b09ca1c3c18b8009009e160c32884a7094618ac3f287eb121e445c16380d7022109ee07690a91c710176076800d0a2a38e413d805d00be42a42048405080e391c7258bed17d6060c0d9848f0d060c0408f839a84f742a420484051c96101c20284030a2a38dc0d986e5091e20bc05b844b0d0609ec5f5811f0602060c1cdc3af03f901e62038078850b1aac14240ed9a5e2ac47348057001a21ec466812d01da470c12780b30a5e14fc1cd51c382f60ebc16691618406118c0734e6981da14bc29f800d07361074426818f034e37bc71a8c371c01399e2978a529723302c23fc62108fd2ac60068515025a060c10183b501da14fc2e78ab081db003471480ed13d6398472d872b89de101c2e5d2e7249503b60068515025a27ac7308bf917f6060c0fd820303620ed41d78e6913ca13d473385cb0bce2e42006c00d01da1cac81650f5878e43d42c4513d817e00b2881c64b09851cae6cc91032091068644186f0817b26243ba90dd0e1e1dbc85b843302b202ec2448c37123a035425684b1017a0ddc32781a10a0a1cac3dd5103842e3fb26dac569081e1cca10bc03721b614dc12e823f042d265601b810b131210cc0af913c887326248818994837f0e1c2f340c38872030a076c00d01da06fa364d07106863df2332cf2906863b9a32ec78f09d1070632e8665252d03b66da86c901da070288cc76f21c907060e090a9806e270a6dac0ed1b291b26076903288a712fc22986c8852f101c4e140eda15203b46da82970fb23eda061c0c3092d42a67df80ed81da42a46c091190fb213a480251199b6a03b414b90a9a2c242263c7874d215103b60768d8121121f6496384270a0244628d2c259238544661ff9007201a062c88c4f539fe23fd47ab84071ea542268d280ed9b6a03b48fa92c71fe6481421688770ef21bd4864908923c547d67f9810b23ea23566db86f081db00dc3c787910e6a1d340e48877085a23547f9823f00d6019c082800b1e3e466c0c3825901d942263709088a23319b488c5205a58e463c66d9088a3eb48bc035823f2011478e78790c91e6546e6204911ca34b0a5c6da518f880a01e28b1c44912b94586274905091ab1e440e4810b11a90ee604383b8a233123c8b04db59b6a36046c150eb8f1e1d349124db59b1e3f946da478588521e149294db78e9a492a54ec16d21d5229e01b87d1880a270a03cc05100f11c763ec840522c506fe0068e39037e34ba14bc8830f1d06fe01b89c3080a38c203cd1630fb100360068cc5001a32e4669807907ae10142c28c9c80f3108c3c7874d21b6325a006c079205a01e43e88db7001a06de825913f1fd90036661800d0166266420e81bf036e05b406091df037106de14b88a7036d06fe88c8c84801b3ee4894841d229602cc4cc8045231e23fc0df818f00ae330c180812700ee08ec7f68f6d208a097454e848902aa003409d871d21b5463e4cc9129031e44648228f1922d330dc7b651538a9214bc2b483c711ca1f0c3bb828b0b5536de03c8e328fa301e482443b989124812194c18f186d01e66db832900f20ee47da45a9a44a1ddc3b787730fa21dec3c885a9079a133420f513f8ad21612898c9891de12a7629b9158877301e454e83b922323eec7de8fa509de345697390da996b15247db4ab18a5e2aaa54ecab102522a72558c41b10da09b4424818f2252011402b807704762a7447f852f1ea23e947dd90db04ba44fc24487770ede0034148c4e50de61b7485b81410b160a442b2836d23892a7620d8849031e44a488c8fbb1ea230dc7794a9986863da2531c5371a291616021853704ba23920d7c71d032501e603c81af12621612500c47108d612fa498c405080e418a2c2c079035e44642c2878f11af1d3486d8fe8914f21b414b822905da093a3b6c5692069161620f92c709fa41c21cdc5c9155506be0d781c1880a40aa0d7c41b1092063c89484230f1e1c7c3a690db035e)) (q (ReplayFast.packedGroup 6 0xff46da8d9d07ea10b497c81a29b6b19d41fe859e9b5b168475b4d9d8cea16322d5c5490b561dda686c3870b710f5e16183d6868f05dc0a5834725d5342e0c78144912f05bc44b4d0987660ac2677d00f13463c22676d2c519d700848fb4ce984c23e92671c0f3051d333e0b0815d1e150c6615e8318998f14344ae4cb982ba3c8263cd21b08161e3c3c687910df21c0c0e488070ff6074484f4c7387660aba638c16903f1315666c8cd70c5d310e2b4874a8b4322bc95585a1115d30e63c8813e8b43098413e8fea876f076c09f41b3988609d428781b30b42463402f841b023e0acc1db91a6983f101c5e44bb798e231cc18046138c260d7a558c2611fd52a66216864b121d2796216814f0d71255e0268956929f13ec63c493199c646da487c515075d23ce79f89a32135239615e82bf06bd235e31086230da1230e2058bb89107011c0918cc5198647847b648738ad243da420c03d103f102c4e147d1885a1efe8ea84228f7b46b40fe476d8df21d343e746e388761b8a3a7c64f118514a601e84bf098a10b40a785288e3b12540bb84c482e305c466346e783b61dc2372c4f325a51b260c492268ccb15a487041b7807a4892004c009036e40b22c3c3b502d207f22c2c515087a130a268c34101c512ae0b5849518a9122e12290c683d713e41ce81ea87af0af407443cf8ada122c39943af8306130a1a1c25b201101e6025807886330c64180432d8bae1794310844308f90026004832d068622bc1308fe8875b14d48ac4343a0660cb600492d1001200f405e80930df21e3c3ec80ec859b1e3c2114297807a270a13ec03d0fa106de00492d1036d09ee2228476836f00244ed8ff28283008421140ed93b6402205ec25b1fe502e627b81d6815b12244a7406b859a039a02ec3ad103d0036285848f0d050026004800d00d603b4056805d017200441d680b11eba3dec20e90db0a6e09747ca877709ca444a05cc05d001a01ac40f80091ed90176006806b015a03b400481cf0146021c05c8011005e0114024918d0162100c1ef841d00ba06dc13d8489028202f461b83dd1312133c3bb876f09ca1dec1a18d090ad2475c83f41b7a48614540c0825904f902e6043800d00d603b40048841017209ec24481b71ff641bc82f90db1b6a1dba13dd00f213244fc83440b9801a01ac42080ad01da00240e780a3083a02c400e804b208a02e478c812502f202640fc834b01c502e602080bd186e0f744c484cf09a21dbc3bd83cf207102b60068009015a069c7b640ad831e01ac00480ad00920f5c03580ad005e021c00681b301da002413d805d052e42548079099091a02e214bc515248609640c083ff04fb412c04385690b0a404420983430b0e1dbc89c427b80124114006806b00123314661827c815b00340d980ed001202b40db805da0d63fec837841300b9050679c8f091e7a02e6209874e815b063c006806b001202cc14b8c37015a00dc13d8f1902f2331424481b1031e18bc08f82cd075e038c0738203017210b427683c50ede1dd485b90dd028212ac196864b06c509ee161827a87af30dc78c427b857a30e4092817901c502b614b818f186e02cc1eb80ad1b3204b4971807719863314317831b064209ec78c465183663434685862e87af02cc20e81b110da43b45e28bc71aae0074159811f02f2477214bc841208903b6004904880f3106c0d980b680d70024719404f806e439412288f280130034027800900d50176043848d0ad20172004c037052e01e400480ed002201241d6918d0ca2101c36484ef07ae15a420f878f0f1a1d344c4866487af3e0c8008f2d07ae436a364c76d006e194420386e70d921b947fe46e7880e00dc92183ff0a2a060412c88e50a6e3d6404383430b0e1dbc45946e58ede436a328cfff20ee3dfc86d85370ad21dbc47283b904b2490c838458382f202622b2c4ef07bb26241ebc7ad05210eb60088015034e059c96f4079875a01e481f43ad852e00dc82b81b30a1e4634621908f0096017c140842307061e4410081c910e50a5e20e800901da004402480b1031e069c7b48cb9196e3c5413e8c37205d09f6059827d083a0f72076c0ed00120a5c025871d20550a5e8c69031052e13bc20382ee852f2104817400981da36040048011009246341d6829707ae13bc8aa8f0287af36047f843ada34a490a004c0ed075a073c87287770ef21dcc36e86f50f22108c21383d70011112e0bf81fa875b21041d68297806e0a5c82743ad90824634025871d20750a46244843302b212b2076d18f207d01ae006804f00d63654006804f00d640cc076805713d604b402288e3103e01dc11d8290873714fc555429192621db41cd83ad0522418a1d6d27b15321e32148cf7f20ee0ee4148439ba0c241d436482918a5e15243de856081db03b46ca89eb11c624c4148902f09de0bbe46b82c78f1e107a148c999031e4a7c47189eb19d633a48388f7f186e0e6a076cdad19de33b402b812d008a238c4cc929f13ca4b8c03b9073031e3e04190831b186e09ec795406b81da01ac81f8d9713d6238c81e903b24f61e3c3c6874d0aca4102035c06b05220b1c008918d1b3a160c14880b304fa10745de8bbb07b90b1e420806b05220b1c2c18d9c858f01ac148884109960eb2035cd9f058e01aa076c0ed05de112c6d0913f1b051686313862309b5) (ReplayFast.packedGroup 6 0x43b420d83ed07be100c005803d108a01cc03a887b02822524196833f06aa146c826904502c213fc8239145085a1e1c2cf864b12121b9423d84d70f511e1e29592a1078e11ec3b784d7888a1e1c26b49498016015c87680af083611fc422887b028201d40398403007a0cb419f835501a6146c1538943884a29d44ff878f03ba259243dc05721da106c201832d0bc9211623f805721da106c005915b108a050612c83ed007a050478c8c851b6a19d42958c8b078e05dc3b790b70dad0506201803d0282108c3c786f90e9a47dc04883c7078a053c295842d133a3c6a422c47f04b20ab402b85c521da106c20185e59f7230e47d2447f80ae43b4201803d07332f2459c809286ab062433a8c8a867f099c1f58355055e2014060833f1f450d5613382af100a0e141aa834f038e03f4071432d84ce171463940b982ba497a037c03d0a6a492c3bc87730e021e440378689236e3d2a037cfe725c23f32005c8030016250c11d890d00de0a7c05c8cd707322dd42a48c9a8173015c401800b1892250c125824900de0a7409689eb0f3621ec05c8b9103f213b428a8519029e04ac0d6cff71e063fb47fa91ab1fdd04ae92587750ee643743c8841f1e3241148238433025501be00589430492092c11d805710f63124401808b21da02bc1f481ad034e0cb403780b919ae32541ccc03d0a6a4b8465e432d8ece449c2f185e5040e252205cc1ad065a0c04605851508fd002e00580b9053e2a0205cc00b04ea09cc401915b073201fc01e80b9146e211459f8a7f0ab22f34793815d1e212cfe31290be908b00f429a8ba519723c9a05cccc301710e6603f800b04ea09cc422438b8b8a342205cd1110c4a175c2f186210a822cb2005c05721da106c1f680af10060e6400580b90476092c124890d167e323c1c58a7f181a050478885491e0d050620181410d1130366068f170a923c82606c15d24a90e2e12c8c851b6a22ac33a897d13520a9c1b08c0d07160cda647c259031e00f45a08fa718ee31d47d88ef10a9206e47a787c3186e14ac6da8fba968300f429a8b411f812cfe02b839921da100c01e8bb9167d2d0665a87c2967f3ee478c803d02ba2d0205cc00b00ae0e64876841b07d60f7c20180af100601fc03d80f9002a02e412c82ad055217141c281c7213604d438e8b3f1e32323c61c8ef0967f2cfc6428c8f81a629ea38ec6750e392cfe7dc8c391f623ecc8d58b3e9873492c3b98fc318723ef205cc057073243b420d8403007a02e46478f190126075c37d84f70ee6492c7864c8f8172015c8768403007a05745dc803d1683025c59cc6fb075b1dcc64740b98016015c1cc90ed08360fac1ef803d100602e477b8eff1de23bec97484ed09de13d477c8efd1e0102e6005805700fe43b420d83df007a200c07b80b9012e055c59f8b391fba0eb47aa4b3f9f563d3c1d6c675075a4baa59cc14f0a6a099c1568b3f0b8a25841b28b41168a169c59c4efd8cd214a21d6c4670e3902e637d8773078e14d47d2400b80ae0e64876841b08061684401853f1e7608ec486800b156229f48788a7e801702e477e8faf1fce3f341d6800b0af93bf601e8efc875b0eb47d74f3b80ae0e642d088031e760964863c2ad05520ecc2e34f3ba1da106c201803d01723efc77ec15d012e1bec3b98bb92496404a05ccf3b1dfa02e47a350bf8a9e4442331c66325312ac6558903ea17b4aac824509b8a36119c0bb92eb067e052a069c4fd01a541d627f9094a04f058479b45e18bc244ba5c8c29d04022e44939432d8c5e302c1964f3f98ea05846544e698e061e342114dada2be052a46ec35701d10866029857c83b7076c2d0803d1b5a086473480910df21e3c46e4e69a0ea05747344c7980a6450210cc2191b5a076c83a8c791346168484b8991043131e64d185a10e6e492c4c8901a91bb486c82447378ee61e4490d421983b6168484d803d1cfa352c755923b0486492c4da8f270eee1de400587370dea4b2c10c47df83221f7c93b4883807a050404841db9b5a076c46e924b0ef21c0429a8f270b42220c63c905123ee3efa63cc14f1f7e054c79f46c9887a1b2246ec5a11b5a076c01e8faf11ba024435c86f9085a1e3c8098ced248e406c27685010d92409a46ec5a103b63ebc6d68883029e05840a98f3f2035220e44192711b3d220e6c78faf209200f463c41db9b5a16840bd83b1217a011c09181f9031e076c44188dd1e4e1ae429a8f2b885a24a47b14883807a16840ed83b102f6048c0fc818f20e613b40ad8f2b076205ec091888303f13cae7959247229e1e3c3a6924b2011076e0919073076213b4883901b212e076c92550bd9b5a426e2d08d9f0b4249c47f9429193121dd486e870f086630dc05d8291031e4a2406a5089878e0f142c6c52b085a1632155c40508410a1e15582eb050d15ce1fe859918be15cc26250758b423c7a4cec2671b390a1e17482868fdf0c4c02687ef014e08844ce4dc99856370c27a8dc8a0e705ec1d8820282231c6c088507184ce4992834c3f5098d40462048edc933b03c41bd90be92af10544ab4573829e2672220c675180622ac62f8573088215027a9c15b1ea13cfe85e8f7291bb12240ad91d30d721bdc21690b711ba039279ccfbb09f63f0a0edc1db248d3cae38287030e9a1e341e284a5248d39a62d08fbe827304e41e34e2f8cea))) (q (q (ReplayFast.packedGroup 6 0x38a45fc8bfb05b604aa05fc525017e200c7fa40bf8a4a3c0c1d58525017e27ac09888e300ba0ca4020804500ae25c4159856904ea0f7c04e82590e950ace124824b008a015c62482f505fe4a0c159829b22490ca68098f0f20423d8c2b2901a826302fc292800b1bda388c4f5800b1c4e104c02083ab1c5215a471085490b5102fe29283ab017e011409890131f523c2402083b71eba310c12c809d07be0ffc4248329201d0ede89481a5190104c6292813123723c0a13ac86d008a015c11d824b053602743c5852f11de1f0c2a48c9c826314941d58ff2817f14940058e230a4a002c6f680bf04ea09b42f286b90a4a002c02b80410d16106c641813100ee2f8c5f087dc826310242b4800b026216ac1db468b80821a2c70740bf801637bc02b85e521da106c292800b00821024912852f18861ddc3b982590dba1e4405f83b3055208ec2b085491c411ae620485690a4a002c01786b904da38842d5c5ab24491ae60058e0f00ae43b420d868b9c4e43ac96345e58756002c71c45258a4a011494085e48c27310461f83008bcb1794401904b0c26436c3b987910bca1494022805710061a2c8a58cd719b21944641885f05b51a2e30990db0ee61e442f28803083619467e092c720b1184e2f283ab1006416a2f2c525008a010c03790db0ede42dc2ba85e51092063c78c8c4304b2026404e83ff02e641144ad8f6c8bcb1494022804307be154e04e8259188501be1d5880300de09cc2a983990a7e41f42a48535155101be1d5805721da106c82480431f7e01bc82b45259006002c2928e3a8bc3436c3b987911c6e26442c6d27b1c6915d65e190da8a4b002c1cc8e328257386c0958e6088ff010c531447ba1b61dcc3c88e11258e38da220cbe717ca0c02199c3c107c20fcc2ce83330b350eae8f983ab0016387a1dbcbed17d60b6a1d5d1f3001638cc8f9800b100638ec1ccc04317490e2e29a92e085bb21b413a8be717ca44520d6c5e3040d04ae27b853500861b9c1e340bf883e02fc96385011cc902fe70e813f1c3101be27b92e880171684037800b017e3344669817b075502fe005806f025a02fc095414189de4ba2095c5a1007a3c7c82883b102c60d541488f72817f2644037400b80ae01bc62489eb0016200c05f8123119a092c124890d02560ec4133899102f605041aa88e503f20eac2f386511a2633d46308d071a2e19ec2a4815b160d04ae05f806f119a0924125812310060ec4133817b20e623940fc83ab09da31543b8878f0e9a492c64b40bf80ae01bc62489eb0016200c096879b017e0ec44c8814106aa00f48228f19208e41340b1829109e204ac7ae40bf80de04b440189eb0f36002c02b8c49076226440a08355017e0b7401e90531eea058c14840bf9006002c03789eb00ae312409683b10282264405f8f03007a3c747918f1b09e24ba205fc0bf249606b205fc03d0ee61e443b884ed0402063c05f8c37184d0b767888f4d05ba3d221aac1a718e10b761db924a8283171422040bf9ee23d5c5d08f76817304b428c893a80df02e403782750b42200c16e915b1f7e050485e8cd319a22ac43ee832d017e414419fc18921710b7605c85a10106200c7df8141217a3c7c847815d0101050601e904901261bec37c87730f1e492c8db90248173050412c80b900de09d4139800b00ae200c045833f008e04a48ad824b053e0a741c5839919860d54058818f181611ec66282dc88f741140b08259007a1e6c823844109e6451428d842d08f61e1c25b8598873301bc13a80b9067e011c094800b22b60a7c1c5829d007a015c4018399083602c40dd83ad01221ae437d86f9085a1dcc3c783d705ba492c8db8cb2875b054c0b08f6e87331e6c220851b01a6250a19fc057067e0e6478c9045190a106c058818f037645a21ccc33f00de09cc401800b0aa6050412c80b904ea023c02b83990836320c05881bb031a1f147938a170a561564503824b053e0a742f08599066e184a1ccc3990b8a0ecc22043998f3600f428d80d308422a7c3c78c0d0df2333c048433f801602e403782750732330c78c847f075a106c641848f0a0e0cfc41587dc875b1b5c1d6872088ff19d41fe847e873319d4005814104b201bc13a880307320a7c228833f0f1e1e6c2114451807a1be43a68091078e0f140a7858c873319d41fe8c0318be15cc295846321ce3c9a0a0c06f00ae0e6420d80b10376099c0a0845122b60a7c52b44d787fa43ca1ccc03d10061e6c1cc438b84ce0e2a23fd2eb08c61c72228c08f0f8a063450440b980de09d40058803017208ec125829f053a2d0463a8c7705b6110423f40b99f7201bc13a800b100602e48ad847f067e3eec79c8bad083e1e3c3a6924b22610cfe02b841b0162320c05c880301160ff4247833f0a0e4bb403b8451003213841fd85750d0d11fe7dc8bad0bc91106335907112fa1a2c367846f0d950e2e0c4844086ab0fa44c088050c1e15042f18525227a0c0219fc67507fa015c090846b14024bb496e414187fa123c33a85070a5102e6133838a80e7144c33486ce80df002c2d08057100643b41ef83eb08fe09640398141047601d47df90bd156201bc1969051087a062426380b90cda171c157432d99d6259a05cc43d0312131c1a7924080df168403780b91e1d0506039847f04b2200c863407388fe096402b80af031e) (ReplayFast.packedGroup 6 0x1c0c8a78cf685831dbc86d8ca8825702240c8840b05820b0c1eb8045102200b402580a70e061e34962812b18750f5e1eb8c3b230a2eaa1ebc191081601243be8bcb09fa055424485530e5a1ea40f284ad020a10b41eb477d8322102c73487fa8eef1c0c36bc78d22f51a2e68e868b0bca30fa345c40b0176438c0298cfe8ca3471c39042d798f6042417982f105ce0bd432882d70882304c64a803b215e32f22a9c703216e1f7a16bc65118f6042434582d70dae1d1c62986890df21e3c0c782bf0586053424d8553183a49ec6104553881606542a98d188e8f063c15f82c317ae2f6c0ca814d09362fd236bc6d70e411b9e8a78bea8daf1b5c345411385e20bd415f82c3028a457c08946d78d121be43c786d7183a259c60b46d78d121bdc381840b229e154c67b46b98cd60d8216bc10918f6194434582bf0586314c24a814d031e32f46098041229e1c1438186f90e9a1e3434483c5248e10b428082d717fd1a2e15f868b185a324c629468b85e60bc417382f50882304c6768cc88ca332dc63d8109057e0b0c13491f31776304c3458c530cca3324360917f0ca2342a345d11f230a30b48cd8cc885bb432c0c782dc8ca30afc161816d180a45fc0c78195029a126c61e461389fa00dc6048c25258a4964024878f020a1d3445983d685bb0afc1618c630ca23462084cc7b0d721a2c65b82dd0c2604243734613857e0b0c5f58c3519fa268c67b848f24ba1d1a084c05102122f648bc8ee0876f1e443ec410985e60bc417382f50b4245cc1968c3d0c2630ec1fe848f02110b7635c868b196e0afc16e8c9300061ddc5fa8ba717d6002c2028bfd114e2fe436b86db0efe2ffc3c883b68eef127c0018747179e33f43bb8c688e8f000c24f85a10efa0ff424786e7197a042624f840502121be43a687470f9e13b4210477d99fe2f44636877782a643a4084472185e60bc438ec2e705ea110216ec71d05ba2fc40018ba717d61b5c8b7896685bb1c7400182dd17960cb45e042dd85ba0cb465e42dd857e346468e82dd18c6054c40386f90f1e1c8436d885d1a491c7617982f105ce0bd42d084408d7332dc35c87fd00221c740958c2c8e9f101466589668e3b32dc00182f505ce03240998bbb02160f4c4fe468b996e1a2c38e47219a42002c67b471d85e20bd426581c70fea1ae665e800b19ad1a2e65b868b19921ae48a38c2c8d7332dc00186b917751b9e0018bba8daf2fac5fc800b24de2ff42a386cb84f210742b885c10b6d1ae665b868b1992101c8ca927b0f1e1d3415e8877085a22dc3778bea8d17000c15f82c3192612542af814d029e05d40c784f7080e1a2c35c8ba7021607943988793258d1ae601c87d68d172eac5ec80db100d19960ba855e8ca3126c0a6417782ee157a2f0c60125790b5616a832e8b5709ac960457d8176438a2afc4950225084e0c5867504d6084a207c1310773168471843358e5a079213dc0c1066a3e8a125c409215104c600585612366002c7dc406987721e32005c00b0bca01a2005c00b0496000c098857d065a00f45d28d8a8017092c034800302620f4c207827b0106002c2d0803d04b2157c06280810a56053c717455f9b1e11ee29a80c484f734b492580430a9214d497487770ede13b436e877b0abe277421e862904f50ca662186650002448c3e34131849604c216dc3eb098d092e8d982db00d201242d7824b20910b6e8d985e105b616ac23d919285b7168416d832920251796024812a85b7099c33a845105b517861948e228b570ca480742db8efa0be2034c06923660e6416d45a9a22613943ca91b680d301a41948f0880d3000c6cc8fb9021600cc0348fec87df19d422843ed87da141c22483ee8afb000c6974561800635c2292c5c50a49154e27e927c8a4b144c33483fd110246642cb449787fa1c7223dc6f70ef60be220fd11b092e198a1dbc501083d0eae6fa89951c9d0ca60a0813085bb06ec60d42db8006360a159c0c11f4509d624481550e9d092e02888c712d643920a0c0510af904c60018d98817f152412185310f024a2a034c051048601a4463406f834e02c41f5814c80db1e3c8db400b88122ee400091b0800702fc401800b00de000c0368ff482570994877406d817e002c03780031006335c66c80bf001601bc00183ab100601b412582db20b6436c3b987910ca2412a037c047119a05e44a2829b0131000e001800b00de0eac29f812b1fd901b68ad80be8007002c03783ab0a7e04ac05f88ff00ae200c204915b0476092c48681310836320c03682750002000c64a88ef189e32746558489229904c62b481311f4a3fc47f5852f258e15243c789d923f504c67d59005203214bc2a482b2825702fc02385750262331409541318086015c3c585528257436c3b785370ad202fc47f880322b6092c48682db208a411c87e90390a922762037c3ab00de3fca005c803001638ec05f83ab001604ac466823b026204ac05f88cd13220eac29f8803121a27ac005814105ba2f8c5f08e21182215242978b9685bb27ac00585e0828338a47308e5b00860502095c3ab017e002c8ad823b025604c67118e530a5e390c02192e0825702fc8ad824b0476002c095813117c62f847108e0f05b615242978e270567158496387890f2104c605f800b0262106c64182dc8263002c23d412b817e456c12583ab0016)) (q (ReplayFast.packedGroup 6 0xba4126491b809a00dc8ae43d788160f5a481c405110523be8a7870b0555239e3a6912c909b069c42648e58002270a46ac053114523268b7921a825f014409748bf87ea02a221dc0650eda1bc203fc43b2235016e03f807b00b644423c0c40104d64b0a32dc8d5240d194e31c8653241e216232bc2290f01174632b85d10cb522f61c281f1039522de1bb910a916722cc4ea89b109aa22fa459c8bd1382133c46447899206239c145891a8f0f1e245af878716c5228e865870b258d1e2633c87888b0b0ff42c2400b839e002a3d0c4fd17511ae619286b88abf05fc2af460581821e82165c60505951d1e2008746913b1714838400d836a0032440c06d190d21ee0378d0e90db1c0c390486580ae069c96e89ac90bf03040b6849b031e051a424c0530d021064011c5b90b6609b42a38022908b00f48b548338816201e7e784229007010c29a8138897b064456343138b8a19a462f8584820f0dec1898221020e12f23e7c42322ee427a317c40b215104be202812e882f09bc3e640ab882e02aa148c04105210d0e12f8342817b097c05e431b857a0c6c31747c38b620e44343478b84b6097c80d478996be1e243c3c6990f0d1e263488b608f0f1a7c5cf4781871e302a3bec52f0a6a38a23bbc4010dad09ee24e827a8b0b19a44f1417d8cd2228a084d10702fa04241a7858488a710642de85b70d02173a224c26b24710706284848f12ba1a0422481c108a51d9e28889208e8f09ac33592228e8b01144e8473f82b6201a390c191229d1ae636281cc85970c2406782ca81f703e407d80b08ca3235486b4613a1da0e3c058455382f237f2255c15b0121110620c886486bf144c88042bfa35e49ba10dc5a100dd04260be81250211084e02390d2821310f4073406f99a201bc109803d00da0d7c0a780910df21e3c37e90dd02f6099c15f82bd07620d8432581090d72086c8db921b1a4203fc309421b807a024437c878f0dfa43744d1821b09f631121afc2bf057a0ec4133835e8213099c084421397ca01b404ac17f1a9d01e633a83ae80df01bc668821300da01e404a8403174e2f849668bd6812b00f404a88c3182a276c607407980da100c03685f10bbe15042208c9917c22ed404a82450e7e307c419826d00f232b2220c2f305ce095429a844107a62caa220c2430ca1100e20090fa842701bc668821305e201b2109c21300da1c842208c310806268c60a8ce5118609640844441977609141098bbb250a32f2201c06d057e30c44d18ce50956315c0ab925f19bd0bc60bf9278842700dc0208baa80df33442a982f1002200bc023806f08821d9c10942f58ae20ff48dd42138aa62fa43a38be080df01b403785530be2177c2a0821319322fa46188c570a6a055c793421385e60b9c127821317c214d41208a3c842701b403789eb012a024c37c878f05ea2134109818f185231343a28cac85eb100c2114213842643b2178ccd10aa60bc417982e7049e0bd4220cc0f182a276c5eb42f580da015c4b842f199a2154c17982f105ce0bd4220803d0ecf025446147479fca276c5f5455380da238c20090fb197a154c6644723849e01da2a9c405059a1d342a9471d800600222afc2bf057a09942af46d782ce37f235cc2bf057a099c35c465184822efa309c06d057e0af413383b102120d841af8c1d0c9619ac0b48c23129e30222afc3b106bd084e13687cc82570afc16181a702d20512084c2bf057a19d40c1836680df0afc161806e812b184c65b406d82120a2409580950df21e3c3ec855f1a02025437c806c82ef090464a40958426194463d8109012a4a7436b815302ee31322afc57b0abe1c74347866b0b7e0afc15e8a6f14ca297c55c8375255d1c76084828905e20b9c15f82bd077a1c7433a8363029e33743288213012a1be43c7885d18f51c7663d82130dae1be43c7871d080a102c37e87310abe04246818cf7182e14041ce8161113a1fca38ec42522f6140469246d78426194436b81088dcf1d3490b46d7812a4a7479f455f8abe084e17982f104261c722afc65118f6042436b8095253a053c0a98f3f0abe313236bc10904da194437f86f90de61e3c14987d90482326a360c03d1e4e024c0a791f88ca3084c17982f105ce0bd432884408d1713f402091fd08660f548f246518212184e12d8c948aa726246164213842601144e88109051204ae0048c1318f632f420582bf0586014c211878d0e06432c05386d70255085e20291fc842704245dd8c9518f6085c66889d104260124664899518590b5e12292848257029c0c88c52821332dc0848c7b05ae04ac60942dd8f1e476c3c6412b83b617c42ef812b0aa6022434582dd008a184c02580530ece33fc64d85431a09184e2058703014e063c8658c53057e0b0c36042dd8d161c0c328812b0816184c5e5804d05ba1fea309c68b0816184c3738053009a2f02373c703057e0b0c05390cb0daf063c360c14d09363332309c12b0aa62ebc36086128d171e3432885530256102c345811302da1b5c373896718691b9e20591fc8daf347488e8c3a8d17318c4b38c5a8ca3154c095866518a5154e095840b057e2fe45ed87470aa6324c88e8bd88aa7102c5f887770dcd04ae205865102562fc41ebc5530583102c36b412b85e20bd409a81c30322102c345812b01760b0493b87230f2645ea160c1910582) (ReplayFast.packedGroup 6 0xd3c19c834d0696005c5588027023a0b4c6038239035a281457b8a1d141628545048a1f142618e41bb85fd0d264ae43ff867e835b0d3c1a58017156208b415e831d180e0b4c19c834d004e047411c81ac840f081c1154239870a302c27081c6835b0d3c1a580171562009c116825304720c641d483a5025206b211cc627144e2fdc68d815b18d508b61a7834b0b321b1c15e8339069a005c5588027023a0b4c6038477004e04a400b831d0632175c16841ad869e0d2c2cc8af106720d3400b82d3029249e418e90c5049e285a08ec2d303ee07bc1d3811d076a052412981ac804f005c558834f06960b4c1a68339004e07dc0f783a7076a05241298319035b18843138a2718d634a40c4c5f50bb9009e1a7834b069a0c7409980e10312009c11689d5002e2ac41a7834b047206b418c42398b321b1c1698c0708ed08b6116831d026603841a58189002e2ac41a782d3180e1664363823908ef0e140634239869e0d2c2388473002e166418c8af50bc62c12116c02706720d3c1a582d3063a04cc15980e103121e0400b8ab1180e0d3411683190c4e32246328bf31056054c57989e31a3508b61c28253040e17bc2268a27209d031e435851a804f005c18e8133004e0d3c1a58b61146208ac0638599070a0ea41c187f30b99031e1a7834b0b322bc400b831d0266038418c8b5f0c4e0f4c23b40278696005c1a78599074a0a9c18c8af10c4a276200bc31d069e0d2c06385990542170411680270022005c06f823914c60b4250bc9d5142e3dba013c34b063a0d3c063859915e20ec41168b611462009c09989fd13b30f4c59645db85fa3162013c22d05ee0bf418e82bd00b201ec09482f7063a0bf415e8059018e000c1a5834d218a36741a7859924f22bc415085c107620ecc116833905a211c422f85d90bb615343438239004e295a329d0271ded031e116834f069628c46038599069a0ce418e8af1018e43146ce89d901be03643298a891443017c27346538b320bdc5af857b13aa250c5038a451472290c51d8a35144217e434e8377026e194a4eccd9d24f2166417b8b5f05a604cc0f783b50292285c51489d593aa2762514cd651f363df41228a4514861a7451d4a178bba17d450b924c818f43141a7834b0b320c7417b80c70b7e04b41de4a17942e056c0ac8dfa942f397c0ab8f448beb17d450b813714261a7450e4a1794e61a7453545f594521a7451745dd943629c409b8a2c8ba3284c34e8a1a818f0d2c1a682f7063a0bf415e8059069e16645788b5f045a28c4603857b067204b41de844f0d1e04a450b90ed15222d8c27382d10bba17d4063813516de275453485d1156a2af42ad8a4494d31fdc3f887e706b229a48588abf148e2c1c5494a6994e228d45838a6896df28745058a1f06f2194a5b1c0711659285e094831d069e0d2c2cc834d045a0bdc5af8af1025a367493c833916c6005450b924f13aa1f1471a4b6382520d3c1a58599063a0bdc1a6822d16be2bc4096844f1b3a0bf415e805924f20ce403d82d108be176c2a68a57004e0a0c11c4a579512285c1298a2714ae27545414b6187ce0fe42cf44e785ee0bf42734a839fb239640a98f9894630f841f9859e89cf022c8e590ec84a7301c518825309cd08b61a7834b0b3208b45b0807515e22a0c9228a7c96c30d3c1a58af50b312d7e0fb86c707792bd6153825095d72bfc57584a315e92d061f383e1044d2be61fc83f3044d0cc61bb833095ab4ad43fb4ad389a60dfc952488f863a093a446c88d111e00b252bcad314ae2bf2569caf915a6155c56a4af98ab6157457c4b3f87d24a523f9c7f300c12ce650785f9143502be02b80ae96571e7c2fd4b07862a48fa582c55116592bde5098a0509a6287a06ec0dd0bf529be5378ae2953710042cb42db87be0b6a54aca95094a129c5c24a95970212a45c649e5a12a360485249d5829e27944ea4a3187be0f8c2734a27952a2a6c51884cd144d2a6e26784d315352bce0f78385038d08ce1c1823306312a260f78a8895e31b141074ae7826235d2568d2bf029607bc5688a8895b30f94834411789aa045a54acaa7152a1354514442b87f60f042154ad187d63162563cb0924222b5a562c59d18be46a2544c385151102d605a8060885710ac32485f28b1f163c29d4ab18c460e1c18c4a918706189411a83189513285c0e14a758006076a537cad10aba2b9a531c5db0a991ee65b787b914fd295e582855915b1285e6d6814493fb08c44fe4a018952129c4cf49fd846e08aa4f2c4a9094e2a224f1c9e313ca2bc426a8af693cb134c2678af293c72b1c56284cd159d09ce02f8273015d27664ea8a130946283a4eaca1d15221294552422b81be4b62113c22b044d27063ec916f249126c60ad8902935b34ac4c4433583221f8419a496b8b620a024b2c15f2241239647288a292af02143818733014e120490148c9832a255a463c0531192231a4aec55900cd008e02984110045253e20581910583029c38182c09293011404e494588161dbc3b987030ef61e448a79249099e1082113c2270059190e3218684831306246ce464587fa123c334917113ca1312148c08b083a435210ec159052108561f2919e81fb0e841c981c50396191407e814a800f087400382149287250c7fe82451b15250e12082431b5124ee2ec90fe8f0306143c0492185ee))))) (q (q (q (ReplayFast.packedGroup 6 0xc7412983df07ce0f8c271904f144e2ac40ea82270559094e1a786150d7218841a582bd158a14fa119c387073d08b611682bd069e0d2c00b86150c421ae411580e101b211841188125069a130c06f831d070608cc044808d07ce206c44888b515062b14459893b0d5e0e7a116c22b01c21184116825301920d341a78a05141e28745088a1301ea133c2ff828e84a70d3c1a6822b01c22752119c3830466472a118c3c107c22b142a1422d857a0ce41a6822b01b2037c310831d00e30e1418c8a8900be0e1423081250c42027c0388af303aa106c27083f109cd08ae00b831d225507561c386af077906e63e285e31c1237dc0a88e16802f431400b4145899e04dc1bb80f5033e1c9c39287a30eb2111c2e98330818f1a74528404f82aa12f2013c385070e0ea40634017828a013c01380df01b208ac00b834b069a0ce41a7831d057a02640ea822d0372027c1fb8a85141a16040aa8e0a845b0d340a2834f142a2a2c2548aae83ab08b401380df06960d3404c8145009e08ac00b834f03aa2b8c5b284a916e508b61a68145069e07dc4ea41d59c3614dc70741b997f614dc5f14145809e0bdc53e409fa57e0acc54481b907d60fc4510405b9cb614dc712402788ee14bc02d834d06960c7411681330bb6009c11581451bee385c027809f06720d3c0ea8a7b08b608c41298afd15fe2bec3638e5f0d222ba4558844f049229ba129c1d514f6054454b8e090292473424e89111cb213545434231962e2b2458c81511c122c540a491cd0d8e12744888e5f0d222c6a0eaca2b03aa285202dc253069a0d2c18e822d0266176c013822b028a013c00b805b04623902129c34b1cce11da0a2c34d06960d3c1fb831d045a04cc23b804f069a0d3c0a2838500b60b4c2c085f504a50b4e027834f1509016e1a68339063a016c001801515110516027831d045a04cc1a6834b0bb611dc115834f05a605141448a850b02193c2f785f596be2e0c2548afa8bdf0ea470e8dfb02be28520a2c31d009e08ac23b822d0266027c16981450b02193c2f783a9074a40da2f7c34d06960c7411681330bb608ac2f78df116be10cc5c145ef869a0d2c2ed83b31c7905161a6834b0bb60d3c2f782d10bae0e940a245ef9c2637c4219815f15dd05161a6834b0bb60ce415e805b0fba00540a28a6f0bc7178c38b8dea8bc7057c0aa8de8845b0d341a781f713aa08b22eed10f04ba387a116c3b108ee009c116804f0696292a23bc027002e11dc0fb834d069e275482844778456013c013801706960d3418e813308ee176e022809889b71b1c2e744779c36396c6fc843302be2b82116d02f04ba3fba115c04f002e0d2c1a6834f045a07dc11583f7141a05846748fbe87ef296c50484a91499016e15e83a505a2175c3ee805a8457013c11542f78696013c525834f150a160417b422d809e0d2c525834d069e275411642d584623ff2116c22d009e0ce41a78a7b150a0bdc2c08aad151629b434e85f70c724af43fb87f10fce0d6416a923e85ef009c00b9050845b0d3c1a6804f08e62754115c34b1496009c00b905104c208b204fc31d0c1a08aa027c475069a0d3c23889d5009d01c617e8ad1047209ca027c04f076201c41a5834d0132117c2388027002e027c094800303b6396c6ef8df71c9e0b6e205911c813f08b41d8831d026603641a5834d01320e94013801706720d3c15e82db15620c6404f8d1f04c22fca16dc09905fa2b4411c847705b638d211cca89038e106c2ed422d804e3fba027c45f08e2009c1a6834f13aa013c558822d03de0e9c26d8a271a360c62116c34f06720d2c238845f069a27540278ab1013e0fdc013801700e20264118409f949e296c5248a51047208b452e87f1099a2caa027c34f069a11c44ea83f708be009c00b834b06720c7417b804f00e20ef404c868f0462294c5278a5b1492293430f84290bfa0adc31c852d0e31013e17b834f069a11c44ea83f708be009c00b834b06720c740f783b5025a049404f84770f1634d472d804f1c8911de5278a5b149229645048a4d14a2288c31c869d16ee4acc95d409f813e0b441ef83e30bb2138c1cf8a2713ca4062215c7e70ec62c1c929825116490fde2388027069a0d3c4ea902e80e30c7406f807102650c1e20587ce85b7098482842d3869a0d3c4ea4253952a2baa11cc69d0d262d32118c78b1cb60974712422d94b6292452c85f72579004e16780d901be0d2c19c834f057a18945488319046208b411c864910fe27f43c4801284730fe4947422d87ee0fc4016411d870a22f400183bc804f009c08e81f7002e0c74116860d08e2144c11c8003238e076c3be8a7c84730ef42e782f7049e2de2116c027063a08ae09482d0817b02f488741ad844e0c641d2824e804f04740fb8017063a0af423884730a2606b4013834f069a04740fb846705b60c742388133067211cc28382bd01b2116c2898307035a0e941678ad904560bf45968b7913fa2cc41f083f1085508ae18c8625165906b60d683a5054e42b43dc41ad92420ef208ec34d069e431426140278b9e2de200bc34b069a0d3c16980171b3a0ff423384c4802f0d341a58027023a08b400b81ac823b01149604017857a0c741a78339069a0d2c00b8ab1004e04741698c070b32052c0a4801d070a302c27081cb00060ef487685bf050106b611682bd063a) (q (ReplayFast.packedGroup 6 0x1dcc0a2929321b6326a0c4c09f19ad05de018848a823b00c408e8092828b0ca460b411d91a2237a070c2bd0586084a06cc09f198601bc2bd85c8813f031c6688133013e157c06f409f813e2eec04f8cb705ce0bcc12a82450be2177c29e80e0813f047406f8145023a036443d85f105e615442ef82e719c2170c0e6853d194214c404f414580da01149408cb6813f2aa45298aad0546156c04f411d818e0472099c06d1985047643d85f10bbe14ec0bb828905ce0bcc12780e18a5e28f206fcbe50436330a06cc57b0b8201bc67040c78af601bc66140b58aae211a04fca43147e155c51e40718f921092030c6ff00c2139421691030b15005e26f839302020e7c2f5844c80270dec078854480170474009800b00e20d2c1a68339069e0c7415e80170266037c07080d90132031c1d983a513aa051404f8319016a08e470481891cbd05163118c891a4e341c2808aa3154a1a4455340b5857a0c741a78339069a01c4005811d002e004c09980df01b203844ea809f016a0eb47dd40b5869a0ce41a780b5101620340d640c786960d34009831d002e04cc06f809901c2032408e800b00e20ce41a789d50456293452d8a4914b2031c2fc92bd0fee10ac22f8a4a802f005c18e81252255031e52d80c714b102d605a85d114390476009800b069a0ce41a7831d09860384099846b08aa07bc0e78a6714f229ec5128145141902d64ea8a0f140e287459c8a1b14164af49518b0680c300f43ab83ca804f0efc1f084c50885004e00b831d025244aa005c253063a005c0fb8013023a08dc4d4834b06720d3c62f82b3069e0d341a581f708ce0c7400b8013023a08dc1268c5f100a26a406c80df0f0213b41ca8105057a01841f28b41004e146c5588319077a42b422d81290b6613ac0c781c3001602d45f3400b8016322205ac19918fe079c39786f923262ef2030c34f069a0d2c0fb8467063a005c009811d046e093462f88051352036406f878109da0e54082859d237e009c1fc856707e6148c57c83bd0252081c18c829d016a01840c781d5033231fc14082710017348c0058cf885032edc0058c5c84e3079c397872d0df2247c8c98c2f178d07565f98bdd17be2fb43a78bee833307545f9819917b907560ea83ad191108de1538323077904762388017046e047430a85410a42156c53f42538a7e005a11bc471146d08c63488a46823b04740388a42823b005c30a88fb046e08c408e801308ce01c400b8339069e094c5478a6115662af453885ff044212a431c8375221a1d743b0873d0ff209c432c85a30b4e15ec55f838712761a1a129c28b14c1093656c88a4846f0c7400981f7044e01c455b4231869a11c4506411d86960d3408e8a08844f0e0c15083bc823b0d2c1a7811d08e22d0a08ec11d00e20d2c52c411d86960ce45248227069628cc31c82b70c3217fc254834b062a04741bb83310eb61d843fc92bd0d2208c4558845b043e1bb407a8471167908c61a5847116890476233834b069e04741188a5c823b004c1a5831d023a288a118c6390d2208c45bb4227802607dc233807106960ce41a7831d16462d2459d83150c7209345a58691046e089c19890b1162205540ad8159070a387478085e50779089e113875a849b119c19c834b16760adc0388b490c32004c18e8ab108b6047410f8b4716220ddc19880f50dd108de233833906962cec0388b490bee0d3c95e82318fee089e3f38226823b0e1c0fb84dd023a0e7c579827b026508b695487e2833305540ad8bde8027066400986c708ce0d3c11684a908e22d9a116c6c708e22dea113c31508e218ac2fc85f716d1066635a86c707520ecc3478071069a0ce41a7831d057a089c5848b0b161a17dc31c81990fc608b456d85bb0b4e2c0c856825315ad08b61a683b30d8e01c45848a9124222b5c114888e83330de430c82b706b21e7c11b90b10bf619f456d81350996168c57982811596087c114819915ae0c542a2422788e22b72009c6c7069a0ce40098adf00261b1c347846700e20d341a782270ec21fe45848aed161617e495e42278026089c3638071069a0d3c5858639046e2b6c5488ac680271a3c116824d051e17fc0098639257a1fdc3f887e706b21e7c19886b50d8e1a3c03882ad163a08c45ce42ad8d1e094a11bc375065d004e11682270d6a1b1c1d483b300e2005c19c831d055a189418c8237002644aa156cb5716b10a3e3638339069e2d6c363868f051e0d643cf82ad069e1ad43638b9e855b0d3c31d8331216217ec09a84cb15e62c7a147c24d045a1a3c038834f0fc62c1c2388b7e84a70c54315424d8d8e119c1a78b8b0d8e119c19c8b55045a1b1c233807117121a3c18a85f715aa4af2116c2270d8e119c1168b36844f089c1d9801706960d3418e89a901be03642898253049a2d04050822a845b0ce41a7822c84a7176c1154231a16217ec09a84cb15e508b635a868f08e21434593822d026a04dc5798b0e845b2cd4858863b0ec21fe45bb8b32844f0c74113912b002d089e28980d901be0ecc1a5831d045a04a412688171032089a116c3b3069604a44a18a3280e311cc038422b9c6a40bc12d8fee80e308ac070834d069e275403841d582c23d4a038c2bd0c4208ac06c834d01be0ce418e8071045a0af41a7834b002e185431086b90456038406c8461046204941a684c301be) (ReplayFast.packedGroup 6 0xf841e083bf0cc64baa082c18d075a0964906842d020a111c81b89db1ecd04160c6904308aa096491686fb039200f400c802922e6495c77781050631079612c920c831b063412c92d6831b11540a983ad04b248b437e873108b611840c683f107c2007c1f480b1101a20c40c7835d06ae0d441a284bf10962084414882509da17fc18285e103ca1fdc1b58854831b0e2c03c818c88c30e2c03c849f031b0634406445b803200a418c8259245a410c01e86fb0392041492b81291b450eb68218259245a1bec3b983ad24963ab21d6c45504b248b437b8703007a42bc8a7818f1eee0fc41d6445580f2096491686fb0ee6492c7d9444784ce000c2d08dd0886f156c423442b871638f2213c3e1003202721fbc559130d0f9e0c8824e87170e2c81b83e10032099404e438b90860a241c585ce85fb189417d82fd0c461f521d9c3e1003202741a8809a871700644e842bf806e1cdc1e38559057d0cce33184c68537104401e87be84370fcc1f083e9110e086a03cc079206e0064940829b1c5a0ccc925429ba09a01e481b8019003e00f414d8c6f12e2000c11d838b081600f490d92f50f1a14d43bd900d252640a21c5cedf1d9e0e2c756429b80f240dc00f87fd03b631bc1f483f30b820f0400c801f12e21c5414d43339c9a01e481b801f0ede1dec1998de700061ff469c82f91cd50cce199904c86230fcc1f0826706210cce72683f107d2251411c8e64853716dc14d8332870310cc90a40798032007c03c8c6f0702006400f897100c6073c03a846f08ae118c4048847106a20c495b831701e6245a03cc07918de0f841d98e57079705fc6fe43b38512210c2e783b31fca410a1d9c3e10032450c716407998de210c14485cf0032007c4b8904d003200a400f802b106e20b44ed80751012403401e8083003200a420287bf010210b40a784a5019a01e40728f44875f090c32d40ef81e60c5c077862a875b00a40a3834502990ea6382874d07950e9601b9220873f120c278926a827f101c09f438589fe1eba1bfce5f1c1a055470e43279a5a16846c74065864e0192170c4cd0f3e442495282e124390de6067827086eb0c84153844e869f1a4431b8b76866f17dc34e862a865f1aec0cc43298a32083a189c60b03310aa677680391c11067e09b819e84e30c24956423589523bb20e9c0d1019a216a0dbc5b3046a16e20abc5270aa20f04016414581f22bca05ec145017a38e20a2c0bd0bb902de37d8773036d01c627d80710afd024e2778483080e09e420e809309b2063c05b804b07a245bc93d40938f6609c2032c2290289017e20581d28073017c0ab82a91ac601940ae8f51029e0ca41fe86751746359c01c83b104ce0da49198313065e083c1d08d6d066e35aa01cc0390652024c6b143298b4235a218dc51722010aa6032815d02ae3d4401c821b06363dec1548f930652097c29786ff0df613943b9858b15320f2a154c21b02ae05747a88065063619d4487842d05510ca67bd926d1f25086e10d831b82ba055c7a8899100c9086e10d92d102ae0c6c7b940db81b64a7210dc31b02ae00e47c0871d04350c761da87668637055c0ae8f5100ca00e404942c784820e2a154c31d2419017e02f81571ed90a866538673086e198a032c16302ae3dba02fc15700be058c7b7405f80be05740ab8f5100720194049cba30cea14541d7842d241a1efc2038f7f04b63d82032c15d02ae3d4428a805f02ae00e40ae8f510012053c03280931f02086e40f8e84812700e40ab825f1d1a1cdc43b80cd060d019600480930df20a844578e8c80bf05740ab8f510072053c02f825901261bec0e485151046041403280511ed5017e10d805f0cda0b1c0ed83b10b8e028c14482790ffa0aa4025823b101e101c19442c780c60f4c540405f8762319c10d82c703b609e43fe87f50552017c11d831b250a3172163c5a11f4210243e8890e84370ff4133867517460c4c19782c7043646da19bc51509ea19ec5c98b950d3e2d72197c5c1237d0b1e7cf8c4b08a2101c16343299ed23dc48b28e8286471a7425185e0863b3dec12d8f5c86332374072431185e6167217bc03725e90bce330867110fd0b9e241864f1c050b4e0c58d9c8593100487c419f86ee21640cf87290ebd0b0e1b791c485830cdc1b142ad88160b02150c40b11d50a3e13492c0851700048c342818936051a138c79324f5098620c876f117e08e212ac6f90cb9094e060816d0092239a127d14f0e161f62126c245250d08e63b7877323da1e4427682aa846f096c7d2421b88a21e3a109c5090c89081e295898c83cf15c42e088aa83bb13ec2134133894e034409941d5897212d20c4c6a3031106b60ee80cd0d3e471417088f683330c940e64189862207843b4923e828b0e3c6e7411581e6045208bc4d506fe045c95287a5100104ce2ff82c90e9216543ce87f9086a174c32a40df831649e206cc40b08123792063c13301be157c65b409f83e202c2037cc95018e334404f806f04ba32da04fc0c7013e0754661409f992a01bc43d826117c901be04f80d903120514001819910f6099c2a783d3217606640378cf2833315ec06c81450006062404f85c7033206b40eac55f00d906b62b485a121ee2e9a0ccc0d9028a000c0cc4145828a330a0ccc18901b217145e2887310f505160c4806f0a5e444c3e387cb0ef6))) (q (q (ReplayFast.packedGroup 6 0x3d42013c017033e0fc41f0802708ca07d4263808100b617b4287891081030444427405b874e07d4014846503ee0fc40f88147064a188400f845902060c0410f886f104a083c014801901ca0fc40a3805b1162216c4428927026e033411a405b856e00a400c80e507c2026c1f881470102032c04b84a910c622ec4cd830901e209c41bb805a812f0aa409b881081030adc449887d10a222541bb830901e20de402dc61f2181009e0cf8097003200a4040805b06a20d2c07583510762006401385ab0b9d009e1a8819f004e00a419d83f10296025c1d8802b0032007c2e7857b056602c444288891126180431c84a30cb222343fb847506d60de442840b184b2129c15480b1023a032c0f783ad026e251a08ecf311bee211479b40b188ea032c78d409787e20f840c184c480b7067c1d8842702de28c400f83e9023a053c0f981ed069a05ec05880bd11f223c447e8857115a180407881e511ea033c251805b007a025c37b877b246239e49248f3083cb0efc3058442823b04440cf83b102de28c408e820f06cd04762138029017a242c20f81e481030ec40408427120a0fcc1f0859d017902060cf83f107c20d441a584c50102009c1928199023a1824450845513be28042978f42802f005c414419f802e20a403c88470d3a04440158019003e00a441b80790d3a088c0a781cf07e200a40f881f7028e20444278809033e0794412419f81e20e1c42182b70c720ddc198819f0eb6132c91b81bf166216c441f82251039088e15981f5101907961c3886e8223044442581e500f1044633c807907e20f8400c83e90052088c165847508de11a443a845d13a6083c4d584bf137e138449e80e9099a03cc06783090f823d043d384ff02210b2e4c9822382de01e43498223138a05bc2378982844718dc03c86930c3617f4165847508de11a4434845d041e267c4d98223125d0b2e03c8693059625fc2328976859718dc03c86930c3625fc2fe8473041e1164430892312f6088e214820b856a14d4296921f0595005e03c8395002e19e434a844705ae11bc4c94017909601e4350845b002e088c19984370f861764105849c8447005c22d846502de11dc237833f132e11643e185d90c6a191c239820b11b625dc4c1886112f6251c4c3830d044617fc079861f08520adc1b6851c86df083c49b401788b611b400b836f07ee11bc4cb43f7a47a11bc0b7898b11b6260c2d683f686df11bc4cb84610bb2082a00bc0790d420f041998915002e0dbc4d9861f0916083c1058715125e182c4e482b5060a267c112897f08ea21a4079896c891701e421b849d066511b622d80790d4211b41998437122a2304245849d893a05bc4e2449d91c209ec2ac89c889170dbc03c86a10782083c1058715125e182c4e482b5060a267c30e822512fe11d44348b6d01e2430223bc46f131511b622d846788de20b2230c393259d116e03c869f108d074e1df86170885032e0e989270196218a22ac9a701a224da223c33312e625bc349896281d74ac4075443793e21a844e643838706233a1a2c3f10052052c1a2814685af0b5c34f869913f510ae311863f00de21fa20fd2e507410eb645880d111750e2e4d780d112810e0e1c189d70d32273a1c1c6a30d3627da013c3f10c16009a040c079003200a407180eb03ee11b4040437f87e60fa41a3c3831a19074609b81d11ea10d1626e83a084f70f0413d42eb831a20fa0aec3c105d60c842a8815c813f007c1f4809e867f0f042aa4333866627ec34d89d286671a8434a89d68633118c4d342d793ee1a544fa427b8b5a153212fc6230c7e21fa113c9070aae23f210dc3f307d20dd419082270b79079634888468327263c4c98691132d063621b881482df0f04304854082bb27b44f4855b11d104761f983e104ae07343048596820b263c2ad8986810327344f8869d13d901e603c838b010234e4821918f1cad02060b790370102173c03c89db00de00f48218105023a28c46c982f305ae345a08ec03d0a560f1c3bc86f51172368a040c07902de40dc01e9043020a0fcc1f080810b36167429583c70ef21bd445c8bd517a60bca040c07902de40dc0ae90431ba20914040811c82df06340b7898a831b05bc03c815d20860f040c685c10a9a261c2a490a3231e374a0c6d0a1231e37420b7c07907a505762d0842a80f301e4821408184be417203cc0790716413403683f107c20f041df802902ba387464880811fbe0cfc3318f011206053c10d86e3098d0206826838b00f2057470e80831922101403689a31e0205bc7a8815b01010576826840500f20e2c036810507e60f840ae8c01031a397c0f284fd12ce37ec3c7878d02de219c38f874d0e0638341bf87df0912379c257871d0c96167c29590d91c590636826838b02ba1014014833f1bf60b341c58041180201e403683e1078200a438f874d078a10b420f818d1cca064c706415d8052057419f904d065a0574041840500f201b4693816f1f36054c040415da09a0cb401e8083080a01e403683f107c20f041df87bf010210b40a7815d1e8a311c199416f803200a4094816f04f627bc43f42b38056006400f8029106d079670e82171cad04161c581051cae39347f28e2c820b0fc41f08029020a07942168347020a079421682b32086096442288f285670fc400c8029056605bc1a080ea831b) (ReplayFast.packedGroup 6 0x108c14587be804f45f47b040259ad237146be83d71a95007e15f9284803333bc711401782e616aa005c82d002e11bc238800b0032007c307883c803f0404421802500f2002c1e0801f0d32163c4f0401f908601bc005825f004e279a00cc3c10032007c1e980770e2a02d441f40279086002c1e0858e804b005c00586bd1085005e00b88290056006400f8029106e0094005809f0d4601ea012c079001619b4005801907c2009404e835d01350096421807500f2009c00586b70d4e025c00583490056006400f8029106e211c4278825004a208406e9262812f0d6c0054075802e025c41480751071025e0058607013e20e2013c00b012e199c04b8017004e078c101888100160fc41f4825f1072213c067802510563232067c3c1077e197a04bc83900f2005c013820303c6002c00c802902021a8c08180e500f61a6c00b80971102002c12f8105115226bc1c580ce820b0fcc1f083c1077e0fa415e825f0be6221c0dc88a8820701e40058611013d040600b8828819f129477c40978c42188c1c14027804e01bc4214027805600a400c801f106e025c04f8079002e20a440681e100160fc41e083bf07d2197c12f86211056213c4238373004a06246468831024a074c013409f802e20a4005869b108610ac4274097802e20a400586670c0e01e403ac6a3108d009e00c83bf005219042214017802e002c013810300ea210a03dc607108d01d6005863f0c4608ec1e083bf00de16b42f9883f0c0e0632013c84f1086002c1e080270c1e163a013c02700ea20e42338847002e157441e407580f2002c34b8105108d009e00586bf108500960678156802f205400b884300160a9c35f85cc802f205400583c1004a01bc38a86bf1212086c03c8847004e005c12f4027909e2cfc34b8677013e20e2012c815004a0dfc013832100160fcc1e0801f07d21aac8de83bd231a19dc080402787e60f041f482a7053a040200bc00b0c1e175c48482a707821c5403783b306a60bcc05e82271201002e00b88151086005c6378019003e01dc03d847108ea009c00586cd04f60baa005c0170032007c637807700f6117c090847508e2212c013868f10861acc0058075035a025c1f883e909c20c5431587e30fca0d643da8117026624ac0cf8940822f0fc41f484e11366275c08b88c1028a04d4858834f12a2050c44c413382660c8c0e8894d067a22520e8d1092576067c46589591152050c0a241ad802e006400f8c6f00ee01ec2358830819f132c26680cf1069025e04b884682af134c408402587e60064012801f07d200a40db81570b65025e00b8096823b35f46e28dcb228e356a08ad02d04de3ac200bc0171085040638a85b6802f005c42540cf877e040422640758c0217dc49c4017802e1a3c0158019003e00a40e88679022a20b403a81cf0a321b34234845d106e20c441a84cd0946067c3db850280eb20b403a811503a219e400b83f107c200ac00c801f07d200a406786cd106e078c234845d097e20c441a84e1094613347ec40cf83a204544148373105a01d440483d300c6005c34781e507e60f84361845708c6211c41a88310bee4adc0d680ef0fc6203406480cf0f3e20845b883571352168c2cf85c8822b20b400b86c70d8a0c840e886370d1e0f0438a806f0056006400f802907a601d4031883f108e20dc4048317066e1f8c3f5879f222e04740f68811103a195c41a84cd022a17ec0ef8825067a20320f6c5a706f9074600b81ed002e074442786b103c601d441641e38056006400f802903c501d603a83d283a3074442780170d5a18cc4238829058620720e8c1e507d2007c876822903a2213a0f1c829106e078c40441ed8d66213a0f2c1e51096005c42183e10032007c1f485c5053e0a8c876809d0a7e20f40ed877c83cb079404b884683cb212c00b88430c520f042e1854d05d503a624880e883a30e444b5419f8d260b820c9c183063505be13582d282bb099c48c4137807a0f1a08ec69315a504460248cc0820b181c1974103870e0a1200bc64b002d03f61ea848481e700dc92d40eb88222122074c5eb07d9032e0af868a8163073c207408188260f3a013c84b002f01e404080170056006400f8029108e1a7441b4017816211c4088884f002e032c01380b106ea006400f8302819702c400b80270222007c4f980e9019624dc19c834d12aa22841a2847110e20744462923d09ba1ff407e40cb8162032c23888708197032c0588079022227cc22b89bb01d2188c14480c7002e0c442fb8619078203cc07587430e9244243ce8463134e10a406787c1086a132c32682330416176429d89de81d70de418c40e9802e044404089f3070e009c0ae83bc8197020442340b19316020400b802700f202c41ba81928163020405888db04f60412058c081032601e2040c4670102262c23a846901020dbc04089cd0c02269c43884a306f2033c3a4879d08ba494c4dd4081802e009c088807907e20f8400c83e90052020416280b113ae2a1c23a846910f2117425f89af01d2033c27084a31df213e47a040b186ea025e4168019003e11d41814081802e0c94013816f0222032c04b8081022202c2065c3750163083c4a04097841e234a040c017004e01e41f883e10056006400f8029089e0a94518809d106e208441e8819069a08342c0895f098a13fc80d405b833a)) (q (ReplayFast.packedGroup 6 0x4f46cd91f304c1077e02981de827b10141c0813c83a70ec410e413d800a05e4202821123e6074a002c179080a0014151813d07023b9a151cfe51ff904f609e83dd043a13ec1da9036827b05e478a4005827a001214ec8071dc507067f28f02827b0bc40044005880a00140e082a3053a04f44038e80827b04b4287817905e204f473e4077880a01da151c8071a7d070620281c10546201c7af42a382f210141c08ee4853f10cc3df41f9900e35720e0c1c103f204b4287829f027b04f461b429f82f2101417881d3900e3c3a0e0c4050382201c6c541c18382101410881d3084508460bc8d54800b001410882f11db508460bc82111d1626b4736421182f21014108829d900e3a9a108c4ef07ba01de4038e70800b00147b88005038205e403b812d079610047a390a507ba30dc276813d831e112a03bcdcb1b9a370c6ac83dd0e8e30aa002c1c1027a01dc002840104c104f64a281791ede26247724005928a014c03b819d1342084424688ef0e0a1c1c38f877f0992492430e851f053a37f40a78799027a001415d80bb0c7a0f141e386030f090a766e28dc70e8e37220bcc8ff02f10a4602988a323623ffc049900085173f946c142818ede262204dca7d013628da130cfe5203505e60bc81f99fca3fba0bcc17904c21e042028807046505e62f2878104c210140bc802122f61e3c3a6924b01b905e60bc855302460f7c1f2840503f213b40fd818f1cd2453a0fcc53f00a646c4202842111de1e340c781fb03f2136c0548827155509862f282810516087c2028021052245ec37780091a96098402988a31b950a468c78009003e351a140c5e505160a448c7828085230a2c8c7817907a61014211878f13821d342228d9f0a5e0f0c216812501ce11e4194847c85170a2c8c78d9a8517100c010840522f61e3c3a6924b0dde360a142c0091a850a060048d4084e31064138427b8ace075200fc01f1b3509c624c857900a9098627e8d4b11de085c0c78025232e356a12fc0370db1070e17f82fb038620ba085c18f1bfe214c6f64075893e01d427b80510112042c049825f0de23b848648f2884bf010c3a68877078e05be216852b02dd042e004810b1cf908de436876e825f0114224410b80860144770810b0de204bc3a684f710ee3b6c2168cda82331a5455d4075806a014403a82ab0f2204640e4895d0db101fe337807e846b3d940988e8081bb014c4a782171eae037478141ef8a6e07ba119c71d1d3d08a638e8e80844f09940b985da841b014c27e821711de228c1eb818f0419089638e8eb684471c74755421f8a5e086e29f83d314f908367878f63232e4082105c61d0c3e0f32103c419241220aa0fbc10b1191007e01b801e83df259c0218cf0824f10041348754823300dc02884050f1e1e343c8874d0ef6072443b83c723ae48bc770853919c501ae08c8301024e01aa0f6d01d1ffa070475341d5810e459a010c0211f6d002e00581d48287002c14841178016252a049c00b05e901ee00591ba80ab002c1fd402d801600b2010c02104fa07da010c14303ee01ec0f681f7026607dc03d80210006099c02a85c108f6024a07dc7a11fbd024e01e81f11d2101560fb807b0042000c01e890301f6024c29a924b073233c43b78fdd1d3649ec381815b1fc6453c7a8849b00a903ee01e8405018a1efc2958207113a231c74e8e97235639ba049cfb1118e3a42010c143022e17040108d3d03de492c6b740218b8215c44558d791346354401e86cb04f210742a385b90cf2024c6bd86db24fe2ecc7a882ab004212aa03dcfbf028603ec0fb820b00f604ce33a813304b22112099c4510f1e1f6203dc03d080a04cc3df89031f8e10b40a7807b02c61fb477a420b841635ca0f6ca751af9045e0a1811703da35fa105c03d0265081e7ee84331dfd07de07d8e1083e714d497a41f18ae210143ec92f50f1a06b62958981015103ee07d83ff195e06b20efd0b5134103ee7db81ad008a077c2d780fb04ca17942ed809d02e60f7c1f18f5103e601dc0f88ef283e7102c7ed911d1df107c64c482391f7901a603491b683bf3ed40ef87450359070620581c083df09844a28d7a83db231c69e41e584de47020f1c4051b81078602192f483bf3efc6c08fa483a71224043878f0f1a1c7c3a8877b123a256c26483770c7a147c44d856e83a310cc25641cb885a04a408840fb81f63a4a03bc19d00ed071e4a98932838339a43f440fb828615840e040b38016069420e914b00ae01144cc80b301120bd40e382ed01f61c8a0e0c1ad008a274400441b980860b1a0d6c1431ae1067e1329238831b1064247850723d9062601a83ae830f1c4c96441718ee60eda0abc3f907ca07020a2c48f2339050e8c78fb6826b144c081408181021e12099c23722d504868bb927a822f000c5738d7e820b0ae415d86d4820719a41fe857304b214a436083f5040d04060c3919b092a039207cc0091d7d03960608049153a051c30281cb01f2134206ec0c102da3fb407280dd193e3fba072c18f032a0a047f840dd89fa23ba067cfa5007a46443448fef1e0610f47d292511eae00f48c88fef0d123c0c05a85a11fe502d61fe867502e1027e24a92da80df101403787d8813714bc90940978482364203dc3711ea101e61da86d280ef13bc4774075880a0aac037d16f07a100ae01b83068053) (ReplayFast.packedGroup 6 0x14202884505aa0a5c03a89a3065a363c4d8829b1e1e3cac010413394ea363a087c13304fa415201cc47b0072364423d8039028a40744d18f11080a00f48b6802112061efc0ad842d021d051623d8039080a0a5c0999024821f24a47b2409f807607ca040c03b139500e62d188c7236e46cc8d8878f00021be4048803900421a248c881530732020409e8131046a34fc64f8e70810346dc3c786f92362000401c8021232210145dc800504560e6420288c7052e04cc03a4039a36e1e3c37c91b1000202443c6877b13ba10145dc91b3118e00141cc8039010204f4144861f0e9a231c04184050b420f141e38147085210c425284a10a5a003c8c0856d04c61cec3a94097812e3ff2040d1b30516101446391b3236200045dc8399052e01d400791b70f1e1d341e3852d0a661e343bd89dd078a10a40028039039e187c37c80910b46020c096822b1346129425091810ada175438d810f13fe280c28c85cc807346dc3c786f901222ee43a6878d0b4614540a28297093e187c0a78083078a0f1c21685330a5a051c00784d7013e050c01c8080828f088c19341458a2a02440a78259052e0f141e38075085a14ac10a89bc82873aa40018d8c827b3a9c0018d8a81eb099c8f7409b8e061fba04bc9a31e0a0cb4010803d080a240c8c787bf02b6361421689291eb101f628a8a7a80eb0024755407180fa40da00ac18f1269001e12d803b09f6017a002c005238e001a002c007000a06940388007000a05e40448097002a017401082b9231e0a8a00ac07500e2005415f4075800e00140d28071002a001c0028175092a0ffc0bc8405012e15ec08b81431d423afc6a18e7502fa01d481b8e9509ea145421084c1050a1e3a04bc01500e20a740bc8405223a077a038c007000a069404b8007000a05d424a83ff01360944038817d0b9901c61e98007000a05d40bc8405165e01c40b8854916ea48544b0842d04d6367206ec515092d025e0038005034a001c002849507fe025c0a1809a812f00548c782b680e3091404b4015800e00140ba8495049e063c0a38015229101be4c48f1e803f14d453e40079fca3fbc0038fe5000a05e4202801f00de088c3bb802122f61e3c3a68989038101be00f857b0465007e0028179080a007c02e802122f6085c3778d52803f463c69f4007800a001c010801f00de098420080dd01ea47cc0388399231e371a07ac0a31fca07b206ecfe5000e008400f806f000a406c06e90190802045a037c40522f61e3c3a680532362492c202917b0f1e1d3402988a3000a05e41068401131201ba06ec00711aa0082038c053114646c480c8117203901be7888f0f022e3c3200fc007004205e420288a7003e078c88e8f0a803f07bc202911d02f203746a94007800a059c0038d4f054e098429f801f0a6a29f411383d2803f05e409e8f0e800f463c0fc814500a646c40bc8405000e360488e8f10800f014c0a2806f0a8e4704136824f031e1f643c6857b000a059c003801f0dae0f7c1f280a90b7a173c35986b103fd001e029806f0a96270430f87d90f2a1bcc3c787352382093c1bd80f5039e101411c825d048214c414c800700e20c141d182b50ec908e6202911d02f23c0a0fcc1450552078c00281791e0a36144c489ad0dae3ffc1ef83e3047105168c79055000a1ddc1454005800a05140bc8405223a078c7714005a31e00140fc91f3028a3dca0fcc1451abd001600281f9028a0a447c08d6103f200140a2802101123d641528e8501660a82152c8d51efe024c150c3991f050a4647181811ac2353c6b4421f8af6087a142c42d0dcd08462bb82a0828b08440a2840522390846152814483bf002473a4145800a0a1414882bb042202ec0a882bd00063adc39081df0e0e1c0c3bf878d2526492442e905b20ae41742228144857b0aec8c78d9e8423084415dc2bb052247cc14281cf07ce0af41618131231e3682161d18f23e60f9c6a683991a7d0af613491f3000a0ffc0448127012625e4295918f1a22352215dc29123e60a140e7800502f20aec15e82c302623c82161cd3b236639fa15ec26923e60ffc0448127012625e469d8e7b0a56097a15dc3e705090a4614281f905220f9c14e4291850a07e415d800502f2022415c81f9000a0a14044804105220af47f4839920690afe75083991d850af60e780890166024c7508ebf0a6a1b62148c721052236dc38242b99e0a010c1cc85351e5a1b6415c42bb83f2463c6ca42b981263ca2151cd8500820e6429a8daf0db2024c6d54285800a00848e3800511c607e4151918f05e20a12151c00511c607e46ca81891fd10a760048ec082e309140b841f9880a07e488e82b9080a07e4211878d0e0600841448179053a1c84151409b8a7e0a241e98251013507e68c782bb080a07e415e88071ec50af6022844900090aee00282bb05120af4004812f05150af67f28e9e85770ae41f380208573001447183d3051209443a0800511c60a2a15bcfe51a7d0ace27e8020855705fc2d541718482354a002c00502f210140b880411386001420292f5231e14d46c5874520350016002802102f210148bd82170f1e1bbc3a6924b1dc6354c1eb80451ce2274438e42a983c63ff2002c005054f101488e82a582f2078c78142a38af6002473a8d811ce108460bc8f1e82e3201c785413d82e22622002d18f000a)))) (q (q (q (ReplayFast.packedGroup 6 0x142025c01513b6369200fc01f007609e400a89b50152012c81e81bb0d19007e00f803b802a365a00fc12100961ff200bc0ff002a04dc0a480ff002a04dc0a9813d002a00ec4b485350ef21dcc79387010f22056c00f81dd1f0e005c7c64153827a00540a48015007625a429a87731e4e1e440b081dd0042054c9388ec90fa63b3a0a9cdb30fa636e209ec015027a05266d892711d8d04f601d8126826f376c9668d308267067427791828243048486b40ff802a03fc7f5412f84aa47da07fc745002a03fc7188057083a43b413687cd000640aa023c72f0e5a1c7c3819200805b011c01641279a5625a208bc50109ee423207fc015207200547f5801510663aba07ec9a31e2d037649287ad03a1033e021853519e204fa05cc03d0a6a25a44ed8f270ee641840b1815b0f223c947bc927b02ca418a059cddb10663882054c5351e4e40ec0ad8f6a811b00547184077880e102c7644075825a479a00bc5bf0cd60c7200ac0170b8215c445580148067104402980fc802f0054099801700ea00140198eb111c602ca00bc005205a0ff403a808d022e04cc03b8045002d01de02980051c463944021853501ba385486587050e9a0f242168076811b0ff4002857101520944087808d102601ea046c08d015301d40978032811b00148238053000a02344d0870703923fb400290c91b3102360028f6c80b7065402d4075819e01d2035c25907dd019e1ce84ff03d1008e02282aa802b00540ba401f895646447a84015803e019c05c80ff00d60f4c093803d0b8200140bd8ae5002a056c6b183af1eb900562e0817b15ca099c2b880c102ca06a400a876f24ea04dc25284a90a562dac5bd8981027a008a00ac7030152453c1f5801480d703fc05c8067011a031c00f81270b82001413392f302f603d4124826d04ee244c382874d249649d4652842d00d5049e2e0857104ce052438180a9229e0fac20c8981031e14ac44b8f27024e3d4a0a4c0050dee1dbc8fb924b1f5103fe07f83d300ce1704540412780a6001486587211f2103fe05c80670b82007c0298571000a47cc07f8e151c46492c3b787030152453c1f58419031e394449a89a11c0d03fe00291f30b8215c407f876f2496388a07fc053000a1c0c05490cb0832394205cc0b900ce170400f80ff024e1c14489826d01e9049e00286f90e9a47640a940ff8b82099c2b880051346194c8e88f27035a1bda05cc067003e02e407f80950b8215c400281491312049c3bc841902ba1bd46bb90ab1f51057689b91471b79052678481891aad03fe13385c10ae200146fa80410866049c1ef8419100a0574728864b073e395a05cc5c100a615c400291f31bea01044c48433024e1dbc3ba83eb08321c0c3bd90dd1ca2244c8a792490992120c65d89a1099e09b40c785471c2a381c8f285b50172053c1d0814881fb06440e34075800a40b2033c005011a40b200fc57b003e0234002807502e2019c13385c101fe001407e853524963c9c3bc81610dea42ac6bb40fd807a003c1338005194636247d4816123ee3c9c37b86fb0a561dec0e48773113a166407e90170c960e120b8c00500063ac203ac0051d7a3fec29a924b1e4e1de40ad81610dea3dec7e290ab00ea369a0a9d24b1e1102360468145819e00ca099c0050289033e0028152811b00148228171019e01140468171080215c4002826b0f02005c2d591bf029e192c78c8005024e04cc20c82de811b05c404680cf800a033c0c48d9882eb00148224171800a15ec0a9801e82d7096c7f6415393b63fb2046c08d008a00143c082ab190902360468045080215c4044841900aa1204002826b0f0216ac2cf814f0c9641140998f18811b10040228591013900b604680c1005904f635491bc824f02a4140401f803e0014758401f803e049a028c25107a628da00fc051003e04f4019414587a6043c4db413d88020014135894907a60944590810f821e3662099c43323d2262200fc01f027a05142f2813280cf3a9429a8066828b0144093c005209101460018005024e34cc02886511c4504f600f813d1d6e007c3c0801f1bb204f6004825900661004024809c821f09141218ffa80670014719401f84b200cc002801f1da209646ec91f3080225e42958067800a3514752805100cd007e0028003021e14fc1e9801f202504ce0028ddc821f000c00280ff024e34cc1d58e14819f00147f64033800a00cc0674067848600dc8ab83c68067018c028800507a600cc03182511ff6090c51b4033848a411478c80332266019a067ceb11c66033c38e8dbe819f096420089491b31025e28a812d02d607ea03bc3fd13f100e62998431078500167f28039000a387a03ac1a723d500e68c7847b080a00e403a884504b200f414b81330b8201dc196802103e2025a062c51922e9025e12c80ff1d3d01de03a803908f6101414b81330b8200f44228259021e07c409e4075821e00e423d8075108a025c202803d0f7e10b406289030fb21e3c37c8145051601dc06741458fb21e343bd87950f6200148da84c9051a155c11584fb09521a9203bc0050456268c8e98077083a21347ab407780ee24a47404075807201d4087847b108a09640a2414782520ed40bd85190405051601e8405120603143df852b085a051480f89a3065a056c78980211ece24a46c941458b7e499203ac10f08f6) (ReplayFast.packedGroup 6 0x140b289eb1f123b2c0ad840b05ba108a017d2d10046048c288817b076a07f40da800d000a03840b280511c0a00bc04384891262392a017c511076a235c4f584190d02054c01d401f9d96102c06d400da09a057400680230a1e04b44f584cb039e018c141904d20960ed408a8b51169e2b04282830f0f76473c3b590b2801b008c28789eb0832081c00f904d19861a04822800d02ae00ea00fc0230a1e081c20c89eb0186413434083b5003e1d9c316864b1986054c01d80fb005e1a0c0a78481036237740758e428363476444586fc82a70fd40a9889e81f700ec07d802f0dd5030e78c80230186143c1038419025a27ac8268681076a05ec37580e100a206d444f803a80a30b3c02840738912120c7c34023804a008c039414388164042039c0730286064e002904280e700940398142817302e47fc40738cd614641da86d30c6218b400586cf071a04b4039879b028e06c40a78169110600146f98e451c8e159470241038a32040a0a1c025028640dc840800b214606e480b4143825a002c0a1807387fa14640c983b50306124c3de8072828714640a38143076a19ac36986cf0c5a06dc7278e07043a37d20dbc12d001608040c791ad0bd617a4221854d208a06dc7978c371f0906de4d18f3d0a922e1c5c784a31731050e0a38519025a002c1da81690cd6050c367862d0c620e340d8c2d106c506b68368199800a4192012c02502fb40b40bcc005205505760bf807480c30f7c1f58192806b018491640258012039c75b817701ce009401a8d9e804b026c012817701ce057482e802109ee0c2a0aed05d080e238c06dc0051c9200f406d87be823b0014403900881db00140768e488223002405bc0051d5d00a605b926c804b039c828800901ce026c0bb815d005200946a5923b074900962778179032a460c5408aa1025e0474012847108c6044469b4179806a35f2014c0e7044a057404d817701ce00840ca8005080e33b48a383d70052392479981cb1f11057604d817709de039c0ae417781ce41220bac005207505c620388e482c7001481f415d800a2a8428c909082871b444c2839303f9046e0028f1681eb001471840798a2e060c1da8079137247c203cc5170cda01e204dc09b208d039e297839a81b710b48f840d182da030447340cf8a261b22057c0051c9502a60b99278813f001471f4007800e411c003809b800a40f200dc1431ffd001e003809f015d001e00d80a9013e001c33d868f001640e455d809b02ee3662054c09f015240b2057c2f11c6502a6003801b000619ec347800b01ea4a9c1e98b7c813f006c27a80070d1e002c04f86430656026c0548413006e001497a852b1536166412c81d71c6102a60028d96813f046c00d409b8bce4a9c0d880ae80370234049400785e2001c75880070136006c7f684171c65006e00d80072059026e00380938016412a003c2f1000d0236005805f800a4102003c05f000e37844198e26800f006c003805f001602348188eb50812002c1378ff104b64a7406d86ff0de60a54350867505062d4a046d02310663b72038c0051c41001e00d800b00be01c42048ff1000e3afc6f08ed509f6036a003d0311c6e001c8274071a0ee408c73190a7000e3b7202fc0cf1d3e006c038840709ea002c04684250f1a1c0c86680011c3e13d433d84070d1e1f5c02f814f04b20d9455d408d800a3fe2038c00b019e0014805401b80e20ff433a818304ce317c00d40718d1e002c038832b0762024c1d8826700e2002c0b84071801601c404681bf015101c6038800b02ba083c04f809b157229941898351025a039c5468a1909520344069cf0b1e6e3f94798409f841e16644be8609039a0664174836117620da2038c0d3001609440ba808d037e027c0388a1912862ae40b184a9151905d6128800b02ba05d404d8ab902c629045468351128612a450c41758b3218240cc809a81a7002c13383b10b3225f434287870c12034a0b8c4b7050e095a0b1cab915761a443498ab708ca2a820b0d043000a41320aec5e70d0a0ba42ec81cc813f07d404f41538a1a458a019c155006505262048bb880ef101403b407f87fa01fa09fc031087504f602190d0826f002c2294121801626f208cc037250d03fe0108fca81a7066406940fb868e00ea00bc01701f603fc83a8fd281ff13e42788fd081f714043d084f51fb1034e95082b0813f027c55040a9956e2aec3488ab8813f2aec3498ab8802f005c826409b94ee046455c409394ee2adc34c8aba811b2ae455b869f14ed01c652282311485014621f80e6807706dc13f85b8805f0e4c1c785b8803f1a0428886d0802f034c07d400b8016005a00ac53501b9002e005801f002a15c41358db50a5648e401787470112024c1788021022e04e200fc015003e3faa01ac0370499007e0058747002a00d484388030a02007a01ac01f1f9e13a200fc2f10041002e0058017802a40e2005c015003e03fc6c38e210062005c2b883d303ce3fe4128824525362cbc46c8ea30b7e024c20e900d200e13d409f84070fae2ca43c78bc9029e002c3a682592111007e07f803b011a007c00b81e700a203fc128803500e20ebc4ed8ebe80e3024c1098813047e01c2028c08b0126276c818404b8f1a026c9434017802e00547f5401f880e027a00bc017002a40ea00bc08d002e03fc00f804b0486)) (q (ReplayFast.packedGroup 6 0x18600c803713863ada015c02b1d71015e21080570f1d00f60b3918a80570014015803d00c2032c73b4061881200dc14f8e6e807b00f41348401005600dc204800500920b24147814f1d2613f48bd878f0e9a0f1c2958e8700af219c244871103a900f61258eb68057102401b802b053e0e64738402b880601840b282591d6e11fc0348e80802700d4007804d007a00ac00980571fc604cc93d8f510f1e1e443a681c91312020c77f4057809a032c1eb92c511463e7c3c7879104a63d22009c04d00ae004c06588a31e3a0f5c1648f70802746dc3c7874d0025015e317840b1cd2015a041c049090d00ae0078035007a0014317802b0106024c04fc02101963cd2049c005059200841eb8f8a81073f9c06583d722fe3d2c42f8fa08057003c01a803d0c5e00140158083011f032c78b4083881600dc14f8ef2805700145e1806f0592004c1eb8f6a802701342058e69023200ac3cb8c7d0ff648ac123823d002501be7df83d722fe063c8cb8f7280971cdc037403d8c5e00f420187371312012a01ac0351db20e64753403583123fba007c00f01ea168401a4081815642a2007c00f018e03d40148081025e0082040c081000a00dc0d9908b024e402a040c409232a008400291b70f1e1be439f8f6b197e0072014d053000a0e64802400f801e02048298eb919aa102c73487fb031e062467689a31f6232c4788802901e6049481491d1029e24fa040c00f015d004e00980f1030d003e0028081006e102407a808303b6003c8db8399179a14b42998bc90f1e1efc37c874d23a23fbc8ca842f09421d442b682630e720c7c3c182d905c63064964802a810f0e646eb4081818e02042d080051c8a392c5f680b100d2008400e8e048103168406c90a880ef001472585751c4101d61ff808900f609c428385770dc64682030c0490b05015e7df92d520ad012e9668f02807b4b347f9401d8762069c1aa8273023e312400e81a8806b0014018c00b207d00a6018840b09f60774930927d0095008e17c916f0ee1007e02189a4801b02ec020848902aa037449280ad03b24412003c03500ea04b400f803d001600340038029246a051c1aa8022807b1c7401a403b880a482a01ac01f006a001c014800d02ba027a01ac0070052003400f803523e210b401e808f241a1efc05e840b00160afa01ac00d003e001405c401f801a40b200cc4070285003600c8183000e00a4471801f001a00d200fc66d076a47c403081830a2e015c004884d0c26080c2c290c509260b02006c0290a2e003400f807707ea161200fc00501da0d0c00f4035806a38ca006c16b0076002c457800c80ef00f4040825902422e8c295807725e902060028081007a230c7514075800e060c03a8028807302ec04380d70276082405286de8033024c00380290186002400589eb003200e461980c91c8a39740dc8e24819301d40a788828073033c0038029018627ac004800b003200e406a80c913121dcc3c8927b1c4e06e472340c99be606e46f640398a3204b44f580630192233411d890d01aa00e4723872b1c4100e601c81b91c4d00e634784ef24f61e3c3ca878d0e9a1b743bd854913ba00e456180ef0ac50356731872b1c55030e00c81750186006406780d50016036400283811be5035606780c3003200146f98ddb05b63922067c0190186001407e40c3800e051c01440b38086375a049c00702ba00a2028c53702790066003802902ba0062014c5cf0016173200cc0290016006472a8e430372388a00cc0290016001c2e6851900a2001c0b5800b245a1bec3b98093018602cc06180f7003206e479740b3a45a1bfc37986f713d6002c3cd8083119a219411d890d241a02cc14940c3a0f206e480740b385be1ccc2d28a9f14aa128c2c98ab48127492c80a40519c6600a4005803b80763a940619014807700ec76981b91d8900ee20b80b2805338cc01e8029001b276c8094007807605e4028800d000e00ec82f805113d6002c837811518f23af201dc05100160034003809313d600141418a5f00763aba049c051001a001c04989eb1d61024e0288093125a40e2061c92d200502ce4ed90148157102c2038de080a3039c0bb800d00a21c7447180ab1d96088c76b840509f6172a055c40b023901460bb8051033205dc028809f02ee210438e80051d7502462028d1480a301440b1817680a34b4407a8176806b0014059401f8a5e00d2006c01f0326003200fc15d003d00ee1379040804700148308f791e4a0ed410e401f801a064c00680050076007c005802313d63aec71f9067007a2f34461852b04b2499201dc00d01ea0034002801f0016008c4f58051023600ec4d182131d8d00ee0968511007606ac2c34051804605940068511003e002c4f5803b000a3b347438213236e3b1c8ff878e8077102c90d878f0f1a1be4381803b03ca02ac000818f0122053c1da86ea807700147c5810323a6421200fc01f02f20032017c4890176256c48e84b101aa035c45b83090eb60c7c8e4401f801a008c017803b000a27ac848801f210500be017800d0076001479989a31c9100ee011800d005e27ac00292d11be60b6c6ed402f805e00340cc802f0046003400289eb1c7e210475d402f801a064c0068005005e00ec06790828077001496880cf1c8900be011800d000a00bc72481230a2205ec1da81fd031e) (ReplayFast.packedGroup 6 0x2241ff807a8117246c04540d9923605f206bc2511479034638690ce80cf055413a87ab00cd016624d8527026e08bc25d8389029900b602c802c805f23fc017403f8322034201cc03f007101d63328074803b04ac00e405b80b6024a06ac5a1016503460ca80728003000408740cf80023952065c00119e503260008fd6818b000466140c38002385205ec0011c0d02e60008dbe816f000480940b5800241f2059c001209102c6000909c815f000485040ab80023f52052c001212d027e0009094812b0004728409380023f4a048c0011b79023e0008f18811b000484c408b800241aa043c0011fa1020e0008cc481030004775407f80023db203ec0011d1101e60008f9280ef00047ca407380023e42038c0011f1d01be0008f9680db00046b1406b80023e12034c0011ef501960008d9880c700048224061800240e202ec0011f71015e0008eb080ab0004825404b800241fa021c0011c8500ee0009078806b000482f4031800233d2017c0011b7500ae0008d76804f00047fd40238002405a010c0011f51006e0008fec8033000480740178002388a00ac0011da500167198001802a00140188000802b0e6400c400f8776008a000c005207e168401580350002101c00a800f0e3a005c27b81711a2a3a7a00bc017001d00062978015001e1c74000804b003603e46c08ea88037006c27e840b1a2a3fc2000c00f0e3a005400d80071d6a102c40f911d084600040218f0d0f1a040438180268037003c0038fc91b023eb200ac061001e1c7400a8021005e1794203801b09de345477881711ce100be0078045033d008602092250ee61e4496380208037101c7858ef909ee345200ac52f00c2003c14480450e3a067c13282270bca012c04c803b131210cc0a780410ede1dd43b990b70e1e43743c8801b005e00541ea8d14805f003c03184fd005e3d4200dc00f00c6006c9628fac80973b5402a901880773c3402a8e7a806b003c015871d0efa00d401d8e1f21b61dcc3c8858c807702ac0f08e26806b1df4007871d005602ac01a805725ea012c05940358efa003c38e802b0156042400292f50082010c783402b80ba00ac0048035001e001c15980210a5e00ec0028d81019604e40388ea31e0e0004034885f055900ee01d800f000e0acc177405d81ea017403080210566019486d87730f224b14007800301223aba032c52f001e089c2f2806900ca08a4006c433001901a61eb80051eb501960028f0680c3003c02fc045250101760078003005600d629780051d8e0154802402b805603d400480b70dc2102c02f402b806a1064015806d091e003c00180f5011201141ff81a511fe01ec04e81c30ace096402e840b00f615dc2b382710a5e1b8c88d864b0b1213943ca842280bf001488e8f1680bb003c001874b008239ca025c40b25ea108c00080410086012c3c640579c1e375402ac04325ed012e38180a722fa042a01ac00f00ee01141ff809d04b2017c29785a88057003c4c880068053001c7da4017800e0082007c0051b2e00dc007824d002e003c1448110802f00146cb808d0052005c01b840905ee05bc3df4017801e00a4015800500161e0401a8017210900d68db879103921e040108005011e40149348f308063002c820402b85e200a60028e31001e023400280370292096c7f54023a312031446b82af00ca07fa009c04902da43e404c83e301c9003e0bc800f238e004a00cc0051fd5004e009800f006e031c00c800b006a008c002879b0052045c210878f0df21d341e283c7085a14ac07a91d1029e2672014c00b0f3600142e281351c8e2fb412f852b0a49008e01a800b00421e6c011800500560f4c0149093211613d403e402980161e6c0184023801602bc01a8021009638dc71880290045012e2e28078806b0ff4005808b091e106c02a80350426141c03f80e91056271a01ac0050016392c1cc8e20805313d471e401982c600141dc4013801e471c0078013003200a2018d1b70f1e01ac5e4401983b6002c00c8bc9084609641f7878e805717140814029802600a40408de30016021c6f24029802600a40268e3711463842014c013001e00a41fe804d015600dc28a84230f7e1e342168703234638dc4d08e00805338e40408013801e00dc07a81db0016084c009802900563a6c76f850110ba2e6c0d1878f1cfe10b437c80b524a23a3a015c3fd091e46dc3c785070ed900a61fe800b091e142c3b6878f236e3ae2009c1db07fa123c205804d1cd21fec0098507027e00841e981d914f5004e20581db07fa123c285876d0599003e002821f0062087c002800f0052004c01080cb02c616bc0248f168027031c0078013043e00a4015805d0f3600140398163080209a42018d4f029e40f4002803709de4884628852b00ae3ba2015c0290366008406580050bca3c5a00bc005013d004e0098017001648ec10d4017802e004c007862f0056002c025402b809a002c024802b006a01a41eb92c5114601847ce4069809201347f0813324f63d44030c78f01a21e4201ac00b00dd00ae0249280802f004c7598005001618bc8414013806a003c009802b0032018400b809501061e3c3a689891ce5005e1348401006e012420182c9051e053c041878f00d21d342e283c7002e14ac02b8e82810749ec8bd8e9880d310043c7874d078e14ac2cd827b1d05))) (q (q (ReplayFast.packedGroup 5 0xa402280372432091481940179c22004c71b92d50e0a1d348728e388027002c00b800f01460014014802500560244017819500260714036818502aa2812012c00f0b46028c018805b038a00e405880ab00f206b40528415091a055427987e1008e0cd40c287a903d2035c0278cfb0dca0c3c1cb80af004a1b0c3588431159a2b3c116862a807301740518031038a016c0078063030a01fc0aa852f0a7e2b22018c0b3001e05b409480490182038c162817d003609741208050805317940074017801e23fc002400f801602cc04785a1002e003c01480390a1e00c4021891b006a00f40e9806a807b0ec401e4031a26e10640184039a26e0172014c039009a00a4021404d80c6143c20c848f23da446201cc419009a446438190b70072123c283818d105603fc02183d900ea01aa01cc05f010d00c64c4876f0ef64924222841104161de437a87750e1e00dc0268085020a42dc3818433099647b48a78913245e481c03789570902066c0cb8221021a02ec0ac856b00720b941028974805300c40658029007501be8a78913213e041c9034045a1864b52007c5a1011e026c00b891b00e6011400b80c702fa43943ba90dd00c610cc03d82e7011202f4037817f001d02260b4800502c2003e13285c30a32003a03dc19d186d01ce022801700e6024c4ca809e80e701cc00b40458b42005c48d804480e700dc0fb805c80bf068489d4045800a471c0be40298a1e0ffc0c0821100f5005e032808f002e02cc01f907b25a200a201fc0a303b5005e00b803f0166023c003805d00c2014c208804500c615f4219815f00fe126c29789250ede1dd438190dd229e12cc0c7844102c101160298063013610cc4b2403f8166023c002800700ba017c297804107fe062c02280610cda0d7c2898495098600fc21683a9229d017e1ff80890832123c283807b19b609c44158577018a1b8a022c06102fa014c04d819521961c14384874d02c21cc467381eb019a454400d4017802e0014059808f0a7e01cc2978045044e099402f8099013a053c1f18063012a03fc006806a812b24943b7877b24921114663809480e714bc02280850146089c132805f038a016c04c8b13029e025c49280ad07b61dbc039840d00d5025e0438019013e01c40d7924a812b018c02e89250eea4374219800d096601ba00bc0b3011e010414480c70a7e14bc41d80170832123c283882b000a01141ff807b013a09c42b3857704b21b8c88d864b21e9005e29780a3002e238c0d281c500b628aa00bc01700860254208805324961dbc38190cb014e2684061818f012e02f206bc19519cd000629f800101ad016e01f805a80f7) (ReplayFast.packedGroup 4 0x5c041801d00aa005c09880608003037c3a2806505e21e04054800b0002023400380c88003003c0008019028200ea003c08f000e005c005871d132a0192003c04b226a0054032871d13461d1406740018026005c0478001003e10cc000849f000e1c7400587450042033a00fc43900c90006000808100ee002c38e8065226a01aa009c07f003e168c00980648043010424491d10fb6437c37d81d901a1007e21c808e8003000403e401580020052009c01300aa007c00d40138026005a00fc1b900c1005e00080568027000c0be4007800e01c40a880d2801f003c01040018002015400d821900c1003e0a080fe800f057c0aa80808003002c0038001016623b49688026800f00fc000c001002e001c00580b301b20192000c00b0026005c00280b301b200040078079016a02dc01180aa801f14fc000800f0dc201740c28049004a018c297807f00c2064403381550b46007c01986810b762c02012c069006a009c011c2372495000600780a3004602e42978000804703040b68113009204a40719197037a126c060816d0296012420c91df068202841f2805905fa00b200fc0530822064439090e300ce1c1401187350e9a14dc12e801e802f00a400240138016004c00b8025001e17947df891b1f69009600b8013005200940459056804b)) (q (ReplayFast.packedGroup 2 0x5f4001c00300160012001c05500c2005c00180650282006a002c0b30b42003c00280110166471c00d85e5000e14dc02e807f00c600340474011801e02cc00d8061000a005c00980550ffa00449404013802e000c05f8064801f00040024007802e001c00787fd02e60994946400f800a001c00580d4800f) (ReplayFast.packedGroup 0 0x61000a000c00081448007005c0018008800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26963 : (runProg 6 (evenMask 217) (s26963,get4 s26963 0) p26963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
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
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h56 h72 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R Z7510 u82 82),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),(R (R Z4745 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1941 101),Z6100,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2953 57),(R (R Z6919 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z193 u72 72),Z4130,(R (R Z7775 u99 99) u104 104),(R Z193 u72 72)⟩,⟨(R Z1196 u85 85),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2276,Z6301,Z2276,Z2276⟩,⟨Z3245,(R Z7054 u82 82),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z557 91),Z4352,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z5182,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2455,(R Z6594 u99 99),Z2455,Z2455⟩,⟨Z3380,Z7201,Z3380,Z3380⟩⟩,⟨⟨Z712,(R Z4566 u36 36),Z712,Z712⟩,⟨(R u91 Z1580 91),Z5796,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2771,Z6792,Z2771,Z2771⟩,⟨Z3649,Z7340,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4000 u8 8) u72 72),(R Z7558 u82 82),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),(R (R Z4768 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6150,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6950 u82 82) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z298,(R Z4176 u56 56),(R Z7816 u104 104),Z298⟩,⟨Z1236,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1236,Z1236⟩,⟨Z2336,(R (R Z6370 u82 82) u104 104),Z2336,Z2336⟩,⟨Z3280,(R Z7083 u82 82),Z3280,Z3280⟩⟩,⟨⟨(R u108 Z600 108),(R Z4430 u36 36),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1425 91),(R Z5317 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),Z6666,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3445,(R (R Z7225 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z749,Z4598,Z749,Z749⟩,⟨(R Z1628 u30 30),Z5882,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2805,(R (R Z6816 u21 21) u85 85),Z2805,Z2805⟩,⟨Z3718,Z7395,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R (R Z4034 u8 8) u56 56) u72 72),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u52 Z1002 52),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,⟨(R u121 Z3138 121),Z6976,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4975 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2377,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2377,Z2377⟩,⟨Z3306,Z7115,Z3306,Z3306⟩⟩,⟨⟨Z644,Z4468,Z644,Z644⟩,⟨(R u94 Z1531 94),(R Z5468 u36 36),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R Z6735 u21 21) u85 85),(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩,⟨⟨Z770,Z4646,Z770,Z770⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5994 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2889,(R Z6861 u104 104),Z2889,Z2889⟩,⟨Z3795,(R (R Z7421 u21 21) u85 85),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4084 u36 36),(R Z7654 u99 99),(R Z139 u99 99)⟩,⟨Z1114,(R (R Z4823 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u108 Z2259 108),(R Z6264 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u94 Z3193 94),Z7028,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z501,Z4288,Z501,Z501⟩,⟨(R u27 Z1372 27),(R Z5148 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2429,(R Z6462 u104 104),Z2429,Z2429⟩,⟨Z3331,Z7173,Z3331,Z3331⟩⟩,⟨⟨Z686,Z4526,Z686,Z686⟩,⟨(R u94 Z1548 94),(R Z5748 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6767,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3596,(R Z7315 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z793,Z4684,Z793,Z793⟩,⟨(R u101 Z1890 101),(R Z6046 u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2935 121),Z6896,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3854,Z7480,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3976 u8 8) u72 72),(R (R Z7536 u82 82) u99 99),(R u1 Z9 1)⟩,⟨Z885,(R (R Z4753 u8 8) u72 72),Z885,Z885⟩,⟨(R u37 Z1961 37),Z6106,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2974 121),Z6926,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4144,(R Z7788 u99 99),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1201,(R (R Z4869 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u37 Z2285 37),Z6328,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3260,(R Z7060 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z570,Z4366,Z570,Z570⟩,⟨(R u27 Z1397 27),(R Z5187 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,(R Z6609 u104 104),Z2464,Z2464⟩,⟨Z3386,(R (R Z7207 u82 82) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4574 u36 36) u56 56),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1590 91),(R Z5811 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2778 u38 38),(R (R Z6798 u82 82) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3668,(R Z7367 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4008 u8 8) u72 72),(R Z7566 u82 82),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R (R Z4777 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2067 57),(R Z6178 u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3052,(R Z6956 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R Z323 u8 8),Z4188,Z7836,(R Z323 u8 8)⟩,⟨(R Z1248 u72 72),(R (R Z4889 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2348,(R Z6378 u82 82),Z2348,Z2348⟩,⟨Z3293,(R Z7090 u82 82),Z3293,Z3293⟩⟩,⟨⟨(R u108 Z606 108),Z4438,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),(R Z5375 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,Z6688,Z2537,Z2537⟩,⟨Z3465,Z7233,Z3465,Z3465⟩⟩,⟨⟨Z753,Z4614,Z753,Z753⟩,⟨(R u94 Z1636 94),Z5961,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2827 u56 56),Z6823,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3742,(R (R Z7403 u82 82) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4042 u8 8) u72 72),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u65 Z66 65)⟩,⟨Z1021,(R (R Z4801 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u108 Z2197 108),Z6233,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3155,(R Z7006 u99 99),Z3155,Z3155⟩⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨(R Z1330 u30 30),Z5067,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2381,(R (R Z6426 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3311,(R Z7140 u99 99),Z3311,Z3311⟩⟩,⟨⟨Z668,Z4478,Z668,Z668⟩,⟨(R u94 Z1536 94),Z5478,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u52 Z2600 52),Z6743,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3569,Z7285,Z3569,Z3569⟩⟩,⟨⟨Z774,Z4656,Z774,Z774⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6005,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6873,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,⟨Z3811,Z7429,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4096,(R Z7661 u104 104),(R Z165 u36 36)⟩,⟨Z1137,(R (R Z4840 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z2263 108),Z6274,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3198,Z7035,Z3198,Z3198⟩⟩,⟨⟨Z509,(R Z4300 u56 56),Z509,Z509⟩,⟨(R u91 Z1379 91),(R Z5156 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2433,Z6474,Z2433,Z2433⟩,⟨Z3340,(R Z7179 u99 99),Z3340,Z3340⟩⟩,⟨⟨(R u94 Z700 94),(R Z4538 u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1552 94),(R Z5759 u36 36),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u37 Z2703 37),Z6776,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3616,(R (R Z7320 u21 21) u85 85),Z3616,Z3616⟩⟩,⟨⟨(R Z801 u8 8),(R Z4696 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1894 101),Z6054,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3861,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3984 u8 8) u72 72),(R (R Z7541 u82 82) u104 104),(R u65 Z19 65)⟩,⟨Z901,(R (R Z4760 u8 8) u72 72),Z901,Z901⟩,⟨(R u37 Z1971 37),(R (R Z6117 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2978 121),(R (R Z6933 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4154,(R Z7795 u99 99),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1223 u56 56),(R (R Z4874 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2307 101),Z6348,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3265,(R Z7068 u82 82),Z3265,Z3265⟩⟩,⟨⟨(R Z588 u44 44),Z4390,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1401 27),Z5213,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2471,(R Z6621 u104 104),Z2471,Z2471⟩,⟨Z3420,(R Z7213 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z726,(R Z4582 u36 36),Z726,Z726⟩,⟨(R u91 Z1597 91),(R Z5849 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2792,(R Z6804 u82 82),Z2792,Z2792⟩,⟨Z3691,(R Z7372 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4016 u8 8) u72 72),(R (R Z7573 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),(R (R Z4783 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z2134 34),Z6186,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u108 Z3097 108),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z348 u72 72),Z4204,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1253 u72 72),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2354 u38 38),(R Z6395 u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3298,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u108 Z611 108),Z4446,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1470 u30 30),(R Z5379 u36 36),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u52 Z2554 52),(R Z6722 u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3472,(R Z7259 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z758,Z4622,Z758,Z758⟩,⟨(R u94 Z1646 94),Z5969,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2841,(R Z6850 u99 99),Z2841,Z2841⟩,⟨Z3750,(R Z7409 u82 82),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R (R Z7620 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4806 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u108 Z2251 108),(R (R Z6241 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3175,(R Z7011 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z478,Z4262,Z478,Z478⟩,⟨(R Z1357 u82 82),(R Z5078 u36 36),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2391,(R (R Z6438 u21 21) u85 85),Z2391,Z2391⟩,⟨Z3315,(R Z7149 u104 104),Z3315,Z3315⟩⟩,⟨⟨Z672,Z4488,Z672,Z672⟩,⟨(R u94 Z1540 94),(R Z5568 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6749,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3575,(R (R Z7294 u21 21) u85 85),Z3575,Z3575⟩⟩,⟨⟨Z778,Z4666,Z778,Z778⟩,⟨(R (R Z1788 u33 33) u36 36),Z6018,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u57 Z2915 57),Z6882,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3824,(R Z7462 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z182,(R Z4108 u56 56),Z7673,Z182⟩,⟨(R Z1170 u21 21),(R (R Z4846 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2267 108),Z6286,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u94 Z3202 94),(R Z7039 u82 82),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u27 Z518 27),Z4320,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5165,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,(R (R Z6569 u99 99) u104 104),Z2438,Z2438⟩,⟨Z3352,(R Z7188 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z704,Z4550,Z704,Z704⟩,⟨(R u27 Z1559 27),(R Z5776 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2729 101),(R (R Z6780 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3633,(R (R Z7327 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨Z813,(R Z4716 u56 56),Z813,Z813⟩,⟨(R u101 Z1898 101),Z6078,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2943 121),Z6905,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3873,(R (R (R Z7496 u21 21) u82 82) u85 85),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3992 u8 8) u72 72),(R Z7552 u82 82),(R u65 Z23 65)⟩,⟨Z907,(R (R (R Z4764 u8 8) u56 56) u72 72),Z907,Z907⟩,⟨(R u101 Z1998 101),(R Z6135 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6941,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z294 u72 72),Z4164,(R Z7806 u104 104),(R Z294 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4879 u8 8) u56 56) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),(R Z6354 u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3271,Z7077,Z3271,Z3271⟩⟩,⟨⟨Z593,Z4402,Z593,Z593⟩,⟨(R u91 Z1421 91),Z5301,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2480 108),Z6654,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3437,(R (R (R Z7219 u21 21) u85 85) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z737,Z4590,Z737,Z737⟩,⟨Z1616,(R Z5864 u56 56),Z1616,Z1616⟩,⟨Z2801,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2801,Z2801⟩,⟨Z3708,Z7383,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4024 u8 8) u72 72),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u1 Z40 1)⟩,⟨Z985,(R (R Z4790 u8 8) u72 72),Z985,Z985⟩,⟨(R u108 Z2147 108),(R Z6202 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3112 57),(R (R Z6968 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z406,Z4218,Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2369,(R (R Z6404 u21 21) u85 85),Z2369,Z2369⟩,⟨Z3302,(R (R Z7105 u21 21) u85 85),Z3302,Z3302⟩⟩,⟨⟨Z639,Z4460,Z639,Z639⟩,⟨(R u94 Z1527 94),(R Z5421 u36 36),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u34 Z2561 34),Z6730,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3530,(R Z7267 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z764,(R Z4634 u56 56),Z764,Z764⟩,⟨Z1651,(R (R Z5977 u21 21) u85 85),Z1651,Z1651⟩,⟨Z2856,(R Z6855 u99 99),Z2856,Z2856⟩,⟨Z3763,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R (R Z7625 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4810 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u108 Z2255 108),(R Z6257 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3183 u30 30),Z7022,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z488,(R Z4274 u36 36),Z488,Z488⟩,⟨(R u27 Z1366 27),Z5085,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2406,(R (R Z6444 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3321,Z7161,Z3321,Z3321⟩⟩,⟨⟨Z678,Z4512,Z678,Z678⟩,⟨(R u94 Z1544 94),(R Z5702 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u52 Z2651 52),Z6759,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3591,(R Z7308 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z784,Z4673,Z784,Z784⟩,⟨(R u37 Z1881 37),Z6034,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2931 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3837,Z7474,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4120,(R (R Z7770 u99 99) u104 104),(R Z189 u72 72)⟩,⟨Z1184,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1184,Z1184⟩,⟨(R u108 Z2271 108),(R (R Z6297 u21 21) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3211,Z7047,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z544 91),Z4344,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5178,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2445,(R Z6580 u99 99),Z2445,Z2445⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩,⟨⟨Z708,(R Z4558 u36 36),Z708,Z708⟩,⟨(R u27 Z1566 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2740 101),Z6787,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3641,(R Z7334 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R Z824 u72 72),Z4730,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1903 101),Z6090,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2949 57),Z6914,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3879,(R (R Z7503 u82 82) u99 99),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R (R (R Z7531 u82 82) u99 99) u104 104),(R u1 Z4 1)⟩,⟨(R Z829 u72 72),(R (R (R Z4747 u8 8) u56 56) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1958,Z6101,Z1958,Z1958⟩,⟨(R u57 Z2954 57),Z6920,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4138,(R Z7784 u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1197 u85 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2278 37),(R Z6313 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3257,(R (R Z7055 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z560,(R Z4354 u56 56),Z560,Z560⟩,⟨Z1394,(R Z5183 u56 56),Z1394,Z1394⟩,⟨(R Z2458 u44 44),(R Z6598 u99 99),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3382,(R (R (R Z7202 u21 21) u82 82) u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u94 Z713 94),(R Z4568 u36 36),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1584 91),(R Z5803 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6793 u21 21) u82 82) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3661,Z7341,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4002 u8 8) u72 72),(R Z7559 u82 82),(R u65 Z29 65)⟩,⟨(R u27 Z945 27),(R (R Z4769 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6166,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6951 u82 82) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z300,Z4178,(R Z7817 u104 104),Z300⟩,⟨Z1240,(R (R Z4886 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2341,(R (R Z6371 u82 82) u104 104),Z2341,Z2341⟩,⟨Z3283,(R (R Z7086 u82 82) u99 99),Z3283,Z3283⟩⟩,⟨⟨Z602,(R Z4432 u36 36),Z602,Z602⟩,⟨(R u91 Z1426 91),Z5318,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2519 121),Z6668,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3446,(R (R Z7226 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z750,Z4602,Z750,Z750⟩,⟨(R Z1629 u30 30),(R (R Z5902 u21 21) u85 85),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2806,(R (R Z6817 u21 21) u85 85),Z2806,Z2806⟩,⟨Z3719,Z7397,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R (R Z7604 u21 21) u85 85) u99 99),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u52 Z1005 52),(R (R Z4796 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z2168 u98 98),Z6225,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3142 121),(R (R Z7001 u99 99) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4234,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5037,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2378,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2378,Z2378⟩,⟨Z3307,Z7116,Z3307,Z3307⟩⟩,⟨⟨Z647,Z4470,Z647,Z647⟩,⟨(R u94 Z1533 94),(R Z5471 u36 36),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6736,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3563,Z7280,Z3563,Z3563⟩⟩,⟨⟨Z771,Z4650,Z771,Z771⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5997 u104 104),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2894,Z6869,Z2894,Z2894⟩,⟨Z3799,(R (R Z7422 u21 21) u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,Z4088,(R Z7655 u99 99),Z141⟩,⟨(R (R Z1117 u21 21) u30 30),(R (R Z4832 u8 8) u72 72),(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u108 Z2260 108),Z6270,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u94 Z3194 94),Z7029,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z506,Z4290,Z506,Z506⟩,⟨(R u27 Z1376 27),(R Z5151 u36 36),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2430,Z6469,Z2430,Z2430⟩,⟨Z3333,(R Z7174 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z689,Z4528,Z689,Z689⟩,⟨(R u94 Z1549 94),(R Z5749 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z6771 u104 104),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3613,(R Z7317 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z796,Z4686,Z796,Z796⟩,⟨(R u101 Z1891 101),(R Z6048 u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2936 121),Z6898,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3858,Z7481,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3978 u8 8) u72 72),(R (R Z7537 u82 82) u99 99),(R u1 Z10 1)⟩,⟨Z894,(R (R Z4756 u8 8) u72 72),Z894,Z894⟩,⟨(R u37 Z1962 37),Z6109,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2975 121),Z6929,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4146,(R Z7789 u99 99),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1202,(R (R Z4870 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u37 Z2290 37),Z6329,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3262,Z7062,Z3262,Z3262⟩⟩,⟨⟨Z576,Z4368,Z576,Z576⟩,⟨(R u27 Z1398 27),(R Z5188 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2465,(R Z6610 u104 104),Z2465,Z2465⟩,⟨Z3390,(R Z7209 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4576 u36 36) u56 56),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1591 91),(R Z5812 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6800 u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3670,(R Z7368 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u65 Z33 65)⟩,⟨(R u91 Z970 91),(R (R Z4778 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2112,(R (R Z6181 u21 21) u85 85),Z2112,Z2112⟩,⟨(R Z3075 u44 44),(R Z6957 u82 82),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z324 u8 8),Z4190,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1249,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1249,Z1249⟩,⟨(R Z2350 u38 38),(R Z6380 u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3294,(R Z7092 u82 82),Z3294,Z3294⟩⟩,⟨⟨Z608,Z4440,Z608,Z608⟩,⟨(R u91 Z1430 91),(R Z5376 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z6714,Z2541,Z2541⟩,⟨Z3467,Z7235,Z3467,Z3467⟩⟩,⟨⟨Z754,Z4616,Z754,Z754⟩,⟨Z1640,Z5962,Z1640,Z1640⟩,⟨(R Z2829 u56 56),Z6824,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3743,(R Z7405 u82 82),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4044 u8 8) u72 72),(R (R (R Z7610 u21 21) u85 85) u104 104),Z88⟩,⟨Z1032,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨(R u108 Z2203 108),(R Z6237 u82 82),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3158,(R Z7007 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z471,Z4252,Z471,Z471⟩,⟨Z1331,(R Z5069 u56 56),Z1331,Z1331⟩,⟨Z2382,(R (R Z6429 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3312,(R Z7142 u99 99),Z3312,Z3312⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨(R u94 Z1537 94),Z5480,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u52 Z2604 52),Z6745,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3570,Z7290,Z3570,Z3570⟩⟩,⟨⟨Z775,(R Z4658 u56 56),Z775,Z775⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6006,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R Z2909 u104 104),Z6875,(R Z2909 u104 104),(R Z2909 u104 104)⟩,⟨Z3813,(R (R Z7453 u99 99) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4098,(R Z7662 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R u94 Z1141 94),(R (R Z4842 u8 8) u72 72),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2264 108),Z6276,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u94 Z3199 94),Z7036,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z510,Z4306,Z510,Z510⟩,⟨(R u91 Z1380 91),Z5159,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2434,Z6476,Z2434,Z2434⟩,⟨Z3341,(R Z7180 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z701,Z4544,Z701,Z701⟩,⟨Z1553,(R (R Z5770 u36 36) u56 56),Z1553,Z1553⟩,⟨(R u37 Z2706 37),Z6777,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3619,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R Z802 u8 8),Z4702,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1895 101),(R Z6066 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2940 121),Z6902,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3863,(R (R (R (R Z7492 u21 21) u82 82) u85 85) u99 99),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u8 8) u72 72),(R (R Z7543 u82 82) u104 104),(R u65 Z20 65)⟩,⟨Z904,(R (R Z4761 u8 8) u72 72),Z904,Z904⟩,⟨(R u37 Z1972 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4156,(R Z7796 u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4875 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),(R (R (R Z6349 u21 21) u82 82) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3267,(R (R Z7069 u21 21) u85 85),Z3267,Z3267⟩⟩,⟨⟨(R Z589 u44 44),Z4394,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),Z5216,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2473 108),(R Z6624 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3432,(R Z7214 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z728,(R Z4584 u36 36),Z728,Z728⟩,⟨(R u91 Z1598 91),Z5851,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2794,(R Z6805 u82 82),Z2794,Z2794⟩,⟨Z3692,(R Z7374 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4018 u8 8) u72 72),(R (R Z7575 u21 21) u85 85),(R u1 Z37 1)⟩,⟨(R u91 Z979 91),(R (R Z4784 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u34 Z2135 34),(R Z6197 u99 99),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R Z3100 u116 116),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z349 u72 72),Z4206,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1254,(R (R Z4895 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2355 u38 38),(R Z6396 u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3299,(R (R Z7101 u21 21) u85 85),Z3299,Z3299⟩⟩,⟨⟨Z612,Z4450,Z612,Z612⟩,⟨(R u94 Z1476 94),(R Z5380 u36 36),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R Z6723 u104 104),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3483,(R Z7262 u99 99),Z3483,Z3483⟩⟩,⟨⟨Z759,Z4624,Z759,Z759⟩,⟨(R u94 Z1647 94),(R Z5973 u82 82),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2853,(R Z6851 u99 99),Z2853,Z2853⟩,⟨Z3754,(R Z7410 u82 82),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4058,(R (R Z7621 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4807 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u108 Z2252 108),(R (R Z6242 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3180 u30 30),(R Z7013 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z480,Z4264,Z480,Z480⟩,⟨(R u27 Z1362 27),Z5082,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2392,(R (R Z6440 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3316,(R Z7150 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z673,Z4494,Z673,Z673⟩,⟨(R u94 Z1541 94),(R Z5582 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6750 u82 82),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3577,Z7301,Z3577,Z3577⟩⟩,⟨⟨Z780,Z4668,Z780,Z780⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z6026,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2924 57),Z6883,(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3830,(R Z7463 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z183,Z4114,Z7675,Z183⟩,⟨Z1180,(R (R Z4847 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u108 Z2268 108),Z6288,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u94 Z3203 94),(R (R Z7040 u21 21) u85 85),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u27 Z522 27),Z4326,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5171,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2439,(R (R Z6570 u99 99) u104 104),Z2439,Z2439⟩,⟨Z3353,(R (R Z7189 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u94 Z705 94),Z4552,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1560 27),(R Z5777 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2732 101),Z6781,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3635,(R (R Z7329 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨Z815,(R Z4720 u56 56),Z815,Z815⟩,⟨(R u101 Z1899 101),Z6080,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2945 121),(R Z6908 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3874,(R (R (R Z7498 u21 21) u82 82) u85 85),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3994 u8 8) u72 72),(R Z7554 u82 82),(R u65 Z24 65)⟩,⟨Z908,(R (R Z4765 u8 8) u72 72),Z908,Z908⟩,⟨(R u101 Z1999 101),(R Z6137 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6943,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z295 u72 72),Z4166,(R Z7807 u104 104),(R Z295 u72 72)⟩,⟨Z1228,(R (R Z4882 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z2317 101),(R (R Z6366 u82 82) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3274,Z7080,Z3274,Z3274⟩⟩,⟨⟨(R u108 Z595 108),(R Z4406 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1422 91),Z5302,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2485 u104 104),Z6656,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3439,(R (R Z7221 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z738,Z4592,Z738,Z738⟩,⟨Z1623,(R Z5869 u56 56),Z1623,Z1623⟩,⟨Z2802,(R (R Z6812 u21 21) u85 85),Z2802,Z2802⟩,⟨Z3710,Z7387,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4026 u8 8) u72 72),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u1 Z41 1)⟩,⟨Z989,(R (R Z4792 u8 8) u72 72),Z989,Z989⟩,⟨(R u108 Z2155 108),Z6210,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3118 57),(R (R Z6969 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4220,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2371,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2371,Z2371⟩,⟨Z3303,(R Z7109 u99 99),Z3303,Z3303⟩⟩,⟨⟨Z640,Z4462,Z640,Z640⟩,⟨(R u94 Z1528 94),Z5445,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6731,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3531,(R Z7269 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z765,(R Z4636 u56 56),Z765,Z765⟩,⟨Z1652,(R (R Z5978 u21 21) u85 85),Z1652,Z1652⟩,⟨Z2857,(R Z6857 u104 104),Z2857,Z2857⟩,⟨Z3764,(R (R Z7417 u21 21) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R (R Z7630 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z4811 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u108 Z2256 108),(R Z6258 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3184 u30 30),Z7024,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z497,(R Z4276 u36 36),Z497,Z497⟩,⟨(R u27 Z1367 27),(R Z5111 u56 56),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2414,(R (R Z6445 u21 21) u85 85),Z2414,Z2414⟩,⟨Z3322,Z7164,Z3322,Z3322⟩⟩,⟨⟨Z680,(R Z4514 u36 36),Z680,Z680⟩,⟨(R u94 Z1545 94),(R Z5703 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 Z2656 52),Z6761,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3593,(R (R Z7311 u82 82) u99 99),Z3593,Z3593⟩⟩,⟨⟨Z787,Z4674,Z787,Z787⟩,⟨(R u37 Z1885 37),Z6038,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2932 121),(R Z6892 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3839,Z7476,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4122,(R (R Z7771 u99 99) u104 104),(R Z190 u72 72)⟩,⟨Z1193,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1193,Z1193⟩,⟨(R u108 Z2272 108),(R (R Z6298 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3219,Z7048,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z546 91),Z4346,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),(R Z5179 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2449,(R Z6581 u99 99),Z2449,Z2449⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩,⟨⟨(R u94 Z709 94),(R Z4560 u36 36),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1570 27),(R (R Z5784 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2753,Z6788,Z2753,Z2753⟩,⟨Z3642,(R Z7335 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z825 u72 72),Z4732,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1904 101),Z6092,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2950 57),Z6916,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3880,(R (R Z7504 u82 82) u104 104),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3891,(R (R Z7533 u82 82) u99 99),(R u1 Z5 1)⟩,⟨(R Z852 u21 21),(R (R Z4751 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u37 Z1959 37),Z6102,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2956 57),(R Z6923 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4140,(R Z7785 u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1198 u85 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2281 37),(R Z6317 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3258,Z7056,Z3258,Z3258⟩⟩,⟨⟨Z565,(R Z4356 u56 56),Z565,Z565⟩,⟨(R u27 Z1395 27),Z5184,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2460 u44 44),(R Z6605 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3384,(R Z7203 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u94 Z714 94),(R Z4570 u36 36),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1585 91),Z5805,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6794 u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3663,(R (R Z7362 u99 99) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4004 u8 8) u72 72),(R Z7564 u82 82),(R u65 Z30 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6170,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6953 u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z317,Z4182,Z7834,Z317⟩,⟨Z1242,(R (R Z4887 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2342,(R (R Z6372 u82 82) u104 104),Z2342,Z2342⟩,⟨(R Z3290 u56 56),(R (R Z7087 u82 82) u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u108 Z604 108),Z4434,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1427 91),Z5319,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2523 121),Z6670,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3462,(R Z7229 u99 99),Z3462,Z3462⟩⟩,⟨⟨Z751,(R Z4606 u56 56),Z751,Z751⟩,⟨(R u94 Z1634 94),Z5946,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2819,(R Z6820 u99 99),Z2819,Z2819⟩,⟨Z3722,(R (R (R Z7398 u21 21) u82 82) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4038 u8 8) u72 72),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u65 Z62 65)⟩,⟨(R u52 Z1008 52),(R (R Z4797 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2170,Z6230,Z2170,Z2170⟩,⟨(R u121 Z3143 121),(R Z7003 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4240 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨Z2379,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2379,Z2379⟩,⟨Z3308,(R (R Z7137 u99 99) u104 104),Z3308,Z3308⟩⟩,⟨⟨Z665,(R Z4474 u36 36),Z665,Z665⟩,⟨(R u94 Z1534 94),(R Z5472 u36 36),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z6740 u104 104),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3564,Z7282,Z3564,Z3564⟩⟩,⟨⟨Z772,Z4652,Z772,Z772⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z5998 u104 104),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2900,Z6871,Z2900,Z2900⟩,⟨Z3809,(R Z7426 u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4090,(R Z7657 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨(R u94 Z1135 94),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2261 108),Z6272,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3196,Z7030,Z3196,Z3196⟩⟩,⟨⟨Z507,Z4294,Z507,Z507⟩,⟨(R u27 Z1377 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2431,Z6470,Z2431,Z2431⟩,⟨Z3337,(R (R Z7175 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z698,Z4530,Z698,Z698⟩,⟨(R u94 Z1550 94),(R Z5755 u36 36),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6773,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3614,(R Z7318 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R Z799 u8 8),Z4690,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1892 101),(R (R Z6050 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2937 121),Z6899,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3859,Z7482,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3980 u8 8) u72 72),(R (R Z7538 u82 82) u99 99),(R u1 Z15 1)⟩,⟨Z896,(R (R (R Z4758 u8 8) u36 36) u72 72),Z896,Z896⟩,⟨(R u37 Z1969 37),(R Z6113 u82 82),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2976 121),Z6931,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4150 u36 36),(R Z7790 u99 99),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1203,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1203,Z1203⟩,⟨(R u37 Z2291 37),Z6332,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3263,Z7065,Z3263,Z3263⟩⟩,⟨⟨Z579,Z4374,Z579,Z579⟩,⟨(R u27 Z1399 27),(R Z5189 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2467 108),(R Z6612 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3415,(R Z7210 u82 82),Z3415,Z3415⟩⟩,⟨⟨Z719,(R Z4578 u36 36),Z719,Z719⟩,⟨(R u91 Z1592 91),Z5841,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2781,(R Z6801 u82 82),Z2781,Z2781⟩,⟨Z3689,(R Z7369 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u65 Z34 65)⟩,⟨(R u91 Z971 91),(R (R Z4781 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,(R (R Z6182 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u108 Z3090 108),(R Z6958 u82 82),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z343,Z4196,Z343,Z343⟩,⟨(R Z1250 u72 72),(R (R Z4891 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2351 u38 38),(R Z6382 u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3295,(R Z7094 u82 82),Z3295,Z3295⟩⟩,⟨⟨(R u108 Z609 108),Z4442,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1447,(R Z5377 u36 36),Z1447,Z1447⟩,⟨(R u52 (R u34 Z2544 34) 52),(R Z6717 u82 82),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3469,Z7236,Z3469,Z3469⟩⟩,⟨⟨Z755,Z4618,Z755,Z755⟩,⟨Z1642,Z5965,Z1642,Z1642⟩,⟨Z2837,Z6826,Z2837,Z2837⟩,⟨Z3746,(R Z7406 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4046 u8 8) u72 72),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u1 Z89 1)⟩,⟨(R Z1036 u82 82),(R (R Z4804 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2222 u99 99),(R Z6238 u82 82),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3161,(R Z7008 u99 99),Z3161,Z3161⟩⟩,⟨⟨Z472,Z4254,Z472,Z472⟩,⟨(R u94 Z1345 94),Z5070,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2388,(R (R Z6430 u21 21) u85 85),Z2388,Z2388⟩,⟨Z3313,(R Z7143 u99 99),Z3313,Z3313⟩⟩,⟨⟨Z670,Z4484,Z670,Z670⟩,⟨(R u94 Z1538 94),Z5507,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6746,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3572,Z7292,Z3572,Z3572⟩⟩,⟨⟨Z776,(R Z4660 u56 56),Z776,Z776⟩,⟨(R (R Z1786 u33 33) u36 36),Z6009,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6876,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,⟨Z3816,(R Z7458 u99 99),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4102,(R Z7664 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,(R (R Z4843 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z2265 108),Z6282,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u94 Z3200 94),Z7037,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z511,Z4310,Z511,Z511⟩,⟨(R u91 Z1381 91),(R Z5161 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,Z6482,Z2435,Z2435⟩,⟨Z3343,Z7182,Z3343,Z3343⟩⟩,⟨⟨Z702,Z4546,Z702,Z702⟩,⟨(R u27 Z1554 27),(R Z5774 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2714 37),Z6778,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3620,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z806,(R Z4712 u56 56),Z806,Z806⟩,⟨(R u101 Z1896 101),(R Z6068 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2941 121),(R Z6903 u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3866,(R (R (R (R Z7493 u21 21) u82 82) u85 85) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3988 u8 8) u72 72),(R (R Z7544 u82 82) u104 104),(R u65 Z21 65)⟩,⟨Z905,(R (R Z4762 u8 8) u72 72),Z905,Z905⟩,⟨(R u37 Z1973 37),Z6122,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2981 121),(R Z6938 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4160,(R Z7803 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4876 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2311 101),(R (R (R Z6350 u21 21) u82 82) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3268,Z7070,Z3268,Z3268⟩⟩,⟨⟨(R Z590 u44 44),Z4396,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1403 27),(R Z5299 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2474 108),(R Z6625 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3433,(R (R Z7215 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z733,(R Z4586 u36 36),Z733,Z733⟩,⟨Z1606,Z5852,Z1606,Z1606⟩,⟨Z2797,(R (R Z6806 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3694,(R Z7375 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4020 u8 8) u72 72),(R (R Z7576 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),(R (R Z4787 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2140 u44 44),(R Z6198 u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3105,(R (R Z6965 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z350 u72 72),Z4210,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4896 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2358,(R (R Z6401 u21 21) u85 85),Z2358,Z2358⟩,⟨Z3300,(R (R Z7102 u21 21) u85 85),Z3300,Z3300⟩⟩,⟨⟨Z618,(R Z4454 u56 56),Z618,Z618⟩,⟨(R u94 Z1483 94),(R Z5381 u36 36),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u52 (R u34 Z2557 34) 52),Z6725,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3489,(R Z7263 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z760,Z4626,Z760,Z760⟩,⟨(R u94 Z1648 94),(R Z5974 u82 82),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2854,(R Z6853 u99 99),Z2854,Z2854⟩,⟨Z3756,(R (R Z7411 u21 21) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z113,Z4062,(R (R Z7622 u21 21) u85 85),Z113⟩,⟨(R Z1040 u116 116),(R (R Z4808 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z2253 108),Z6245,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3181 u30 30),(R Z7014 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z481,Z4266,Z481,Z481⟩,⟨(R u27 Z1363 27),Z5083,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2401,(R (R Z6441 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3317,Z7158,Z3317,Z3317⟩⟩,⟨⟨Z675,(R Z4500 u56 56),Z675,Z675⟩,⟨(R u94 Z1542 94),(R Z5676 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2646 u99 99),(R (R Z6751 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3578,Z7305,Z3578,Z3578⟩⟩,⟨⟨Z781,Z4670,Z781,Z781⟩,⟨(R u37 Z1879 37),Z6028,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),Z6886,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3833,(R Z7465 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z187,Z4116,Z7676,Z187⟩,⟨Z1182,(R (R Z4852 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u108 Z2269 108),(R Z6294 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u94 Z3204 94),Z7041,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u27 Z531 27),Z4336,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z5172,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2443,(R (R Z6572 u99 99) u104 104),Z2443,Z2443⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩,⟨⟨Z706,(R Z4554 u36 36),Z706,Z706⟩,⟨(R u27 Z1564 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2734 101),(R Z6784 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3637,(R (R Z7330 u21 21) u85 85),Z3637,Z3637⟩⟩,⟨⟨Z819,Z4724,Z819,Z819⟩,⟨(R u101 Z1901 101),Z6082,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2946,(R Z6909 u104 104),Z2946,Z2946⟩,⟨Z3875,(R (R (R Z7499 u21 21) u82 82) u85 85),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u8 8) u72 72),(R Z7555 u82 82),(R u65 Z25 65)⟩,⟨Z909,(R (R Z4766 u8 8) u72 72),Z909,Z909⟩,⟨(R u101 Z2000 101),Z6146,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6945,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z296 u72 72),Z4170,(R Z7809 u104 104),(R Z296 u72 72)⟩,⟨Z1232,(R (R Z4883 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u101 Z2322 101),(R (R Z6368 u82 82) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3276,Z7081,Z3276,Z3276⟩⟩,⟨⟨Z596,Z4414,Z596,Z596⟩,⟨(R u91 Z1423 91),(R Z5307 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),Z6662,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3441,(R (R Z7222 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨Z739,Z4594,Z739,Z739⟩,⟨Z1626,(R Z5870 u56 56),Z1626,Z1626⟩,⟨Z2803,(R (R Z6813 u21 21) u85 85),Z2803,Z2803⟩,⟨Z3713,Z7389,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4028 u8 8) u72 72),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u52 Z999 52),(R (R Z4793 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 Z2156 108),Z6214,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z3123 57),(R (R Z6970 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4222,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4901 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2374,Z2374⟩,⟨Z3304,(R Z7110 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z642,Z4464,Z642,Z642⟩,⟨(R u94 Z1529 94),(R Z5465 u36 36),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6733,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3540,(R Z7270 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z766,Z4642,Z766,Z766⟩,⟨Z1657,(R (R Z5980 u21 21) u85 85),Z1657,Z1657⟩,⟨Z2858,(R Z6858 u104 104),Z2858,Z2858⟩,⟨Z3793,(R (R Z7418 u21 21) u85 85),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R (R Z7631 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1108,(R (R Z4812 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u108 Z2257 108),(R Z6260 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3187,Z7025,Z3187,Z3187⟩⟩,⟨⟨Z498,Z4278,Z498,Z498⟩,⟨(R u27 Z1368 27),(R Z5128 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2418,(R (R Z6446 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3326,Z7165,Z3326,Z3326⟩⟩,⟨⟨Z682,Z4518,Z682,Z682⟩,⟨(R u94 Z1546 94),Z5737,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u52 Z2662 52),(R Z6765 u82 82),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3594,(R (R Z7312 u82 82) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z789,(R Z4678 u56 56),Z789,Z789⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6040,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2933 121),(R Z6893 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3840,Z7477,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z191,Z4124,(R (R Z7773 u99 99) u104 104),Z191⟩,⟨Z1194,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1194,Z1194⟩,⟨(R u108 Z2273 108),(R (R Z6299 u21 21) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3233,Z7050,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z550 91),Z4348,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z5180,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2450,(R Z6582 u99 99),Z2450,Z2450⟩,⟨Z3376,Z7199,Z3376,Z3376⟩⟩,⟨⟨Z710,(R Z4562 u36 36),Z710,Z710⟩,⟨(R u27 Z1571 27),(R (R Z5785 u36 36) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2760,Z6790,Z2760,Z2760⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩,⟨⟨Z826,(R (R (R Z4741 u8 8) u36 36) u72 72),Z826,Z826⟩,⟨(R u101 Z1939 101),Z6094,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2951 57),Z6917,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3881,(R Z7506 u82 82),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3974 u8 8) u72 72),(R (R Z7534 u82 82) u99 99),(R u1 Z6 1)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4752 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u37 Z1960 37),Z6105,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2973 121),(R Z6924 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4142,(R Z7786 u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1200 u85 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2284 37),(R Z6318 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3259,(R Z7059 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z567,Z4360,Z567,Z567⟩,⟨(R u27 Z1396 27),Z5186,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2462 108),(R Z6608 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3385,(R (R Z7206 u82 82) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z715,(R Z4572 u36 36),Z715,Z715⟩,⟨(R u91 Z1586 91),(R Z5807 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6797 u82 82) u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3665,(R Z7365 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4006 u8 8) u72 72),(R Z7565 u82 82),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R (R Z4776 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6173,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6954 u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4186,Z7835,(R Z322 u8 8)⟩,⟨Z1245,(R (R Z4888 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2345,(R Z6377 u82 82),Z2345,Z2345⟩,⟨Z3292,(R Z7089 u82 82),Z3292,Z3292⟩⟩,⟨⟨Z605,Z4436,Z605,Z605⟩,⟨(R u91 Z1428 91),(R Z5353 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),Z6672,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3463,Z7232,Z3463,Z3463⟩⟩,⟨⟨Z752,(R Z4608 u56 56),Z752,Z752⟩,⟨(R u94 Z1635 94),Z5954,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2824,(R Z6821 u104 104),Z2824,Z2824⟩,⟨Z3724,(R (R Z7402 u82 82) u99 99),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4040 u8 8) u72 72),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u65 Z63 65)⟩,⟨(R u52 Z1009 52),(R (R Z4798 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z2193 u44 44),Z6232,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3144 121),(R Z7004 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z455,Z4246,Z455,Z455⟩,⟨(R Z1329 u30 30),Z5066,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2380,(R (R Z6425 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3310,(R Z7139 u99 99),Z3310,Z3310⟩⟩,⟨⟨Z666,(R Z4476 u36 36),Z666,Z666⟩,⟨(R u94 Z1535 94),Z5473,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2594,Z6742,Z2594,Z2594⟩,⟨Z3566,Z7284,Z3566,Z3566⟩⟩,⟨⟨Z773,Z4654,Z773,Z773⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6000 u104 104),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6872,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3810,Z7428,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4094,(R Z7658 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨(R u94 Z1136 94),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2262 108),Z6273,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u94 Z3197 94),Z7034,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z508,(R Z4298 u56 56),Z508,Z508⟩,⟨(R u91 Z1378 91),(R Z5154 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2432,Z6473,Z2432,Z2432⟩,⟨Z3339,Z7176,Z3339,Z3339⟩⟩,⟨⟨Z699,Z4534,Z699,Z699⟩,⟨(R u94 Z1551 94),(R (R Z5757 u36 36) u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2700,Z6774,Z2700,Z2700⟩,⟨Z3615,(R Z7319 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z800,Z4692,Z800,Z800⟩,⟨(R u101 Z1893 101),(R (R Z6052 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2938 121),Z6900,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3860,Z7486,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z3982 u8 8) u72 72),(R (R Z7540 u82 82) u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨Z898,(R (R Z4759 u8 8) u72 72),Z898,Z898⟩,⟨(R u37 Z1970 37),(R Z6114 u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2977 121),(R Z6932 u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z247,(R Z4152 u36 36),(R Z7794 u99 99),Z247⟩,⟨Z1206,(R (R Z4873 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z2304 101),Z6341,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3264,Z7066,Z3264,Z3264⟩⟩,⟨⟨(R Z587 u44 44),Z4386,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1400 27),(R Z5198 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2468 108),(R Z6618 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3417,(R Z7212 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z724,(R Z4580 u36 36),Z724,Z724⟩,⟨(R u91 Z1596 91),(R Z5843 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2790,(R Z6803 u82 82),Z2790,Z2790⟩,⟨Z3690,(R Z7371 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4014 u8 8) u72 72),(R (R Z7572 u21 21) u85 85),Z35⟩,⟨(R u91 Z973 91),(R (R Z4782 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u34 Z2122 34),Z6185,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u108 Z3094 108),(R (R Z6959 u21 21) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z347 u72 72),Z4202,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z4892 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2353 u38 38),(R Z6390 u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3297,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3297,Z3297⟩⟩,⟨⟨(R u108 Z610 108),Z4444,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5378 u36 36) u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R (R Z6718 u21 21) u85 85),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3470,(R (R Z7257 u99 99) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z757,Z4620,Z757,Z757⟩,⟨(R u94 Z1644 94),Z5966,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2839,Z6827,Z2839,Z2839⟩,⟨Z3749,(R Z7408 u82 82),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4048 u8 8) u72 72),(R (R Z7618 u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4805 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u108 Z2250 108),(R Z6240 u82 82),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3172,(R Z7010 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z475,Z4258,Z475,Z475⟩,⟨(R u94 Z1352 94),Z5072,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2389,(R (R Z6432 u21 21) u85 85),Z2389,Z2389⟩,⟨Z3314,(R Z7144 u99 99),Z3314,Z3314⟩⟩,⟨⟨Z671,Z4486,Z671,Z671⟩,⟨(R u94 Z1539 94),(R Z5538 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2642 u116 116),Z6748,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3574,(R Z7293 u82 82),Z3574,Z3574⟩⟩,⟨⟨Z777,Z4664,Z777,Z777⟩,⟨(R (R Z1787 u33 33) u36 36),Z6010,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6877,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,⟨Z3823,(R Z7459 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z181,(R Z4106 u56 56),(R Z7665 u104 104),Z181⟩,⟨Z1158,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1158,Z1158⟩,⟨(R u108 Z2266 108),Z6285,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3201,Z7038,Z3201,Z3201⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨(R u91 Z1382 91),Z5163,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2437,Z6484,Z2437,Z2437⟩,⟨Z3351,Z7187,Z3351,Z3351⟩⟩,⟨⟨(R u94 Z703 94),Z4548,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1558 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2722 u21 21),(R Z6779 u82 82),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3632,(R (R Z7326 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨Z809,(R Z4714 u56 56),Z809,Z809⟩,⟨(R u101 Z1897 101),(R Z6072 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2942 121),(R (R Z6904 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3868,(R (R (R Z7495 u21 21) u82 82) u85 85),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3990 u8 8) u72 72),(R (R Z7545 u82 82) u104 104),(R u65 Z22 65)⟩,⟨Z906,(R (R Z4763 u8 8) u72 72),Z906,Z906⟩,⟨(R u37 Z1974 37),(R Z6134 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2982 121),Z6940,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4162,(R Z7805 u104 104),(R Z272 u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4877 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2313 101),(R (R (R Z6352 u21 21) u82 82) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3270,Z7076,Z3270,Z3270⟩⟩,⟨⟨(R Z591 u44 44),Z4398,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1404 27),Z5300,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2477,(R Z6628 u104 104),Z2477,Z2477⟩,⟨Z3434,(R (R (R Z7218 u21 21) u85 85) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z735,(R Z4588 u36 36),Z735,Z735⟩,⟨Z1614,(R Z5853 u56 56),Z1614,Z1614⟩,⟨Z2800,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2800,Z2800⟩,⟨Z3696,(R Z7376 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4022 u8 8) u72 72),(R (R Z7577 u21 21) u85 85),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z982 91),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2144 108),(R Z6201 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3106 57),(R (R Z6966 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z352,(R Z4214 u36 36),Z352,Z352⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2367,(R (R Z6402 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3301,(R (R Z7104 u21 21) u85 85),Z3301,Z3301⟩⟩,⟨⟨Z621,(R Z4456 u56 56),Z621,Z621⟩,⟨(R Z1499 u85 85),(R Z5386 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u34 Z2560 34),Z6728,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3495,(R Z7266 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z761,Z4630,Z761,Z761⟩,⟨Z1649,(R Z5976 u82 82),Z1649,Z1649⟩,⟨Z2855,(R Z6854 u99 99),Z2855,Z2855⟩,⟨Z3758,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R (R Z7624 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u108 Z2254 108),Z6246,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3182 u30 30),(R Z7015 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z484,Z4270,Z484,Z484⟩,⟨(R u27 Z1365 27),(R Z5084 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2404,(R (R Z6442 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3319,Z7160,Z3319,Z3319⟩⟩,⟨⟨Z676,Z4506,Z676,Z676⟩,⟨(R u94 Z1543 94),(R Z5698 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u52 Z2649 52),(R Z6756 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3589,(R (R (R Z7307 u21 21) u82 82) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z783,Z4672,Z783,Z783⟩,⟨(R u37 Z1880 37),Z6030,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),(R Z6887 u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3835,(R Z7466 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4118,Z7680,(R Z188 u72 72)⟩,⟨Z1183,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2270 108),(R Z6296 u82 82),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3205,(R Z7044 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z541 91),Z4342,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2444,(R Z6578 u99 99),Z2444,Z2444⟩,⟨Z3372,(R Z7194 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z707 94),(R Z4556 u36 36),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1565 27),(R Z5780 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2738 101),(R Z6785 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3639,(R (R Z7331 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨Z822,Z4728,Z822,Z822⟩,⟨(R u101 Z1902 101),Z6084,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2947 57),Z6911,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3876,(R (R (R Z7500 u21 21) u82 82) u85 85),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3998 u8 8) u72 72),(R Z7556 u82 82),(R u65 Z27 65)⟩,⟨Z936,(R (R Z4767 u8 8) u72 72),Z936,Z936⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6149,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6946 u21 21) u82 82) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4174 u56 56),(R Z7810 u104 104),(R Z297 u72 72)⟩,⟨Z1234,(R (R Z4884 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2329,(R (R Z6369 u82 82) u104 104),Z2329,Z2329⟩,⟨Z3277,(R (R (R Z7082 u21 21) u82 82) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u108 Z598 108),Z4426,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1424 91),(R Z5308 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2499 57),Z6664,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3443,(R (R Z7224 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨Z747,Z4596,Z747,Z747⟩,⟨(R Z1627 u30 30),(R Z5871 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2804,(R (R Z6815 u21 21) u85 85),Z2804,Z2804⟩,⟨Z3716,Z7390,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4032 u8 8) u72 72),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u1 Z43 1)⟩,⟨Z1001,(R (R Z4794 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u108 Z2159 108),Z6222,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3132 121),(R Z6973 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4226,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4902 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2376,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2376,Z2376⟩,⟨Z3305,Z7113,Z3305,Z3305⟩⟩,⟨⟨Z643,Z4466,Z643,Z643⟩,⟨(R u94 Z1530 94),(R Z5467 u36 36),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R Z6734 u82 82),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,⟨Z3546,(R Z7271 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z768,Z4644,Z768,Z768⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5982,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2887,(R Z6860 u104 104),Z2887,Z2887⟩,⟨Z3794,(R (R Z7420 u21 21) u85 85),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4082 u36 36),(R (R Z7652 u99 99) u104 104),(R u65 Z126 65)⟩,⟨Z1111,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1111,Z1111⟩,⟨(R u108 Z2258 108),(R Z6261 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u94 Z3188 94),Z7026,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z499,Z4286,Z499,Z499⟩,⟨(R u27 Z1369 27),(R Z5134 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2427,(R Z6458 u99 99),Z2427,Z2427⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩,⟨⟨Z684,Z4522,Z684,Z684⟩,⟨(R u94 Z1547 94),(R Z5747 u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R Z6766 u21 21) u85 85),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3595,(R Z7314 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z790,(R Z4680 u56 56),Z790,Z790⟩,⟨(R u101 Z1889 101),Z6044,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2934 121),Z6895,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3841,Z7478,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4126,(R (R Z7774 u99 99) u104 104),(R Z192 u72 72)⟩,⟨(R Z1195 u85 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2274 108),(R (R Z6300 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3234,Z7051,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z555 91),Z4350,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),Z5181,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2451,(R Z6590 u99 99),Z2451,Z2451⟩,⟨Z3378,Z7200,Z3378,Z3378⟩⟩,⟨⟨(R u94 Z711 94),(R Z4564 u36 36),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1572 27),(R Z5786 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2762,Z6791,Z2762,Z2762⟩,⟨Z3645,Z7338,Z3645,Z3645⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4744 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1940 101),Z6098,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2952 57),(R Z6918 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3882,(R Z7507 u82 82),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26963 ok26963)
