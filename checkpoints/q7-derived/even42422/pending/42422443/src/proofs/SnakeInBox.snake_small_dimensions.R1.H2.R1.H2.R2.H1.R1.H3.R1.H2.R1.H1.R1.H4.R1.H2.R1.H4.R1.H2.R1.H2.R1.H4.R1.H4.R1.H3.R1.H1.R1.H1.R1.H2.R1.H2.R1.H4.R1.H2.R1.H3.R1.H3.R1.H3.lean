import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s47014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 103914654638235) (lf 95669055479854) (lf 103914654638235) (lf 103914654638235)) (node (lf 93696104730989123072213014) (lf 1135017068803883080) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12765696388745191374874) (lf 6051225685288554807304) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 13490004103) (lf 3424567) (lf 13490004103) (lf 13490004103)) (node (lf 10805829789) (lf 109964249989192) (lf 10805829789) (lf 10805829789)) (node (lf 11658900736126696767516) (lf 639588120886624268) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1892455) (lf 8781442889593360089100) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 26940786663433) (lf 7084306414808068325404) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575601) (lf 846758097833058324) (lf 12953575601) (lf 12953575601)) (node (lf 16174948529) (lf 8781496937186935144468) (lf 16174948529) (lf 16174948529))) (node (node (lf 31338296188949) (lf 107212585041944) (lf 31338296188949) (lf 31338296188949)) (node (lf 1071953480082833550) (lf 6862999530218191224862) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449731087) (lf 846775148047990832) (lf 7449731087) (lf 7449731087)) (lf 16846250171))) (node (node (node (lf 1204363) (lf 3490073) (lf 1204363) (lf 1204363)) (node (lf 121508719730837) (lf 878300895061114926) (lf 121508719730837) (lf 121508719730837)) (node (lf 1515577) (lf 837768493180338228) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 8781388844198808289288) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 17985282052) (lf 3375425) (lf 17985282052) (lf 17985282052)) (node (lf 15235063971) (lf 126456924258400) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472861) (lf 846753699786547212) (lf 139101174472861) (lf 139101174472861)) (node (lf 131956832239816) (lf 6051225688587089690638) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 46731190542357) (lf 3260781) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879653541) (lf 1135001674567352348) (lf 11879653541) (lf 11879653541)) (node (lf 178126521434116) (lf 792718200235491354) (lf 178126521434116) (lf 178126521434116)) (node (lf 2056403) (lf 8117360110635189665818) (lf 2056403) (lf 2056403))) (node (node (lf 101715094446217) (lf 837755301926486044) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783081) (lf 783718700582027304) (lf 106114751783081) (lf 106114751783081)) (node (lf 16174948553) (lf 936852088599216188) (lf 16174948553) (lf 16174948553)) (lf 1139548161054572732))) (node (node (node (lf 172037) (lf 3326241) (lf 172037) (lf 172037)) (node (lf 10551816850933027127310) (lf 1026919680415924276) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12416524441) (lf 639585921863368712) (lf 12416524441) (lf 12416524441)) (node (lf 17114554583) (lf 6936615359831718608908) (lf 17114554583) (lf 17114554583))) (node (node (lf 10671480967) (lf 3342663) (lf 10671480967) (lf 10671480967)) (node (lf 99517413531813) (lf 131950724448368) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341807) (lf 666610818162524174) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574823) (lf 8781388847497343172622) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190661) (lf 3539315) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318390243469) (lf 837755299040804892) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416009) (lf 792721498770374688) (lf 5436416009) (lf 5436416009)) (node (lf 7852433461) (lf 8781442900588476366880) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404368998033204142098) (lf 1134992877333479452) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 417827) (lf 9298023796645367906344) (lf 417827) (lf 417827)) (node (lf 6241820693) (lf 1112519963803762768) (lf 6241820693) (lf 6241820693)) (lf 17114734785))) (node (node (node (lf 9597689991) (lf 3326251) (lf 9597689991) (lf 9597689991)) (node (lf 7010483411371519295630) (lf 107214866939962) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1126004373065261234) (lf 846751500763291656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6778806307) (lf 7674539165976971395084) (lf 6778806307) (lf 6778806307))) (node (node (lf 10805682313) (lf 3473749) (lf 10805682313) (lf 10805682313)) (node (lf 6912548903) (lf 864785696656195608) (lf 6912548903) (lf 6912548903)) (node (lf 9371810785588751483038) (lf 1112492471583473678) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9372026984762097385646) (lf 8781343814799604269076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080563207) (lf 3359103) (lf 2080563207) (lf 2080563207)) (node (lf 3154436111) (lf 1026906485001322524) (lf 3154436111) (lf 3154436111)) (node (lf 1794243) (lf 1112485875990003748) (lf 1794243) (lf 1794243)) (node (lf 206716307161204) (lf 7674692308155511570480) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 51129237069845) (lf 1135014319085289502) (lf 51129237069845) (lf 51129237069845)) (node (lf 101716973625493) (lf 1135006073687605300) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150857) (lf 5903597689503081414664) (lf 14430150857) (lf 14430150857)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 121506572230805) (lf 107214867365946) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515671) (lf 131952938975328) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 8117261021547782684680) (lf 14832853147) (lf 14832853147))) (node (node (lf 11342520453) (lf 3359035) (lf 11342520453) (lf 11342520453)) (node (lf 12953329823) (lf 1026937276360065108) (lf 12953329823) (lf 12953329823)) (node (lf 106115557187757) (lf 806229005090111500) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911075) (lf 8117504218126684389388) (lf 16040911075) (lf 16040911075))) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (node (lf 10920724719606218145828) (lf 9297915703657241051164) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559225) (lf 936830091722645524) (lf 12953559225) (lf 12953559225)) (node (lf 1007715) (lf 6051252716781923729434) (lf 1007715) (lf 1007715))) (node (node (lf 10330428900450345598996) (lf 107212585238552) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1450033) (lf 783720904437121064) (lf 1450033) (lf 1450033)) (node (lf 1958095) (lf 936847140595564592) (lf 1958095) (lf 1958095)) (lf 8389615677))) (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 8117414157133615939732) (lf 954870335063883822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639541) (lf 1080966172667281466) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 8781442887394336833544) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11611119757) (lf 3522881) (lf 11611119757) (lf 11611119757)) (node (lf 55528088969251) (lf 1035953267949748324) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905906333) (lf 936825693676134412) (lf 139100905906333) (lf 139100905906333)) (node (lf 131956832010408) (lf 8117261024846317568014) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716705222793) (lf 7822203199355556839452) (lf 101716705222793) (lf 101716705222793)) (node (lf 6912860233) (lf 846775146571595802) (lf 6912860233) (lf 6912860233)) (node (lf 1728691) (lf 8781496940485470027802) (lf 1728691) (lf 1728691))) (node (node (lf 10805780617) (lf 900827138327379996) (lf 10805780617) (lf 10805780617)) (node (lf 16174686383) (lf 7084360464600666636328) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 990895284127760444) (lf 5704933395) (lf 5704933395)) (lf 1720444884832141374))) (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (node (lf 105014166282395) (lf 107214464286772) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094124059) (lf 666607519627640840) (lf 4094124059) (lf 4094124059)) (node (lf 139652608213150) (lf 5682263784414951669772) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 13892968591) (lf 3260747) (lf 13892968591) (lf 13892968591)) (node (lf 125906229502117) (lf 139651063988344) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 1112473779885522958) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 8781442890692871716878) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 96768634421388) (lf 8855301932278463594524) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027399305) (lf 846764694902824992) (lf 14027399305) (lf 14027399305)) (node (lf 16443547861) (lf 8117504229121800667168) (lf 16443547861) (lf 16443547861))) (node (node (lf 6862900449933387776138) (lf 878297595452440606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466531) (lf 1134999473396580392) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 5239505895649074839560) (lf 14295916693) (lf 14295916693)) (lf 17047716032))) (node (node (node (lf 11208351879) (lf 3211569) (lf 11208351879) (lf 11208351879)) (node (lf 53328528793629) (lf 954870336271843392) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548349) (lf 936823494652878856) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 6493974566855176880140) (lf 15369789603) (lf 15369789603))) (node (node (lf 14027071629) (lf 3408215) (lf 14027071629) (lf 14027071629)) (node (lf 11342766243) (lf 7084387477402337886232) (lf 11342766243) (lf 11342766243)) (node (lf 35738222010417) (lf 1112503466699915278) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584210993) (lf 8117288049742616723476) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (node (lf 7449468943) (lf 9372026939125384740892) (lf 7449468943) (lf 7449468943)) (node (lf 1925259) (lf 936838887815667748) (lf 1925259) (lf 1925259)) (node (lf 2056315) (lf 8781587024572645507120) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 878297596123529256) (lf 18143888187405) (lf 18143888187405)) (node (lf 134702859460757) (lf 954865387127341114) (lf 134702859460757) (lf 134702859460757)) (node (lf 14363033800) (lf 7674485120582419595272) (lf 14363033800) (lf 14363033800)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 1138821) (lf 1138821)) (node (lf 88521223348365) (lf 13087637600) (lf 88521223348365) (lf 88521223348365)) (node (lf 1466519) (lf 131952939040880) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 6936696422425988169736) (lf 14698569883) (lf 14698569883))) (node (node (lf 13490135177) (lf 3522875) (lf 13490135177) (lf 13490135177)) (node (lf 12953329817) (lf 1135023667417153620) (lf 12953329817) (lf 12953329817)) (node (lf 103916399599773) (lf 720652914179440652) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023753) (lf 5903624714399380570126) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161191059) (lf 3359079) (lf 14161191059) (lf 14161191059)) (node (lf 97318121824421) (lf 837764099160358940) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526449) (lf 990873288056397844) (lf 12953526449) (lf 12953526449)) (node (lf 2023669) (lf 8117288053041151606810) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 878288799225069596) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 94569275064360) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 990890336124108848) (lf 62128917192777) (lf 62128917192777)) (lf 14020088513050675216444))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 1302559) (lf 1080971124630487086) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 1080973869248675912) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441811996) (lf 8117504215927661133832) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10773348927599102173218) (lf 125353654681700) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 9298023808194401632412) (lf 990890333708189708) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 137454927306978) (lf 6936696425724523053070) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 83418980840616371656237060) (lf 3441009) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6789194545579406164104) (lf 783712105122873372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468229559387799624) (lf 1112503467505221658) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 8121131109) (lf 6493992592248802672672) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 107212853477404) (lf 1269787) (lf 1269787)) (node (lf 16174686381) (lf 9371756729744811786280) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 1071960077420576828) (lf 14430150867) (lf 14430150867)) (lf 2089211))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 12819112095) (lf 900827140340645946) (lf 12819112095) (lf 12819112095)) (node (lf 8254906427) (lf 720650710592782344) (lf 8254906427) (lf 8254906427)) (node (lf 53332555735073) (lf 6936642381429482881036) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11879440525) (lf 3211601) (lf 11879440525) (lf 11879440525)) (node (lf 8412526040113757855906) (lf 6641530511643681980440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 1112477078420455438) (lf 12953575583) (lf 12953575583)) (node (lf 13503584176538181550126) (lf 8117504219226196017166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 954848890963263516) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 936847139521822752) (lf 1695949) (lf 1695949)) (node (lf 2023543) (lf 7674638258362913259556) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 900827138461597726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33538661720085) (lf 900815594529030190) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416725) (lf 6051162634893771505672) (lf 16443416725) (lf 16443416725)) (lf 3162371))) (node (node (node (lf 9740061028098481635332) (lf 3375413) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35736342732825) (lf 1035935129564659776) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504349) (lf 990866690986631176) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 8781370831999322030092) (lf 827491) (lf 827491))) (node (node (lf 14027202697) (lf 3539287) (lf 14027202697) (lf 14027202697)) (node (lf 11745419427) (lf 7084261378811794538524) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238779568176) (lf 1071955127135223822) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1974511) (lf 8117306064141126238228) (lf 1974511) (lf 1974511))) (node (node (lf 10671546503) (lf 878288798956634136) (lf 10671546503) (lf 10671546503)) (node (lf 97318524477583) (lf 6641584558137745408030) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 990882084149420068) (lf 14832738445) (lf 14832738445)) (node (lf 8523833435) (lf 8781641074365243818044) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129505521677) (lf 900827139132686376) (lf 51129505521677) (lf 51129505521677)) (node (lf 9002857885867424759956) (lf 1135009372222488634) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14362935448) (lf 5903624711100845686792) (lf 14362935448) (lf 14362935448)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 1138823) (lf 1138823)) (node (lf 121506840682637) (lf 131954482970736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1368215) (lf 8855301942174068244526) (lf 1368215) (lf 1368215)) (node (lf 68725987057755) (lf 6493992579054663139336) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1171595) (lf 3277117) (lf 1171595) (lf 1171595)) (node (lf 6644080675) (lf 117660831383638) (lf 6644080675) (lf 6644080675)) (node (lf 106115557138589) (lf 792710503654096908) (lf 106115557138589) (lf 106115557138589)) (node (lf 16175112393) (lf 7674512145478718750734) (lf 16175112393) (lf 16175112393))) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (node (lf 11879653543) (lf 94568469757980) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 720660606197432346) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 8117306067439661121562) (lf 2007219) (lf 2007219))) (node (node (lf 10268893321) (lf 107213927710748) (lf 10268893321) (lf 10268893321)) (node (lf 1369155863667154990) (lf 1144008874627416104) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1513271053890756686) (lf 1071955129416925232) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549853))) (node (node (node (lf 1409392645) (lf 3178785) (lf 1409392645) (lf 1409392645)) (node (lf 18144022421519) (lf 878307492533633076) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622761) (lf 806221308240166920) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703452) (lf 5682236762817187397644) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1216014782356905990) (lf 3162439) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 99517145063587) (lf 1144039659006836836) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592315) (lf 1071933685114978316) (lf 4362592315) (lf 4362592315)) (node (lf 24428642416) (lf 6493992582353198022670) (lf 24428642416) (lf 24428642416))) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (node (lf 19998916654) (lf 7084360458003596869660) (lf 19998916654) (lf 19998916654)) (node (lf 1468229559387799558) (lf 738678303241830432) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 8389566549) (lf 8781388857392947822624) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859659795) (lf 1035935127148740636) (lf 50029859659795) (lf 50029859659795)) (node (lf 8855301943827497320616) (lf 9297996775047603634216) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1744981) (lf 1112510068198965328) (lf 1744981) (lf 1744981)) (lf 17114816751))) (node (node (node (lf 1543626759) (lf 3195179) (lf 1543626759) (lf 1543626759)) (node (lf 10671579279) (lf 107214866743354) (lf 10671579279) (lf 10671579279)) (node (lf 138001528627387) (lf 806234502379896840) (lf 138001528627387) (lf 138001528627387)) (node (lf 193520556703776) (lf 5903651734897633214476) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 14026924169) (lf 3162451) (lf 14026924169) (lf 14026924169)) (node (lf 8412526040113757855876) (lf 8855139800492854706200) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 806241099852414990) (lf 17114325179) (lf 17114325179)) (node (lf 140203773452463) (lf 6493947549655459119124) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 7449485359) (lf 1080949679992864796) (lf 7449485359) (lf 7449485359)) (node (lf 1679499) (lf 1071944679626792992) (lf 1679499) (lf 1679499)) (node (lf 974935) (lf 8117414159328276348964) (lf 974935) (lf 974935))) (node (node (lf 33537319477275) (lf 1026927928028200990) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568007182266614972436) (lf 98967590010932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839151127) (lf 8117197971152999383048) (lf 5839151127) (lf 5839151127)) (lf 3260675))) (node (node (node (lf 9740205152083657170950) (lf 3506485) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10625612834976808796184) (lf 954873085252239432) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311925) (lf 1071931485487259656) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 8781388846397831544844) (lf 7852564517) (lf 7852564517))) (node (node (lf 936845489046913160) (lf 3195229) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 15503515783) (lf 711654511084814364) (lf 15503515783) (lf 15503515783)) (node (lf 11806208974138999439392) (lf 792714901700608020) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16175194289) (lf 8117360107336654782484) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143619768341) (lf 878304192119652376) (lf 18143619768341) (lf 18143619768341)) (node (lf 131403384938639) (lf 864785697058848798) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747535) (lf 1071946878650048548) (lf 7449747535) (lf 7449747535)) (lf 16980599019)) (node (node (lf 51131384569877) (lf 1026927928699289640) (lf 51131384569877) (lf 51131384569877)) (node (lf 466967) (lf 1080969475228827712) (lf 466967) (lf 466967)) (node (lf 8255152219) (lf 7674512142180183867400) (lf 8255152219) (lf 8255152219)) (lf 3260685))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 121506840682651) (lf 107214062059566) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515699) (lf 116559776055380) (lf 1515699) (lf 1515699)) (node (lf 1810651) (lf 6493947543058389352456) (lf 1810651) (lf 1810651))) (node (node (lf 92919001325703) (lf 3473719) (lf 92919001325703) (lf 92919001325703)) (node (lf 106113677910173) (lf 1135017070347386952) (lf 106113677910173) (lf 106113677910173)) (node (lf 11658900734477227950108) (lf 1112467182681440268) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7449927779) (lf 7674692288364302270476) (lf 7449927779) (lf 7449927779))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 26940786647049) (lf 7822176177757792567324) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575585) (lf 846775146168942612) (lf 12953575585) (lf 12953575585)) (node (lf 16174948529) (lf 8117504222524730900500) (lf 16174948529) (lf 16174948529))) (node (node (lf 31337759285257) (lf 1026904287253135384) (lf 31337759285257) (lf 31337759285257)) (node (lf 1071961176731410574) (lf 8855301933377975222302) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712335) (lf 846773494955343920) (lf 1712335) (lf 1712335)) (lf 9372081034554964132026))) (node (node (node (lf 1335435) (lf 3522841) (lf 1335435) (lf 1335435)) (node (lf 121508719730829) (lf 878304193596047406) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362543157) (lf 864790090944610356) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 6936768480020026228744) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 17985404941) (lf 3408193) (lf 17985404941) (lf 17985404941)) (node (lf 15235080355) (lf 13087211616) (lf 15235080355) (lf 15235080355)) (node (lf 103915996946589) (lf 846775145632071692) (lf 103915996946589) (lf 103915996946589)) (node (lf 131956832239784) (lf 6493947546356924235790) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716168319113) (lf 1144008873822109724) (lf 101716168319113) (lf 101716168319113)) (node (lf 178127595175940) (lf 806241100657721370) (lf 178127595175940) (lf 178127595175940)) (node (lf 2056371) (lf 8781442897289941483546) (lf 2056371) (lf 2056371))) (node (node (lf 10268876937) (lf 878304192388087836) (lf 10268876937) (lf 10268876937)) (node (lf 11879702697) (lf 783718702192640040) (lf 11879702697) (lf 11879702697)) (node (lf 1080978823360118984) (lf 936852084572684348) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2089087))) (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (node (lf 10551816850933027094542) (lf 1026927929504596020) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 864792845361676440) (lf 1112467182413004808) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17114521759) (lf 7674485122781442850828) (lf 17114521759) (lf 17114521759))) (node (node (lf 11745222791) (lf 3162443) (lf 11745222791) (lf 11745222791)) (node (lf 125905692598437) (lf 131954482544752) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 1112470481350590478) (lf 4228341791) (lf 4228341791)) (node (lf 62129856897071) (lf 6936768483318561112078) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915728511117) (lf 837755300651417628) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416009) (lf 806241101060374560) (lf 5436416009) (lf 5436416009)) (node (lf 16980549861) (lf 7674692299359418548256) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426501156891) (lf 1135014318951071772) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 417811) (lf 9371810772940340330536) (lf 417811) (lf 417811)) (node (lf 7852433429) (lf 1071977664975962163) (lf 7852433429) (lf 7852433429)) (lf 16980517057))) (node (node (node (lf 10134560903) (lf 3440943) (lf 10134560903) (lf 10134560903)) (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 846775145363636232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913024035) (lf 8117261023746805940236) (lf 6913024035) (lf 6913024035))) (node (node (lf 11879424137) (lf 3490133) (lf 11879424137) (lf 11879424137)) (node (lf 3154436131) (lf 1026915283241828376) (lf 3154436131) (lf 3154436131)) (node (lf 1581121) (lf 936826793187762190) (lf 1581121) (lf 1581121)) (node (lf 9372022478413690945710) (lf 6493974571253223391252) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (node (lf 7449468967) (lf 1035913684256079900) (lf 7449468967) (lf 7449468967)) (node (lf 1925315) (lf 846766893926080548) (lf 1925315) (lf 1925315)) (node (lf 1693419988264583224) (lf 8117414165925346115632) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33537051025421) (lf 1144021518340046878) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702591025317) (lf 1144013272942362676) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150809) (lf 6051171642093026263048) (lf 14430150809) (lf 14430150809)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3391763) (lf 286739) (lf 286739)) (node (lf 103914386186381) (lf 107215270019136) (lf 103914386186381) (lf 103914386186381)) (node (lf 2023609) (lf 138550008840288) (lf 2023609) (lf 2023609)) (node (lf 1794259) (lf 8781343808202534502408) (lf 1794259) (lf 1794259))) (node (node (lf 13490004101) (lf 3391803) (lf 13490004101) (lf 13490004101)) (node (lf 10805813401) (lf 1035944475614822484) (lf 10805813401) (lf 10805813401)) (node (lf 106115557187741) (lf 1112473779751305228) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911015) (lf 8781587004781436207116) (lf 16040911015) (lf 16040911015))) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10920688686960707141640) (lf 9371702679952213475356) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115557105825) (lf 936847138716516372) (lf 106115557105825) (lf 106115557105825)) (node (lf 1007699) (lf 6493974574551758274586) (lf 1007699) (lf 1007699))) (node (node (lf 10330428900450345598984) (lf 1135014318682636312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737416622121) (lf 810742502201393192) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695887) (lf 936845487502917680) (lf 1695887) (lf 1695887)) (lf 8389566557))) (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 8117414157133615939724) (lf 107214061436974) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543145) (lf 102262635233338) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 7674692286165279014920) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 13758603405) (lf 3547567) (lf 13758603405) (lf 13758603405)) (node (lf 55528894275619) (lf 1035953271707844708) (lf 55528894275619) (lf 55528894275619)) (node (lf 7084401006900703232156) (lf 936847138179645452) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131956697792680) (lf 8781343811501069385742) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 83418980840616371656237074) (lf 3285391) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416589993) (lf 783712103512260636) (lf 12416589993) (lf 12416589993)) (node (lf 5302198279) (lf 936833390257528858) (lf 5302198279) (lf 5302198279)) (node (lf 9224480056518695862450) (lf 8117504225823265783834) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 954848892238331932) (lf 12416458905) (lf 12416458905)) (node (lf 106114751766697) (lf 810740298346299432) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 990895280101228604) (lf 6107619411) (lf 6107619411)) (lf 1720444884563640382))) (node (node (node (lf 10000375941) (lf 3375401) (lf 10000375941) (lf 10000375941)) (node (lf 10805829787) (lf 1135014320561684532) (lf 10805829787) (lf 10805829787)) (node (lf 8254890043) (lf 1112470480947937288) (lf 8254890043) (lf 8254890043)) (node (lf 139652608147614) (lf 5903624713299868942348) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 7600842271574514024582) (lf 3293515) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 125905692565637) (lf 1144052856904466556) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341855) (lf 720654009127665678) (lf 8523341855) (lf 8523341855)) (node (lf 13503584177088541540430) (lf 7674692289463813898254) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103365905588364) (lf 954848889352650780) (lf 103365905588364) (lf 103365905588364)) (node (lf 1646729) (lf 846775146974248992) (lf 1646729) (lf 1646729)) (node (lf 16443547829) (lf 8781587015776552484896) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043492070650799079562) (lf 878300893987373086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466515) (lf 1144006672785539112) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 5460866824533992112136) (lf 121510330785941) (lf 121510330785941)) (lf 139654890127552))) (node (node (node (lf 747680011046158471) (lf 3244337) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 35736342749209) (lf 107215269396544) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 936847137911209992) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 6936696424625011425292) (lf 15504007331) (lf 15504007331))) (node (node (lf 14027202701) (lf 3424599) (lf 14027202701) (lf 14027202701)) (node (lf 11745435815) (lf 900803494800850968) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 990890333842407438) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129856716849) (lf 8781370836397368541204) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429659287) (lf 3506559) (lf 14429659287) (lf 14429659287)) (node (lf 61026049777679) (lf 1134992876326813724) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634058124478226382986) (lf 936847139790258212) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8523849851) (lf 8781641067768174051376) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537319477269) (lf 878300894658461736) (lf 33537319477269) (lf 33537319477269)) (node (lf 134702322458773) (lf 102266124894266) (lf 134702322458773) (lf 134702322458773)) (node (lf 117661972889752) (lf 8117206978352254140424) (lf 117661972889752) (lf 117661972889752)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 103914654638229) (lf 125355869429860) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564839) (lf 138550008840312) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 7674566185375712411656) (lf 16846119067) (lf 16846119067))) (node (node (lf 13490266249) (lf 3178813) (lf 13490266249) (lf 13490266249)) (node (lf 864779649745649816) (lf 1144030866671910996) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021037) (lf 1112477078286237708) (lf 139100906021037) (lf 139100906021037)) (node (lf 16175128777) (lf 6051198666989325418510) (lf 16175128777) (lf 16175128777))) (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (node (lf 92919941079177) (lf 864785696924631068) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953526433) (lf 990890334245060628) (lf 12953526433) (lf 12953526433)) (node (lf 2056437) (lf 8781370839695903424538) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 756690508633669660) (lf 10268893333) (lf 10268893333)) (node (lf 1369129474381430824) (lf 1026915284315570216) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12396716473473078771784) (lf 990888683031461936) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980599005))) (node (node (node (lf 1409359877) (lf 3440927) (lf 1409359877) (lf 1409359877)) (node (lf 18144022454295) (lf 107214061633582) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120639529) (lf 9298185950421209350228) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 8781587002582412951560) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 10773348921001831055364) (lf 125357412778084) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9298010295745849426076) (lf 1112510063635562508) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389533797) (lf 7674566188674247294990) (lf 8389533797) (lf 8389533797))) (node (node (lf 86321931657363) (lf 3457393) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959808035) (lf 9297942725255005323292) (lf 3959808035) (lf 3959808035)) (node (lf 1468220762757857286) (lf 990890334647713818) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 8121131093) (lf 6936714450018637217824) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 1026906486276390940) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953460905) (lf 7084387486198430908456) (lf 12953460905) (lf 12953460905)) (node (lf 14295916691) (lf 990906273405468723) (lf 14295916691) (lf 14295916691)) (lf 2089199))) (node (node (node (lf 1006706695) (lf 3506473) (lf 1006706695) (lf 1006706695)) (node (lf 87421577519247) (lf 954870335869190202) (lf 87421577519247) (lf 87421577519247)) (node (lf 8254873627) (lf 806232303356608520) (lf 8254873627) (lf 8254873627)) (node (lf 193520556802128) (lf 7674512144379207122956) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 14026924173) (lf 3244369) (lf 14026924173) (lf 14026924173)) (node (lf 8412490009117514285188) (lf 6862891440528599253016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 806234502782550030) (lf 17114341567) (lf 17114341567)) (node (lf 132507192058031) (lf 8781587005880947834894) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719399) (lf 9298113862040845713436) (lf 3288719399) (lf 3288719399)) (node (lf 1679555) (lf 936836691409895456) (lf 1679555) (lf 1679555)) (node (lf 991351) (lf 8117360116132747804708) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 954870333990141982) (lf 1286173) (lf 1286173)) (node (lf 64325524299797) (lf 1080959579624177710) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 6493884492663606050824) (lf 134705007206549) (lf 134705007206549)) (lf 3195139))) (node (node (node (lf 9740205143286557491204) (lf 3391797) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 53328528777241) (lf 1080971125838446656) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 990890333439754248) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778806309) (lf 6493992581253686394892) (lf 6778806309) (lf 6778806309))) (node (node (lf 14027202721) (lf 3490139) (lf 14027202721) (lf 14027202721)) (node (lf 15503515811) (lf 7379409283991684235292) (lf 15503515811) (lf 15503515811)) (node (lf 11806208975238779568160) (lf 806229005626982420) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175194321) (lf 8781388850795878055956) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429708439) (lf 107213927677976) (lf 14429708439) (lf 14429708439)) (node (lf 131403519221927) (lf 6862945487022662680606) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960239378572) (lf 990890335318802468) (lf 120960239378572) (lf 120960239378572)) (node (lf 8523833403) (lf 8781641085360360095824) (lf 8523833403) (lf 8523833403))) (node (node (lf 51131384602653) (lf 954870334661230632) (lf 51131384602653) (lf 51131384602653)) (node (lf 9002839869819446395028) (lf 1144016571477246010) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14228717720) (lf 6051198663690790535176) (lf 14228717720) (lf 14228717720)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 121508719763613) (lf 13087637624) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023591) (lf 8855337970971087274030) (lf 2023591) (lf 2023591)) (node (lf 53332555816989) (lf 6936714436824497684488) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1269899) (lf 3309885) (lf 1269899) (lf 1269899)) (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 139101174472885) (lf 806241099718197260) (lf 139101174472885) (lf 139101174472885)) (node (lf 16175112361) (lf 8117234003248553295886) (lf 16175112361) (lf 16175112361))) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (node (lf 11342766217) (lf 1026915283510263836) (lf 11342766217) (lf 11342766217)) (node (lf 1859779) (lf 806232304564568090) (lf 1859779) (lf 1859779)) (node (lf 2056439) (lf 8781388854094412939290) (lf 2056439) (lf 2056439))) (node (node (lf 88520954912905) (lf 783712106397941788) (lf 88520954912905) (lf 88520954912905)) (node (lf 1369155863667154984) (lf 6641611585233067819048) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1513271053890756680) (lf 1071953476324278320) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980549821))) (node (node (node (lf 2483134469) (lf 3211553) (lf 2483134469) (lf 2483134469)) (node (lf 34636831121423) (lf 900827139937992756) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622745) (lf 630578722608611336) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763637916) (lf 5903597691702104670220) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 1216014783430647814) (lf 3211591) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 125905424130211) (lf 1144039662764933220) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592303) (lf 1112519959240359948) (lf 4362592303) (lf 4362592303)) (node (lf 24428642404) (lf 6936714440123032567822) (lf 24428642404) (lf 24428642404))) (node (node (lf 86321931657349) (lf 3424627) (lf 86321931657349) (lf 86321931657349)) (node (lf 19998916642) (lf 810733701276532764) (lf 19998916642) (lf 19998916642)) (node (lf 1646665) (lf 806234503990509600) (lf 1646665) (lf 1646665)) (node (lf 8389566517) (lf 6936768493214165762080) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738740763) (lf 1080971123422527516) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466419) (lf 9371783751342576058408) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 1071971067906097203) (lf 6241820755) (lf 6241820755)) (lf 17114718399))) (node (node (node (lf 2617368583) (lf 3244331) (lf 2617368583) (lf 2617368583)) (node (lf 12819095707) (lf 1026922978950807610) (lf 12819095707) (lf 12819095707)) (node (lf 138001394393243) (lf 1112479277041090568) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585320401323032608) (lf 6051225687487578062860) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 11879587983) (lf 3195219) (lf 11879587983) (lf 11879587983)) (node (lf 1368103) (lf 7379409281792660979736) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 792711607729127438) (lf 12819226783) (lf 12819226783)) (node (lf 9372026984762366017742) (lf 6936669407425293664276) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 26941189316623) (lf 85769960816668) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695939) (lf 1071955128343183392) (lf 1695939) (lf 1695939)) (node (lf 2089207) (lf 8117504231320823922724) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521691) (lf 1035935127282958366) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568025196665124454420) (lf 1026919682630516788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1540295949585891350) (lf 8781280757807751200776) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3293443))) (node (node (node (lf 9740205152083657170948) (lf 3522869) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10625756950164884652056) (lf 109964249792584) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311901) (lf 1071955126732570632) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789605) (lf 6936768482219049484300) (lf 15369789605) (lf 15369789605))) (node (node (lf 936845490254889100) (lf 3244381) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 8486285992611741450374) (lf 774711505353768988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 806241100255068180) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507191877809) (lf 8781442893991406600212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13745439023113) (lf 878307490654584856) (lf 13745439023113) (lf 13745439023113)) (node (lf 131404458745999) (lf 1026915283644481566) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465167) (lf 1071955128611618852) (lf 5436465167) (lf 5436465167)) (lf 16980599003)) (node (node (lf 51131384569869) (lf 1080971124227833896) (lf 51131384569869) (lf 51131384569869)) (node (lf 417831) (lf 1135012670757371968) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 8117233999950018412552) (lf 6241869851) (lf 6241869851)) (lf 3293453))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 286725) (lf 286725)) (node (lf 86322065875085) (lf 107214464712756) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564857) (lf 1026937274816561236) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 6936669400828223897608) (lf 14832853203) (lf 14832853203))) (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (node (lf 10805829785) (lf 1144024269602144328) (lf 10805829785) (lf 10805829785)) (node (lf 11658900736126696718364) (lf 806225706555179020) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7449927719) (lf 8117414146134136815628) (lf 7449927719) (lf 7449927719))) (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (node (lf 31338833158153) (lf 756690505747988508) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 846758101792555028) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007733) (lf 8781587009179482718228) (lf 1007733) (lf 1007733))) (node (node (lf 31338296188937) (lf 1026927927625547800) (lf 31338296188937) (lf 31338296188937)) (node (lf 8781505959783715618958) (lf 1080950779504492574) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 1112492473865175088) (lf 16040730831) (lf 16040730831)) (lf 2072701))) (node (node (node (lf 1597579) (lf 3162395) (lf 1597579) (lf 1597579)) (node (lf 6936696433977169445004) (lf 878307492130979886) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 3825639465) (lf 8412580087702768582708) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 7674638242969750470664) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 147336437276676) (lf 3440961) (lf 147336437276676) (lf 147336437276676)) (node (lf 1351717) (lf 138551552344160) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 846753703746043916) (lf 139100905971885) (lf 139100905971885)) (node (lf 1080990369708572840) (lf 6936669404126758780942) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524453) (lf 6862972507520915324956) (lf 12416524453) (lf 12416524453)) (node (lf 1459221260487163908) (lf 792718204798894106) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1859795) (lf 7674692296060883664922) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 878307490923020316) (lf 12416393365) (lf 12416393365)) (node (lf 12953460911) (lf 9297942731852075089960) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1112503469786923068) (lf 5839167571) (lf 5839167571)) (lf 1720444884832141422))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 88521357615255) (lf 1035935128759353396) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 666607515064238088) (lf 1531963) (lf 1531963)) (node (lf 139652608213198) (lf 8117206980551277395980) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 13892706439) (lf 3195211) (lf 13892706439) (lf 13892706439)) (node (lf 125906229469349) (lf 1135039060579942512) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 693632411363393550) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574767) (lf 7674638246268285353998) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 3375481) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915460010125) (lf 7379562406379015110684) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712329) (lf 792721503333777440) (lf 1712329) (lf 1712329)) (node (lf 16980549845) (lf 8117414157129253093408) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404369013426366930962) (lf 1144021518205829148) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1482931) (lf 92367030583336) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879316) (lf 1071977669606621276) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17047716080))) (node (node (node (lf 11208302727) (lf 3457327) (lf 11208302727) (lf 11208302727)) (node (lf 18144022470681) (lf 1144021520219095098) (lf 18144022470681) (lf 18144022470681)) (node (lf 1126003273486450842) (lf 846751504722788360) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1594330349893869602) (lf 8781343810401557757964) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 14026907785) (lf 3539285) (lf 14026907785) (lf 14026907785)) (node (lf 6912532515) (lf 8855220865286147522584) (lf 6912532515) (lf 6912532515)) (node (lf 35738356260913) (lf 936847138313863182) (lf 35738356260913) (lf 35738356260913)) (node (lf 1974385) (lf 6936696429023057936404) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243471) (lf 1080949680529866780) (lf 4228243471) (lf 4228243471)) (node (lf 1925339) (lf 846775147242684452) (lf 1925339) (lf 1925339)) (node (lf 1693419988264583224) (lf 8781496952580097933360) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 51129237069837) (lf 107213927809064) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996881045) (lf 864793394579767354) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430052505) (lf 6493893499862860808200) (lf 14430052505) (lf 14430052505)) (lf 3383707)))) (node (node (node (node (lf 1161947396767268868) (lf 3178773) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 121506572230797) (lf 109964250415176) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564851) (lf 125355869274212) (lf 1564851) (lf 1564851)) (node (lf 2056411) (lf 6051252706886319079432) (lf 2056411) (lf 2056411))) (node (node (lf 110511187370117) (lf 3440955) (lf 110511187370117) (lf 110511187370117)) (node (lf 106113677893785) (lf 1080980471888609364) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 720652909616037900) (lf 139101174472891) (lf 139101174472891)) (node (lf 1108016365720846502) (lf 8781641047976964751372) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10134659219) (lf 3539297) (lf 10134659219) (lf 10134659219)) (node (lf 10920724715757726105608) (lf 783720903631814684) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953559217) (lf 936830094340128788) (lf 12953559217) (lf 12953559217)) (node (lf 811091) (lf 6936696432321592819738) (lf 811091) (lf 811091))) (node (node (lf 10330428900450345582600) (lf 1144021517937393688) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695688745) (lf 837764099965665320) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714383) (lf 1112503468981616688) (lf 16040714383) (lf 16040714383)) (lf 8389566525))) (node (node (node (lf 7158066364012550996100) (lf 3293467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 1026916381881040942) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543129) (lf 1080969471202164800) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 8117414143935113560072) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 13758734477) (lf 3178821) (lf 13758734477) (lf 13758734477)) (node (lf 55528894308389) (lf 1080989264223535204) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697964) (lf 936825696293617676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040943843) (lf 6051252710184853962766) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879653513) (lf 8412499009715336232988) (lf 11879653513) (lf 11879653513)) (node (lf 6912925769) (lf 936847139119169562) (lf 6912925769) (lf 6912925769)) (node (lf 2007157) (lf 8781587012478017601562) (lf 2007157) (lf 2007157))) (node (node (lf 12416393353) (lf 954870333855924252) (lf 12416393353) (lf 12416393353)) (node (lf 11879686313) (lf 810740299956912168) (lf 11879686313) (lf 11879686313)) (node (lf 5839151123) (lf 1112510066856788028) (lf 5839151123) (lf 5839151123)) (lf 14093884496544902529086))) (node (node (node (lf 11074117765) (lf 3408169) (lf 11074117765) (lf 11074117765)) (node (lf 10805829783) (lf 864793392365174842) (lf 10805829783) (lf 10805829783)) (node (lf 67624059232283) (lf 806229004821676040) (lf 67624059232283) (lf 67624059232283)) (node (lf 139652339712158) (lf 6051198665889813790732) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 9597722761) (lf 3342667) (lf 9597722761) (lf 9597722761)) (node (lf 125906229436549) (lf 5829873772398985314328) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575611) (lf 806232303759261710) (lf 12953575611) (lf 12953575611)) (node (lf 13503521126143398363182) (lf 8117414147233648443406) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103365704188044) (lf 8412670146501176623132) (lf 103365704188044) (lf 103365704188044)) (node (lf 745551) (lf 846764698862321696) (lf 745551) (lf 745551)) (node (lf 16443416757) (lf 8781641058972081029152) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539944263818) (lf 878304192522305566) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 5682227753418909384712) (lf 16443482325) (lf 16443482325)) (lf 17047617728))) (node (node (node (lf 1122313) (lf 3309873) (lf 1122313) (lf 1122313)) (node (lf 53328528793625) (lf 1026926277485690944) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026781) (lf 936823497270362120) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634112179769926238370) (lf 7674566187574735667212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879587977) (lf 3473751) (lf 11879587977) (lf 11879587977)) (node (lf 11342766215) (lf 774706007795548188) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 1112510063769780238) (lf 35738221944865) (lf 35738221944865)) (node (lf 7583965233) (lf 6493992585651732906004) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671546515) (lf 702645114081869848) (lf 10671546515) (lf 10671546515)) (node (lf 61027123585039) (lf 1144000075715772444) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832771277) (lf 936838890433151012) (lf 14832771277) (lf 14832771277)) (node (lf 8389615707) (lf 8117504244514963456060) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521685) (lf 878304193193394216) (lf 51129505521685) (lf 51129505521685)) (node (lf 6936804533563976614036) (lf 1026922981165400122) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14363033752) (lf 8781289765007005958152) (lf 14363033752) (lf 14363033752)) (lf 3260681)))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 1335429) (lf 1335429)) (node (lf 121506840682645) (lf 125357413204068) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564823) (lf 139649520484472) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 8117288043145546956808) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793297612932) (lf 3195197) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1335331) (lf 117660831187030) (lf 1335331) (lf 1335331)) (node (lf 139100906021021) (lf 806234502648332300) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175128745) (lf 6493920524759159963662) (lf 16175128745) (lf 16175128745))) (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (node (lf 11342766245) (lf 900814493943660572) (lf 11342766245) (lf 11342766245)) (node (lf 12953460897) (lf 1071938082557026324) (lf 12953460897) (lf 12953460897)) (node (lf 2007267) (lf 6493992588950267789338) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929289) (lf 878294296783290396) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333678120) (lf 94569275260968) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1513262256791076936) (lf 1112510066051481648) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980598973))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 18144022454287) (lf 1135014320159031342) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639513) (lf 135798813253640) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703500) (lf 8781641045777941495816) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 25840603750407) (lf 3293509) (lf 25840603750407) (lf 25840603750407)) (node (lf 10773348927598900822020) (lf 1135032459752079460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9298023808193998979228) (lf 1071933684510515212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 200119438671972) (lf 8117288046444081840142) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 163831125229602) (lf 9371729701549977747484) (lf 163831125229602) (lf 163831125229602)) (node (lf 1468229558850879494) (lf 1071941381091909658) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 8121131061) (lf 7674584212968361459744) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029725442067) (lf 1026927927893983260) (lf 50029725442067) (lf 50029725442067)) (node (lf 16174686377) (lf 837761896110571560) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 990906279244038224) (lf 14430134419) (lf 14430134419)) (lf 17114718399))) (node (node (node (lf 1543577607) (lf 3522857) (lf 1543577607) (lf 1543577607)) (node (lf 10671579287) (lf 963877535123947578) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665754) (lf 720650715156185096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401323032608) (lf 8117234002149041668108) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 10805698697) (lf 3293521) (lf 10805698697) (lf 10805698697)) (node (lf 8412526037914533249156) (lf 7084252369413516525592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 1112479277443743758) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735727) (lf 8781641049076476379150) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 9371900838335818137628) (lf 4228259887) (lf 4228259887)) (node (lf 1794253) (lf 1112503467907874848) (lf 1794253) (lf 1794253)) (node (lf 1040503) (lf 8781442902787499622436) (lf 1040503) (lf 1040503))) (node (node (lf 18143888236565) (lf 107212987695134) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025198314593337380) (lf 837768498280611892) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 6936606350433440595976) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227907))) (node (node (node (lf 9740205152082650513412) (lf 3424565) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 53330676293661) (lf 107215269593152) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860061) (lf 990866692798906376) (lf 68723570860061) (lf 68723570860061)) (node (lf 958565) (lf 7674584201973245181964) (lf 958565) (lf 958565))) (node (node (lf 792721504878035080) (lf 3539291) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 11745419399) (lf 711654509474201628) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779502624) (lf 806232304161914900) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16175194289) (lf 6936768486617095995412) (lf 16175194289) (lf 16175194289))) (node (node (lf 7895918115861830975622) (lf 878297595049787416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131404458762415) (lf 756691606870229022) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 990882085961695268) (lf 1695823) (lf 1695823)) (lf 8255135803)) (node (node (lf 33537050976269) (lf 107213658783784) (lf 33537050976269) (lf 33537050976269)) (node (lf 9002857884217955877012) (lf 900825490133680192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 6493920521460625080328) (lf 1794139) (lf 1794139)) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 103914386137229) (lf 138551552737404) (lf 103914386137229) (lf 103914386137229)) (node (lf 2023575) (lf 1080959575597514798) (lf 2023575) (lf 2023575)) (node (lf 68725718605909) (lf 7674584199774221926408) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1155085) (lf 3326269) (lf 1155085) (lf 1155085)) (node (lf 811043) (lf 125353654517856) (lf 811043) (lf 811043)) (node (lf 106115557073053) (lf 792710508217499660) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369576617) (lf 8781316789903305113614) (lf 15369576617) (lf 15369576617))) (node (node (lf 46732801122323) (lf 3195245) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716705222821) (lf 1080958479038808092) (lf 101716705222821) (lf 101716705222821)) (node (lf 6778691657) (lf 720660610760835098) (lf 6778691657) (lf 6778691657)) (node (lf 2023651) (lf 6936768489915630878746) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349909) (lf 878297595318222876) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783085) (lf 6862972514117985091624) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432137) (lf 1112519961656279088) (lf 14027432137) (lf 14027432137)) (lf 16980353213))) (node (node (node (lf 106501) (lf 3277089) (lf 106501) (lf 106501)) (node (lf 86440483642843358226989070) (lf 954870335466537012) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953526441) (lf 1112466082901360648) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 6051171644292049518604) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 1216014783430770703) (lf 3227975) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 99517413499043) (lf 126456924405862) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592287) (lf 666610813599121422) (lf 4362592287) (lf 4362592287)) (node (lf 200119438671972) (lf 7674584203072756809742) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 99516339658901) (lf 3473779) (lf 99516339658901) (lf 99516339658901)) (node (lf 163831125229602) (lf 8412526031313100505116) (lf 163831125229602) (lf 163831125229602)) (node (lf 663625) (lf 738678307805233184) (lf 663625) (lf 663625)) (node (lf 7852564565) (lf 7674638256163890004000) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738707987) (lf 85771236081692) (lf 50031738707987) (lf 50031738707987)) (node (lf 434227) (lf 864783493874843688) (lf 434227) (lf 434227)) (node (lf 5704933397) (lf 1071971072536854608) (lf 5704933397) (lf 5704933397)) (lf 17114833137))) (node (node (node (lf 122887) (lf 3260715) (lf 122887) (lf 122887)) (node (lf 10671546511) (lf 1026927929907249210) (lf 10671546511) (lf 10671546511)) (node (lf 138001528610971) (lf 806241099449761800) (lf 138001528610971) (lf 138001528610971)) (node (lf 1859683) (lf 6493947545257412608012) (lf 1859683) (lf 1859683))) (node (node (lf 14027071631) (lf 3375445) (lf 14027071631) (lf 14027071631)) (node (lf 2751782947) (lf 810742501127651352) (lf 2751782947) (lf 2751782947)) (node (lf 17114325167) (lf 1112485874513608718) (lf 17114325167) (lf 17114325167)) (node (lf 8855513644349823500462) (lf 7674539170375017906196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080563219) (lf 3441021) (lf 2080563219) (lf 2080563219)) (node (lf 61027123601455) (lf 1134992876326617116) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794255) (lf 1071944680231256096) (lf 1794255) (lf 1794255)) (node (lf 2023655) (lf 8781587017975575740452) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 1080971123556745246) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916265447589) (lf 1080962878159061044) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761491) (lf 5460875831733246869512) (lf 1761491) (lf 1761491)) (lf 3318163))) (node (node (node (lf 10268778631) (lf 3359031) (lf 10268778631) (lf 10268778631)) (node (lf 10625756967207516225564) (lf 1035937878545055816) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810909) (lf 1071931486091722760) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547813) (lf 7674638245168773726220) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845490254889096) (lf 3277149) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1384489) (lf 6641584557038233780252) (lf 1384489) (lf 1384489)) (node (lf 12953575613) (lf 792714906264010772) (lf 12953575613) (lf 12953575613)) (node (lf 1974481) (lf 7674692292762348781588) (lf 1974481) (lf 1974481))) (node (node (lf 18143619768329) (lf 900827138058944536) (lf 18143619768329) (lf 18143619768329)) (node (lf 855780697969049742) (lf 1080958479173025822) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 909391) (lf 1071946879254511652) (lf 909391) (lf 909391)) (lf 16980598971)) (node (node (lf 88521223397525) (lf 107213658980392) (lf 88521223397525) (lf 88521223397525)) (node (lf 516135) (lf 1026930677746794568) (lf 516135) (lf 516135)) (node (lf 6107586587) (lf 8781316786604770230280) (lf 6107586587) (lf 6107586587)) (lf 3326221))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 103914386186389) (lf 102266125246522) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515687) (lf 1135023665873649748) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 7674539163777948139528) (lf 16846135515) (lf 16846135515))) (node (node (lf 10268778629) (lf 3522871) (lf 10268778629) (lf 10268778629)) (node (lf 106113677910169) (lf 116561319559252) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 1112470481216372748) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012121219110) (lf 8781496932788888633356) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (node (lf 31339370061833) (lf 756690507358601244) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171361) (lf 1112492471986126868) (lf 106115557171361) (lf 106115557171361)) (node (lf 958563) (lf 8781641052375011262484) (lf 958563) (lf 958563))) (node (node (lf 10330320810210796666888) (lf 1080971123154092056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1071961176664227982) (lf 86869472444446) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448463) (lf 936845484885434416) (lf 14027448463) (lf 14027448463)) (lf 8389615709))) (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 8117288054694580748428) (lf 900827139535339566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3825639449) (lf 864793389479493690) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 8117360100739585015816) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 11610988677) (lf 3506497) (lf 11610988677) (lf 11610988677)) (node (lf 29139809902627) (lf 139651063988320) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971869) (lf 1112492471449255948) (lf 139100905971869) (lf 139100905971869)) (node (lf 126459139653800) (lf 7674539167076483022862) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11342749833) (lf 7379481341585722294300) (lf 11342749833) (lf 11342749833)) (node (lf 178127595274244) (lf 1112485875318915098) (lf 178127595274244) (lf 178127595274244)) (node (lf 1859763) (lf 8117414153830718210074) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349897) (lf 900805696709787676) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607919) (lf 6862999535715749363752) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 990895278289027123) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529086))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 88521357615247) (lf 1080971125033140276) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228358203) (lf 806225706286743560) (lf 4228358203) (lf 4228358203)) (node (lf 119861130412190) (lf 8781289767206029213708) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 11745353871) (lf 3244363) (lf 11745353871) (lf 11745353871)) (node (lf 125905424130181) (lf 138551552344184) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 806229005224329230) (lf 4228243487) (lf 4228243487)) (node (lf 62129856700463) (lf 8117360104038119899150) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (node (lf 103365905588388) (lf 864776896805077020) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027399305) (lf 1112485875721568288) (lf 14027399305) (lf 14027399305)) (node (lf 16980549813) (lf 8781496943784004911136) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 107213927727134) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 1134999473396383784) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 1071977665580089436) (lf 14832804051) (lf 14832804051)) (lf 139654890127552))) (node (node (node (lf 10134610055) (lf 3178801) (lf 10134610055) (lf 10134610055)) (node (lf 35736342749213) (lf 900827140743299136) (lf 35736342749213) (lf 35736342749213)) (node (lf 1126004372998078618) (lf 1112492471180820488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 6051252709085342334988) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879587981) (lf 3359063) (lf 11879587981) (lf 11879587981)) (node (lf 6912598055) (lf 6862999526919656341528) (lf 6912598055) (lf 6912598055)) (node (lf 35738356260897) (lf 936826795805245454) (lf 35738356260897) (lf 35738356260897)) (node (lf 7584211025) (lf 7674566191972782178324) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 7449600047) (lf 9298239962830412316700) (lf 7449600047) (lf 7449600047)) (node (lf 1794187) (lf 846766897885577252) (lf 1794187) (lf 1794187)) (node (lf 206716307161144) (lf 8117504237917893689392) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 51131384569883) (lf 783718703467708456) (lf 51131384569883) (lf 51131384569883)) (node (lf 134702859460773) (lf 900822191598796858) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295834777) (lf 6936615357632695353352) (lf 14295834777) (lf 14295834777)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1106053) (lf 1106053)) (node (lf 121508719730843) (lf 116561320181844) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466535) (lf 1135032461966671972) (lf 1466535) (lf 1466535)) (node (lf 1794203) (lf 6493974564656153624584) (lf 1794203) (lf 1794203))) (node (node (lf 11342651529) (lf 3506491) (lf 11342651529) (lf 11342651529)) (node (lf 12953329821) (lf 116561319755860) (lf 12953329821) (lf 12953329821)) (node (lf 103916399665325) (lf 806232303625043980) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175128805) (lf 5682263785514463297550) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403094675) (lf 3342691) (lf 10403094675) (lf 10403094675)) (node (lf 10920724719606218145800) (lf 810742501396086812) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953559201) (lf 1112503467102568468) (lf 12953559201) (lf 12953559201)) (node (lf 111830139851395718072385586) (lf 7674566195271317061658) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88520954929301) (lf 711654512359882780) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446959) (lf 864785697729937448) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 990888681219186736) (lf 1712209) (lf 1712209)) (lf 8389369917))) (node (node (node (lf 1089541) (lf 3326235) (lf 1089541) (lf 1089541)) (node (lf 8117414157133615890572) (lf 1026927929101942830) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8120705081) (lf 105561170116672) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 8781496930589865377800) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 112711552966797) (lf 3195205) (lf 112711552966797) (lf 112711552966797)) (node (lf 10773132748219717271556) (lf 1080989267981631588) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9298023808194401697948) (lf 1112503466565697548) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846282987) (lf 6493974567954688507918) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 3342703) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416524425) (lf 8855220867485170778140) (lf 12416524425) (lf 12416524425)) (node (lf 6912860167) (lf 936833392875012122) (lf 6912860167) (lf 6912860167)) (node (lf 8389599349) (lf 8781641055673546145818) (lf 8389599349) (lf 8389599349))) (node (node (lf 6789122479188201341064) (lf 85771235885084) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953460909) (lf 9297969753449839362088) (lf 12953460909) (lf 12953460909)) (node (lf 12470404365078758055954) (lf 1071960072789655603) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 17114816751))) (node (node (node (lf 11074183301) (lf 3424553) (lf 11074183301) (lf 11074183301)) (node (lf 10805829775) (lf 878307492936286266) (lf 10805829775) (lf 10805829775)) (node (lf 4228341787) (lf 1112473779482869768) (lf 4228341787) (lf 4228341787)) (node (lf 1144034166482518174) (lf 6493920523659648335884) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 10805698701) (lf 3178833) (lf 10805698701) (lf 10805698701)) (node (lf 6641602578041397330052) (lf 774704908015468568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 720654013691068430) (lf 12953575599) (lf 12953575599)) (node (lf 13503584177088541343790) (lf 8781496933888400261134) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846773498580074636) (lf 8855392004271011168284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 22146662478) (lf 936836688792412192) (lf 22146662478) (lf 22146662478)) (node (lf 1135041811574325428) (lf 6936768495413189017636) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8043618171440365453450) (lf 878307491057238046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33538930286613) (lf 837765199745728558) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832803989) (lf 5903588682303826657288) (lf 14832803989) (lf 14832803989)) (lf 16913400000))) (node (node (node (lf 40134926082057) (lf 3326257) (lf 40134926082057) (lf 40134926082057)) (node (lf 53330676293663) (lf 1026927930309902400) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311931) (lf 1112503466297262088) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 8117288045344570212364) (lf 1876069) (lf 1876069))) (node (node (lf 14027071625) (lf 3490135) (lf 14027071625) (lf 14027071625)) (node (lf 15503532199) (lf 6862900449926877265948) (lf 15503532199) (lf 15503532199)) (node (lf 35737953509409) (lf 1071934784022142990) (lf 35737953509409) (lf 35737953509409)) (node (lf 1657386792661942320) (lf 7674584206371291693076) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14429642899) (lf 878287699444989976) (lf 14429642899) (lf 14429642899)) (node (lf 91277957943850287122137102) (lf 9372080982320913285148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 1112503468176310308) (lf 14027432077) (lf 14027432077)) (node (lf 8389615675) (lf 8781587031169715273788) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477261) (lf 878307491728326696) (lf 33537319477261) (lf 33537319477261)) (node (lf 9002857885867424759972) (lf 102266125090874) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117661972889752) (lf 5682263782215928414216) (lf 117661972889752) (lf 117661972889752)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 1597573) (lf 1597573)) (node (lf 103914654638221) (lf 126456924831846) (lf 103914654638221) (lf 103914654638221)) (node (lf 2023615) (lf 8855274920576303972398) (lf 2023615) (lf 2023615)) (node (lf 53332555817045) (lf 8781370829800298774536) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1155211) (lf 3244349) (lf 1155211) (lf 1155211)) (node (lf 303139) (lf 1080981571400237142) (lf 303139) (lf 303139)) (node (lf 106115557138605) (lf 1112479277309526028) (lf 106115557138605) (lf 106115557138605)) (node (lf 15503794345) (lf 6936642382528994508814) (lf 15503794345) (lf 15503794345))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318121824393) (lf 954857689472204828) (lf 97318121824393) (lf 97318121824393)) (node (lf 7121298999747529801888) (lf 1071955127537877012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2007251) (lf 7674584209669826576410) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 94568470110236) (lf 10805780631) (lf 10805780631)) (node (lf 1369155862660497448) (lf 1135001675372658728) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1513271052884099144) (lf 1071953475719815216) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 139105067049149))) (node (node (node (lf 73733) (lf 3522847) (lf 73733) (lf 73733)) (node (lf 34636831121435) (lf 878304193998700596) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526453) (lf 630578718045208584) (lf 12953526453) (lf 12953526453)) (node (lf 995415378645057692) (lf 5460875833932270125068) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 1215997190170861574) (lf 3342661) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 10773348927599102173188) (lf 1135032463510175844) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564735) (lf 1071955127001006092) (lf 1564735) (lf 1564735)) (node (lf 24428544100) (lf 8781370833098833657870) (lf 24428544100) (lf 24428544100))) (node (node (lf 117108257235091) (lf 3359091) (lf 117108257235091) (lf 117108257235091)) (node (lf 19998818338) (lf 6862999529118679597084) (lf 19998818338) (lf 19998818338)) (node (lf 1468229559387750406) (lf 1071955127940530202) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 8389566565) (lf 8117306070738196004896) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738724379) (lf 1035913685531148316) (lf 50031738724379) (lf 50031738724379)) (node (lf 16174817457) (lf 837761897721184296) (lf 16174817457) (lf 16174817457)) (node (lf 8043744303020015894674) (lf 990906275217506384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2089151))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 105014032031887) (lf 102263910301754) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559963) (lf 1112477078017802248) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556802080) (lf 8781316788803793485836) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 11879440521) (lf 3342673) (lf 11879440521) (lf 11879440521)) (node (lf 8412526040113556504708) (lf 7379400274593406222360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 792711603165724686) (lf 12819325087) (lf 12819325087)) (node (lf 131407411994799) (lf 5903651739295679725588) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1677910035) (lf 3375485) (lf 1677910035) (lf 1677910035)) (node (lf 3288719375) (lf 963856090218020892) (lf 3288719375) (lf 3288719375)) (node (lf 1925325) (lf 990890335050367008) (lf 1925325) (lf 1925325)) (node (lf 974951) (lf 7674692301558441803812) (lf 974951) (lf 974951))) (node (node (lf 18143888236557) (lf 1026907585788018718) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337364) (lf 864790096044884020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 7674476113383164837896) (lf 1761367) (lf 1761367)) (lf 3252619))) (node (node (node (lf 79791760605869319544422404) (lf 3473717) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 53330676293657) (lf 1135014321366990912) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 1112510063367127048) (lf 35738221977629) (lf 35738221977629)) (node (lf 827429) (lf 8117306059743079727116) (lf 827429) (lf 827429))) (node (node (lf 936836692953890952) (lf 3178845) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 15503581351) (lf 8855148809891132719132) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238511067168) (lf 806234503185203220) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175194321) (lf 7674638249566820237332) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 878300893584719896) (lf 1253401) (lf 1253401)) (node (lf 131403519221903) (lf 837764099294576670) (lf 131403519221903) (lf 131403519221903)) (node (lf 663631) (lf 1112510065246175268) (lf 663631) (lf 663631)) (lf 17114833147)) (node (node (lf 51129237020685) (lf 1026913083346157608) (lf 51129237020685) (lf 51129237020685)) (node (lf 516153) (lf 105564659777600) (lf 516153) (lf 516153)) (node (lf 6241869907) (lf 6936642379230459625480) (lf 6241869907) (lf 6241869907)) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 1597575) (lf 1597575)) (node (lf 121506572181645) (lf 139651064365182) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653869361316282518) (lf 7084387492795500675124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51133398294557) (lf 8117306057544056471560) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 147336437276676) (lf 3350935) (lf 147336437276676) (lf 147336437276676)) (node (lf 11208532131) (lf 125357412614240) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 1112485874379390988) (lf 139101174472877) (lf 139101174472877)) (node (lf 16174882985) (lf 5903651735997144842254) (lf 16174882985) (lf 16174882985))) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318121808009) (lf 94568469954588) (lf 97318121808009) (lf 97318121808009)) (node (lf 178127595274312) (lf 806234503587856410) (lf 178127595274312) (lf 178127595274312)) (node (lf 2056419) (lf 7674638252865355120666) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 878300893853155356) (lf 10805780629) (lf 10805780629)) (node (lf 11879702701) (lf 7084333443002902364200) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 936852081955274803) (lf 16174948557) (lf 16174948557)) (lf 139104664395965))) (node (node (node (lf 2483200005) (lf 3293473) (lf 2483200005) (lf 2483200005)) (node (lf 10551816850933027127318) (lf 107214464090164) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12953526425) (lf 806222407751811080) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616360984732) (lf 6493893502061884063756) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 9961593105864873598982) (lf 3293511) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 125906229436579) (lf 1135033563021803622) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523358271) (lf 806225706689396750) (lf 8523358271) (lf 8523358271)) (node (lf 1957999) (lf 8117306060842591354894) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915728511141) (lf 7084387479601361141788) (lf 103915728511141) (lf 103915728511141)) (node (lf 598025) (lf 1112479278651703328) (lf 598025) (lf 598025)) (node (lf 7852564533) (lf 8117360113933724549152) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404224882845128286226) (lf 107212853674012) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 483379) (lf 864783495485456424) (lf 483379) (lf 483379)) (node (lf 7852499029) (lf 1071971068510322768) (lf 7852499029) (lf 7852499029)) (lf 17114833089))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 12819095695) (lf 1080971125435793466) (lf 12819095695) (lf 12819095695)) (node (lf 855787295844221082) (lf 1112485874110955528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913040483) (lf 6936669403027247153164) (lf 6913040483) (lf 6913040483))) (node (node (lf 14027202703) (lf 3391829) (lf 14027202703) (lf 14027202703)) (node (lf 3154452519) (lf 837764098891923480) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 846775145766289422) (lf 17114325151) (lf 17114325151)) (node (lf 9372026984762365821102) (lf 8117261028144852451348) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5838659603) (lf 3539325) (lf 5838659603) (lf 5838659603)) (node (lf 61026184060943) (lf 1144000075715575836) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695883) (lf 806241101328810020) (lf 1695883) (lf 1695883)) (node (lf 2023639) (lf 8781641061171104284708) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025429) (lf 107212987891742) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916265447573) (lf 98967590207540) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761431) (lf 5682236760618164142088) (lf 1761431) (lf 1761431)) (lf 3326211))) (node (node (node (lf 11342520455) (lf 3408183) (lf 11342520455) (lf 11342520455)) (node (lf 10625756967207516209176) (lf 1080973874818842696) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11658630518499585720348) (lf 806222408020246540) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 134155788370084) (lf 8117360102938608271372) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 936845490254872712) (lf 3293533) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 22542605918217) (lf 6862945485923151052828) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691323553) (lf 1112485874916261908) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974449) (lf 8117414150532183326740) (lf 1974449) (lf 1974449))) (node (node (lf 18143619751945) (lf 954870333587488792) (lf 18143619751945) (lf 18143619751945)) (node (lf 1071961176731410598) (lf 9297942726354516951070) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 647183) (lf 846773490995847216) (lf 647183) (lf 647183)) (lf 17114816699)) (node (node (lf 88521223397517) (lf 1135014319756378152) (lf 88521223397517) (lf 88521223397517)) (node (lf 516119) (lf 1080973873275338824) (lf 516119) (lf 516119)) (node (lf 8255135771) (lf 5903651732698609958920) (lf 8255135771) (lf 8255135771)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p47014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa140a483e50f9221ec1a484b0a11f01cc3ffc7ff12a61f9a7cfce6903ca3cfa4e0c84703a6159c2ac85cf0c79211e00c81d30ace156404b88471c9e078431d8e7e908f00640e985670ab207940ee863b1df100660e985670ab2026c04b8e5d00323b640fb863b1e4100660e9908f0136422c785819f013621f41f28f15052e025c72e83df079a20840e9908b1e16026475189c11a46349c011801905260944126841f01421fec3f9890312a6211c7cf82af06a20da417e8f2321331a2c17d508f8136422c82c8f0aa0731ff444f88cd919a153a4e0c097013639748458f0b0022008401d80311e2a380c1f28fc892db22bc468487d83a6159c2ac896d0c7621f24dbc03d014216544d0c7fd113e235a4b6c5590ace074c04b863b12d9117e26b845e9043159c2ac8097211e0a3c31d90ab104221f44b6c96d03ce079473d496d9cfe078c7b1487d8136025c8534821a15640e4847828905220a3c8458559012e157c04c89c112da263c4d08159077e130c28190990f8226f43a9872f086a1d8c4a2894f12c6242c43e88210802062c16d806d06fa03e44cd85a305be0b9c4c98697136d42ae287908ea153026483147eb92861faa853cf1d1cba07ec79050a586fa0bdc36d508fa052025c04c80fb0f82423a851c5b90c69428604c8097211e03ea84fc43d0129412e8258960a13b200484dc955123942662b3855f0c95425e09f8226a12b025c04c809101e9424e0b98260a117098c84586fd211d40a62b3809b0abe026432586450bbe40a2848c5cf0449423e2ac80970abe0264846c5a30a8e03d2845c263012e026407d41678ace157c0b384d30c89422619382ce88ab0efc0d98454a10f0efc22a5085881210141305083811e03d2840c8a120ff258c4b0507d820a070283dd06d014141e604f8003038141de40088af92aa22ba83ac6f30b4541ce0e08f990fe541be837809ea0e3173c31b506f8a4241b63fe889f116d41ae45e8943100522a645488ab12bd21d64a58874a0d3048c1eb488992c622223b3c7530ecd419e26d837ca0cb07946ff5063899e418a817d02f07ad407680e83d6a0c70bac1d0837ca0c3157c2ac905f8a8a168a818c3bd0e6a40c282ec1a90525416e2e3872aa0631d4c2149030a0b300840089057833e052282ac09706953e9618484011f4a212a829c23f1fbf10047ef8832a09307e473150238046004481983f3092e0b4a802d023200921ee26c90488fc71f8c43d43d7877a0f5a828c95b11bd413e29e8e6ca047046404d80972046026c04b81e903aa07b4731504d878a126c21b874707e11f863a988210fc2253c3b2504b92c62512823c753208d40de3a99036926b40d41874851926a2142824c09b078e1dfc23347e5880221f43f29047928a1d92822c1250c4a06cc76f5043914a41064a58948a07f062c81ed001129d0fd61e283f4a0771b541c05039813640861e39020a06f0c3c3b2903590a224d44a65033878a10dc1f850318eca0f54817d017128d40b60b484df04c140ae2e78150a05313441305023a04607dc803c1e11cb1401604d8097200a401a813cedb03ca3bfa812c7e31151401e04d8097204940168029006a04b401476f50238136025c7378ee903ba3c42810c4cd08bd407e4768917926a245a80ed019031120764ad881ca037206c0c449378fca24dc3875019903a405e4ad8872a02b1f9443e8400909f252c427491192c62442809c18908023e9440d4faf9f5e3e32499c935126540460f88ed682cf159c2af809b0132009401180190022191c0b3828704c1403e345841ea01b1d2c1f9500b8a9640260d48094a00f3b5c0f88e48a00b400c72581db1ca9400e0f281d71dd140063f088209fff14f470e4ffd878e1d6c3bf872a87df0f141f743f3878a0fca7fdc1a301293fe6488896310353fde48889631095239e4b188e6870714f46eb43818702104c1c14ff58a423fc40944ff3853e0bea7f8c8b3102724ac4094fef8c12072a1f6c3c507d93fb65808ba908e22eca7f5c3c70efa11927f4c3c708bd3f9e3a287a09fcb043c0e54fe38a22140420f4fe1923e218e4a188b086df0dbc20088631fbf252c44048658eaa13243d5836f12d224d44324fdd8f661b7c2b2864482cf05a40b386470ace00b27edc03b01423f661cb87f512aa21a27ebc4411f113f564a988569fa702843ebc7f70fae22c42914fd18ff23f3e49588fc9f9b19dc2914fcb8cee010c29147dd8fba217a7e4c19b02913f1e0218523056a3f1645a8fc39206211a7e0c95510b13efe1af80ba9f7b02ec7cbcf9710b13eee307856a9f2700ec7c980a09f731e3c35d4fb780860c0c7dac53f00ae01d27d9c359066d3ec62ed8faf8e1e23a47d6c95b12713eae4a988b89f531ba435b4fa7880221c47d2c96310f93e8e42b89530fe53e8602e80ba9f3f215c19b4f9d8fe63e6e4a987fe832b065420f4f9992a620927cbc95510013e5649189030ff53e4e1598f918fee21164a1884487ff0fe41ff84f29f1f188c39c87909213242c4844f8d8b4a176a099c133027600b27c5c5890dc13e263ae82ef083d3e1e26c877f08c50b1e2c680ca85770aec163802c9f0b12f413784f69f071d6c36c8f8185ee1a32612c429085e30927bfc0a9051608ba7bec3ad1ef702a41a74f7986560c6420f4f77884611ac2784f758cbe1a1a3b0c7530ec1) (q (ReplayFast.packedGroup 6 0x2e0c79551d991be47628edc96b106b242c41a51d9871215dc2be91d723b215d4885834b06f6477427691db0456477e30790d0a3bb07bc0f98e88a3b72c4c5768b190a2e09b421f8acea3b33dcc8638e8aa3af3d248638e6ca3ab112475351d19e5a440478251cf83b239828e5c2312215470e24081c31f32224a8c3c53f0a41436e2be85771e5a44f47824bf9a39e2fe25c1c1d90a9a436c87c48df8afa15fc2bb857511be1ae448d892112a624ac4128899230e025c2b88b8319d233947698eb30c064424276823122423a640f5913d09023a9c222820d039e461631d8029022a1e648c24b838d7224844958899123a2554434883b1236254c412857d0aee15d48e191cb1706442411882592242474c27680cd23a1474e0ec81eb1db94746240827908923b740bf8e06970713b42ba854d0736033471983031eba01345c1823104b23cb40ec918f0382121413c8f0502020f340bb821f02912e0e88387bd0f7e30b45c18bf904d2473e0548b48a39715f42bb85751e96442411882591e1e448477381df2279461e46f86b91246240c3fd857f0aee461c72190f91d65461e46f86b91246240c3fd91871236254c41285770aea1534884823104b2472c87c8e6103b2435a8e6c54d21f239840ec913d0382121413c8e5302020f340bb814ca39739b478781e320f1461e2be85771e9643e474548df8afa15fc2bb85750f0a237c2b891cb1da6180c8c351cb91be1e148e151c98cde1ada8e1c5710afa15dc1c485750c0646f431d86351e96074c10f820d1e0a3cb408285b90afa15dc0668e331feb01040bf853f1fe9237e3c2857d0afe15dc46f918d1da5237e8e187850afa15dc1c485750c0618ec31a91bd11be3a2a8ded1bd04b2442246fc3890aea3d2c27690f90ff6240c436839906a2237c88551c38f0a15f42bf85770aea155c8e48e431da63acc3d981ef2386028a8e4c7850afa15dc8e4918d1d1547262be8577231a0e242ba854d1e9613b40f790f90ff61fcc481895310da20941cc8351221608c412c90d71e5930c629086230b3a30c28e3c25921ed471648e895511a1470e3fd890310da4706378913b8f9644ec36f51bf86a20e628dec0992212097c8c151bb8f0a46328dcc09b049643da407c7e900f72554407407980f6000403c51b78a8a17ca8dac259045546ce20a8516a0df00f431d863503a616e483751b18ada46be2ba905f8dfa417a8d6cae117ee09b45bc51ab8dee1ecc2d191a98bc219128d3c9431021469608281c4a347410448351a1904a467e4a988aca33b3f84290519b920e23ae4a588eaa333032c00d81d1232f0f1c23051958202464e23081d0a3231bf42d1518f82fe44f413c882512a620e28c6c7b323171bc43e251898c0618ea420c89f1081461e88487b30c761914106817304c213443e45185a30215aa8c1c6030f6618d4322875f0b6217343e48517080646042b5851b0e563fa43c151818d5e1ab4395510b8132442a8bfd10d0892217441581c2a2fb04140e28473025d45ee2378338a2f3003c00e917786960b4a848c4370a2d237e12c9090903b207446f51758aea44228b9c359073145c62ba914ca2df0414093516d805215aa8b5c177029545a63dd864aa2cf1c5438f87a0a2cb1bdc8b1c7b30dbd45864c882891349457e37b915d86962c728adc6f722b31ecc3e651578efa11828aac51b0e55454e0bb8070a2a30e64434914f92aa43d28a6c6f320bd452e1ab8398a29315b43049070912b255444a5147977211ac5d75145887e145a8a1c449221a120442b8953112541e62a69078a2830f840a7513f9faa246a89ec54d20f944ee1a884e3073144e63bf8460a26f1bdc89ac56d20bd44ce2228338a26316e4317512f92aa2254893512d84b24402895c92b113144a635c892112562264893c4490901449644f87fca247078c05151218c0615c488fc21f20e1447637887af0dbd20f6495883ca22f445c35c511b90d20e6288cc85712a6219a88bd0d9123523e64aa88f8a1fb003c00e90fca22b1bc43e6511387320d44888c6f10dbd443e1a8910d88920ce2885c0cb00c203fa884c60321a1441e301864aa20b07cc3165103813644060878feea1ff00c486550fd890a0f3487dc34b059d43e60f780a2a1ef043c30781caa1eb247435c50f380620282878c75f0eb6193a877c5550aa243b63af875b0c8943ae1e682d4a1d300c403a50e786a20ce2872c50f0f91438e0a58499029d43860eb90a7020a41ca415c92b1055437e2e782210c71437605190db8fe643664a9882521af11240e150d587c60b527efc6f90dbd05760e181c502ba3f7c12150d3849e43463d9864aa19f1e543cd872aa19b0a941a450799236248c4a98903104a1fec83c50cba17a0282863c78f218d432637887cea18f07ec862c6b91f2a028a861c5030a26107a860c5530ab242fe1e583c9005942f67ca86b8a177138c3e450b98f0a1ae285bc5cf0bd942d6481886ca1671ecc3e250b1849e191a857c8d7120216542a6862aa15b00f483750ab865e068404a50a7807207a404f4f9f85c23dd24e0c039014a3e5435b487d9206248a324c64d0aba1922423c76b0eaa1b143d3445f878a04f421d83f080430f1c22f40198042211c00c81d31042422c2b38559012e18ec7cf819f0525008604b908b003227047cf884710fa074c41080110042) (ReplayFast.packedGroup 6 0x240c4a1892310da204435b866f0132180c3db87b10b9e08943b188df07320d448cc48df8b7213b423c8d5b232a04ba3b1c09907123bac276839907360d4417e8303019645e4779415d8afe15dc3b1815d1d96237c86e81d30aee15fc765824f01aa38ac04c803121fe02843c287fd113e22dc8888f6d03ca07dc79290f71df944462bb857f1d96035471586030c72443e2dc918691bf15dc0ae87630afe3b2c46f90dd819e3a0a46fc5770aea15fc76580d51c5615f47b790ff01461e143fd890310da1ecc8698565238105763b1857f0aee0574887824b1d4e237c0e981e303be079c7218e991da215c4301907091bf15dc2bf824b1d4e08c42a688df21ba3b4246fc5770afe237c1258ea7046215c410c91890f0a1ae448d8953104a44f48908e9891bf092c753823111be390a887c57f0aee05742be8ed30aea4424768878f0d72246c4a9885723be15dc2bf857d1da615d43d990d10aca44448878ea6a1bb1e3c88b415d82ba033c3b14915929624520aec763049e057246fc54d21b905763b1815d013215dc46f917522a7074c8a98e8903ce07e473090f71ca5454e0e981e303ea07ec8df50fd913e21ba46fc76301aa15dc0ae88df1bae45d48638e3091bf1d8c8e391e10aee057404c83890aea237c87e4b6f801e2dba46fc5770aea15343c78e890146434c3fd87f30c1e240c4a98f2b22a6217c46f51e1a2ea057287ed0ff0d7224744908955125621a444c839907360d4417e8303019643f473a51c78ec60574896c4e3222b1ecc88a415d813215f42bb8e8b049e431c7b9815d03a6078c0fa91d082bb15dc2be8e8b0aea093c06a8e33006202843fd890312461adc33787f7128620443fa89550fd21fcc4a9882510da43fc8638f7301320e240ae839907360d4417e8303019645e47ae4b7d8b621caa0aec57d0aee015c6dd8dbf04c615fc2a684e309d211bc272847916fa05740e28301020a01c47828177042a0a4a5becf2d04063fbc14991d1020205dc0934763a25a15dc2bf87631d963d0c2be857516fa074c8898f6d0c0615c48f082591e4a07548388efca227074c04c81db03da3c948e38efc96fb44b42bb87630afa3dbc2bf8ecb0a9a2df4118825f04b23c948898f6d23c6479435c891b123a24844a98955125620943f4886911fa070489e862f0202000c0038efd0b7247a4025838923ce0e6c0bb8303029e3d5c37883e10a2e2fe28f1c5771eda3c947a1857f1d9615348f186b912362474490895312aa24ac41287e911fa07043168003000e09dc8f391e9819a38aa8f3c53f00e5478e3c2857d0aee3dbc85dc7b32175444e3b185770afe3b2c5be82591e4a08c489691130f0a1ae448d8953104a44f48c1d1211df9444e89685710aee1d8c2bf8ecb16fa096412f80990afa3dbc1c4857523052df689685770ec6478c7b685771e8615d42be8f6f0a9a479435c891d12422554495886911fa18b43d9864b0aca2df4137911296fb15dc2be8b7d1edd47962bb857d23763dba5bec6f115ee02a45be51e38aee15d42be91e1a2123dba896c5770afe1d8c76580991e863a0c8f081d303ae07a40f88f251dfa44b47b651e18aee1d8c741857d1ede028c3fd91c39206248c898d1bb0d7124e649c870ea253112486dc54d2385237e4128873838a002c19d4763a262237c2bf85770a9a1d8c2769129046221cc768878f03e61ae448e892112aa24ac41d889911fa1214240862f079a16e486d91d51d3247760918278a3ab012c102810f02a1436e2bf857723a921ce894857704b221cc0ec81f31e5521ce8948259046213b42bb854d21b646ec35c891d12422554495883b10d2226447e848122a621cc31751d98892381a439c4ed090a1d04240857707320e6c13c8123019a21cc8938e0690e7109426082df077a05f418183d910e6256c43f8401089234ba86dc4ed0afa15dc2a68f731e5a1e3c35c891b123a24844a989551256209441d889911fa436c0e084850c5e012c08083cd0b72053c8ebc17704f144a627680970afa15fc2bb8575239a44a47688ed30f1e1ae4490892b113212043d9864b0c1e47528e6c1d303b207ac0f991bf9e5643dc781512989da025c2be85772252183c8e691d70d7224744908955125621a444c8481088a074400d91bf058d475e2bb857d012e44a430791bb239b13b42ba8f730f1e1ae448e892112aa24ac4348899073212041a884450196006c0e851298aea15f42bb9129239a15dc2be91bb225313b47b98f2d0f1e44a28e6c6b9123a255443484ed0f66192c2b29112a2a7112479550d7803a0b4a5b7c01d059d1d8e46f857f0aee15347a48eb30f1e1ae448d891d1242254c4aa892b104a1fa444c88fd0ec608c412c8f0f03ce435a3b1c5770afa3d2c46f8f492262025c2ba89490ec6120422491df1e1d25260e981e703f23c3c87b8ee68ec715dc2be8f4b0f6613942748d5311be3d2489885750a9a18bc31685b90c96183c30691530cb2241c482894b12c625244b087ab16de1e845b6872d0ec5454e2bb8f0f09ca13a42bf8eb3019a384c02b8d4f1aa61534114804b0892120c0ae81c5079a0c04080800322a6053a898c8df0afe15dc8988e43218e3b42898c57711be475c8ee84ed0a9a47641188259045647843c786b912362474490892312a625544958903104a20ec44c88fd0ff644c48e651e19d12))) (q (ReplayFast.packedGroup 6 0xf429d80930116148c33786b30cee12147ae83cd0ec70d2c16c464d8c9a15fc3b1857d1d9e05742ba91710afe19343b1815d1c8221b40e98dad1d9a07c40f281f71d623a948dc8e969b5b15b4301863b0f0a00f4865486d8afe19343b18e4101461fec48189230d721e14436857d1d9e05742ba87b30dee44ec2ab914c8ec715d40ae876303a60374326857d01a636b4837911721eb43d47358e5f03b63a1287ad0f503ae07c479350f59e8a0794786506f9d0e3dc40f88f469b5b057406c80d30aea1d8c0e9864d0afa15b430186370c761e148d58e8721fe38ba6d4c7e9170725543fa4b499b5236b420f476382ba034c0ae80dd0ec619340ae83890aea2d248af91b5170530c62dc85f2969315f42ba8e871ee2028c3fd87fd1206227c49188b70d72417c2be803d0dfa30c429f8b488ec7057432686030aea44dc2b6857d1d0e028c3fd890312461ae43c2876316930364717491d8a7641ba3b1c53f20dd19363b1815d01d21932437c09b21ed20461e38f868c9b15d42bf815d0ec643d4408857d1692440407787b30dee46542d1853b22b6138c14490d10c9a15942eb91650db60d44340857f073221a44378955113e247446086b90a6e1e3c02b8deaa32b1bdc3d9855521a2464e14487cca203074c2b68603235618da5a4c1d31c8e078c0fa81fb1d563a7476a809b04964402495c0410a9a1704317852111fb23f449588b292c3180c31b48118ec605742bf857d21ea20442bb82630f661bdc8c9828905022d245b48b5909ca1d543d5896112c6241432c51938dee1ecc131915b051e0a445b48af715b21d54265815922fb1eac8ed8242902320440748e46a2f300f405248118a9a03bc86380a31bda3b543f987f721fe00c42b6860312a6250c3c28635104a20448c485b9042a080c74e917d1d5545d61a89142a2bb1e3c35c5139a33a1ae242bd19f10ad43d60ae80dd0ec520ee3da837b0dbd118e1e384d708c51d8e0ae857d0afe15d43b1883b21ea44e48ae91718ade45328aed15d03de07cc722515d9d6a07ec71d513983a6445c0699111a22207bc0ec81f31cc5445e30782590132072c0e6864b22d20f2c89c5111a22207ec0f38e58a22339bc0f18f10a1eb43d40698eb703e63b5287ad0f51e9a07ec73850f583de07cc746483b83a615b4301863b0c6e46ac41d4fe593ca282c1c58a029077180c0e98fe503de07640f5883b19e2391c7558e9d012e043c7f781cf04b6455a41dc60301a60264732883b1cad3f963018eb71fca034c7384fe58132074c0f181f51e263bac41dc2591fc91d8e0ae883b0ade45c43b150a38d0214da846c86907352fe61e38462907705743b190f517f2428c1c485750dee42343b1815d0dee1ecc41d84ed0aea155c8b283510f8a1e148a850a38712428a87ac76302ba43d42b683890aea1bdc84650f5a1ea05743b182590462180c2b683890aea15343d991bd0dee19143c285a30bae1ae406c80c70a76246c4918f8b12a6240c340882511721fec29b80a3000e015c0e08dcca1eb45d43b150d98b9e18d283cc72b2302146c2b5483b8ec605742bf8389107641e45fc90a384b208ac8af50799c76431c75a4bf9871215d45c1c7b30dee192c307822b22b920ee3b1815d0afe15d48ba883b170637842b686f70a8e168a5c1c38900da03d241dc2310ada0e2412c8b8310761ae449189030ff603640518dce907715b441d4b838712153441d86b921fe246c86c8e58907715d43c291bc8ec705743b190a30afe15f441d856f235d22661e6814e907708c483c883b04b22fe241dc4ed0a9a08ac5c1878f0d72246c48e89211246254c4aa892b1206209441d889911fa1fec242862f01460f342dc8e65227a070472b810123ae05325c1ce8d17063cba83cc2311d6e39c47a682590f1e3c4c83c86b8a1bb25543c290f4a18b20f413c50a3a36205723b1c15d0aea1d8c2b7905e916313b41cc47638ec615f42bf88b117f3391c8638ed491631d8c0ae857d116215d406c80990d72431448e89211ce232ec6ed8955125613b4434889907320e6c242835105fa0c0c1e680cb1cf2003c00e80690dfa151416a86a90cf61a32458c57501b202642be83890f1e3d347468e3509da028c3fd8903124621b435b8399073619bc1a882fd0606032c8bc8f5e8ec705742be857f0aea180c325876301a63adc27691110d72247c4a188b121ba15b42ba86fd0b462fe429d87bf006e428c290511181a6180c2b6857d0afe1e1431a863b0b72087c1068e9d1d5604147fa90dd81ca37b23b1c5750c060574325856d0afa15fc1c487631c8e3adc27680a30ff61fdc4818943124621b440886b90d6e0e6c3c286350c7616e43db87b10b9e089474e809b1c8e00e417e866f19e20d2c23081d10026009c08082d3025e0ab476047638aea057406c80990afa1d8c35c891d123e24844aa8943125621a44588899218a39c46ed84ed090a0e641cd83cd06a20bf418180cb1cf2003c00e82d50cde00dc46fc53f0a451d8e2ba815d01b20264301864b0ada15f43c286350c761d8c7388cb71bb61edc3d885cf1cae08948c985b902023fd23b1c57502ba180c2b687850c6a18ec06c80990c9615f43b18e1718f613b487c87b70f621fec2e78903044a21b41cc83510196006c8c947638aea0574301856d0f0a18d431d864b0afa00c405187fb0fee) (q (ReplayFast.packedGroup 6 0x2344412cb83013d1ff62a085968ec715343c7862c8d2f015c874464d8a8a17c2230c46110da15d432686e50afa3dbc3d98da51b421a5c12790d10c92159436f87cd06f21b862ef90c28d2f118443685750c9a1b942be8f6f0f6636946d083891e86217c118825f04b2097406080c71e4a1b7c37085650d5e1a2c20f87fd019a38ac34b81db03aa460c7b6469788c221b402b864d1b4236942be8f6f0d16107c7a185750dca1ecc412878512463f9c3d087430e8e2b548c78efd034a2dfc02586450d2e1d8a56ac57d1ede1ecc37284e30f99248e2be8f6f0f6644843e68efd09c6463a412c57d21663dba3fecf430a9a3a0c07f90e103ae3bf40518047215606843fe87f30a76227c4a988b7104a00f48568523038216e433b8101029e0f847ab485f8aea1b942be8f6f0f66217c36f85650c95217e1c485750dca15f47b787b31e8644247b691131fea217c0668e2b00ae0d441bd918b0c9619243e6860d0bae145c21e87a115aa1d0c44f87f110c20cdc7db82951eae2f3c02682d290bf15d4741834b01fe442c05183510ff6240c491885f0d760cdc3378295052e3d5c024832705a53fd62be8f6f0dca3f5e3c290b29f5b10043878fad10fd0c962a6917e85b30c9420f42d185b200541684fb58e861e827c3c51717eb10dc21f8148979f029c1a383e3064a0b525aec253083d1816302872a92930cbc20f49018c8a17b43068fe6910f221c0f791ce910f39b40f18f0e90b31f744164641880222ac44344618c820354067824f04c6118405980990c9a1b941c4857510da454c2be88590f6643442b2860f069620ec7f487cd051e0a445768b23159e2c440ac84c30eaa45f242cc57d071215347b98e8b1c661e3c05180310ff61ff43fa8903113e2554491885f113624043f486bb0c5e19bc2dc885905fa0e341c88303090a3d741e6834b066e0a54168485980ae01d4038853b104f05dc2f947ad92aa209a320c5770c821ecc2be84610c9a1b941c4857521661e143d680cd129208c412f8259018e1b7c37085650d5e1a0432287a11fce175c3a387430f9a138c28b843f087a17cc29d8859117322e40f381f31e1d22e67a481d91e5521662bb8859071a22e470391d921b522e602b85371172254c3f3803700e925262ba864d08c215dc2be86410f5a03341c486e521661e143d980990c9619242b2860f0c1a175c41d86df0db61e847f383510d021d1c3a187cd09c6145c21f843d0be614ec42c91cd12923d2242cc57710b2450c70348598aee015c29b88bb117225544a9885910ce0e4c1819143066e3c5c14a804d05a91eb61c486e521661ecc3d6825f04b2031c115911106962c341c687cd15f610f428b47ad8132442c325915306f6183c306834b1fd208ac3d08b1116462bb4396875509961dcc3d68b1f15e3259c570d0410ec119062be857708c23dcc7a581f309da1e3c57086408ec715342eb8ad5113e1784417814f02020702320c57d0aee11847b98f4b0f1e13b40f9864d0ec6033471980571b821b945ae860f0c1a2bc43d08fe70e2a1d1c3a186410c922f3c35586a105de1a325e7c5770afa3cb404c85750a7617944958f050096053c00d9175019519063078f2d0c8217a42f6853b02ee00dc039912f0fd12bc62bb857d0c1e3cb47a581f309da36f437283890f9e1f142698f870a2e10f45784b5d8afa15dc3268f4b1ee636f437285750c96191c3db87b10bae2d743df87a11fce1d1c3a185df16fe14ec2f2892b1e0a012c0a980a923592dfe2f986ab1fae1a825aec0570afa15dc7a58dc10dca0e243e78517087a101c56a889f0fe22de429d803716ba01d4039838d04da0dfc5bf4b5d96ba02a46054b798d561aa4333868c95ab24944608ad495e311248a1838d17711d8e2be85771e9607cc27683890ec521b6376864c88c315d4301886d01aa033c32690d30aee15f47198e8b006202843fa89550fd23ed41c6846095ab1aec33786ab0d4614ec85144618afa15d430190d30aee36f4127864b0f621edc04c8ad5040611840e64ad58aea180c86985770afa035471980cf1d1600c405087fb1206217c8868f2c90db21b4301864d0dca15d456a87b3221242cc6d686450462096406387850f321e4c3af84630aee43e4578906f1a5a17748c04af18ebe15c46a88bcf230202a42d8863695ab21b404c85770afa3d2c56a81d303b207ac796825923a12b562bb857d1e9613b40668e330aea3fd43c28ad515c308c412c91291e592b567198f4b0c06441c32387bf15aa2de45fb826d15c2179429f8bf495ab180c3238571015218dc5a38af104da178c56a4ff58afa15dc2b886030c6a18ec2dc821f041a3c1479681051fe921b643685770c06193437283890aea1ecc88490b31b5a19141188259018e1e143cc879308c60d2c87b90f98ebe155c0e986370b62173c8c091d31aa143de2bb838901fe2f3c27690f721f244a473050f78aee1fec481892311361aec24084850cde0f3422486771e2e012419382d8979f3c3c22490db071e2f3a837c4ed225136b63d99109018e1b7a436c3890c9a15dc2be8e8b1e9613b40f787638aee15f474580ff01461fec3fe8903113e248c44d88b710da36b424286bb079a19bc33b8f5d00920c9c3b14dad807a1b943c286b30a4e16e43e787c50be61edc0d6851690db3a2c05187fd113e22dc3fd89031136) (ReplayFast.packedGroup 6 0x46ba8fcc1f7007202928fbc1fd235947d6307893aa3e717042934b85a3ca2e128f8d0250e1d47be3d987caa3db1a0435051eb8d0214e28f2d125119a47862fa893a970b24bc7b68b8523c207948f1419d809e06728f0d1e122f1478e1258f24a3c31fcc8e7c24b23b63c925c2cf6f125e3db46cf8da3170a3d848f080a303a6473a8f0c35f0ff61fcc43e90b5125a3e6c35c83970732447436680bb017a1e1c17084bd08561ea402c880b12cd476e2fd887ea3af17ec8d251d18d9a24b445f4b859ede24bc7b68b852275473e0f281f71e4a21bc77e51cd821e072a5c2cb850ff61fcc43e887f0bea17ec79281cb021e3bf40fb86b90c321bfc5ac4b8583a62e1407691c19c5630b6018809e970b074c02e838904c6367c6d187fb0fe621f44968fab10fe17ec2fc85f71e4a07f477e91ab0d06270435c87370c321c3c81285150dfe30b45c284bd09e946ae36585390f46175c324492fa38224ba4adc7b31f1524be8e6892f23563d82497c95b125d47068e091b0a39b24bc8e091c79d96036c0ae8f60a38315fc497d1af125e1fcc7cd91b1046246fc076919fa33e3d828dfce2b237b014c05c492f925e46ba89dc0ed21e638aa497c92f227646ae37491aaa37319ec344866ca2773d8489d91b91ec21fcc0768fab1c56014c2c48f9ea3733d843f98f9b1ede036c0768ecb236b38ac029836901753e3602980ba925f3e3449791b1849e3b2a8afc1cd1e493e364978ecb1f1a445e87980d51c553e364978ecb222e3e343fd87f3224a1f748d88f6f01aa38ac8af8fef0c12073400d844521ce0b1a8afcfab07123c948da835106f63fa48af8339036e23328dac58d058e01447cfc6031f3d46c63fd887d0c2a098c35c86b70e6e0d64454c92d216a0e641cb86cf097e10ac3b584f311521e42497c92f235f00f4050492f925e08c488b87f31f36467a8d6c10f029524be7c69117125e46ae4558f6e925f180c1af91ab0c961e8c88e8929125e2e0c40480a1000202ea8d5c5512306462486ed0dd1001467e1ab80bca33b0d5c19c5199864e02528cac64b231f1dfc26c9196a30716247b7917f86be3e828bac0070171457e04e834b16222bb40dd887ea23b0d7c3674f8d84063c9488e8f8d0a9a45d4374915f22fb45947b7517592b63d82194c24f11550c5e18b8329083d45a61b48f6ea2cb08c4455515780a61fcc7cd80baa23b258c7b0815d1f1b3e3488e80d51d9544764b18f6103a6085477e8039014a1fcc7cd87fb0fba44261ab90d3817642ae0048336a0e73e6c811c3571f41400e408864a9f1b258c7c68f608cab242432a4fdd91b61e427c6c1d3042a3bf401c80a50fe63e347658e2b042a3bf401c805703a602943f98fab224a23342fa824f0b163e7e32385d70a7e14ca7c6ce2b1eef3e6c0298f7586ae02ea4b1c389222e256e06d857f1d95256601890d292ab00f47e94953807241ca3fec5770ff9252e21b9022928716247ee483b8b1a20ea4a0c6af223924fe02390aa927b16248b2493b8b12434249cc58922d1249e3ab8f9e921f0774801490b8eae3dd2343c7570d0d176e3ac85da92071d647c647658ea61d923d4c7550f511eae3aa87aa8f4b1d543d247a78eaa1e9a1edc3bd07b50f561de83d487b30ef41ec48f589723dda464c3c722ad22ae2c49108912322ac44848559156215241bc8ab106d208e4558822913f252c464480b9296202a3efc89f0fbd227644f889c90c3227c4304849913e2122417c89f105d205e44f88169013227c40445af92aa16ba441c95511051f4e4aa87d29087255442148c592162312477c90b11dd238e48588e291e7256c49c410b92b6042a46dc95b12b1222e4ad888a9063258c418489b9206226a3eac9430fa922f64a188bc9187254c461487f92a621fa3e8c9530fa123664a989268e1f250438748cb927e1c3a464c93b0e1d231e49e870e8ccb243c332460191ea1802462c8f30c0116be46d85ae918723642d7454f9192153a442c8c70a9d220e462854e9103232c2a7487f9186153a200c8850801206644184009017220420047d990fe10020b2c81902c9042e405810a801b1f6400647d38fa600323efc7df00191f6e3ed800c8fab1f5400647d18fa200327d0c57f1f41211e26488469fdf026c7f741cd813607320e4c09b0391073e04d81ce83a3026c0e842c781320b1a065c0990195119e1e3846688cb0f1c23241cb8136072a2dbc5190b6d02c604b80b0822f0f2c08b43f1878a0fc27c0c75d1f011a363ae868c8cdb146c33651718b7218da839c1dd20e5457e0e982151dfa00e4839c10520e602920cec41f033a0f840a4515b915e1fa2889d1130a41454e19082d28c0b181c302514d8cde0b4a3fac7f51001450e0bd818305be414a88bcf6101ce3a0c88b913b81b63b2a894c5510aba18da496c903125942c62c5860321610a9e1538126a22f3d840768d9f1b4638ac018853f21fe44043fac9550fe9444e0908072a21b013c169510180ba1fa440088bb00e601d405c80bb0a66056c26382df21a543fe01e86771fa51fd63fa80a0a1ef018c87b50f985fa1a0435250f780ca107a870c9550fea028a869d0e900e63e962188fa4a1671e1433786bca0df1e147fbc5f50c693fd67fb8308979f19dc56ac5231fc21ada42fc53d007a217c2cb492380e61fc644f87f090db175c0bb85ea90bf)))) (q (q (ReplayFast.packedGroup 6 0x118495cc2e125673fd449350518b4a176c2e2905111d14ab68c7864ea55717ec11a91bf0381455e08081288feb3a0c01e915700ba15fc74181091e861fd47b681f101664a2c04f8f250fe61fdc7cd88631f4202e4118860f25564ab477e91cd008e068c2b992b30b72051c293866f0cee3d5c94b8327256f007416a52b38346011c087860f1d061fd47b681091e8607c404f87fb1f8645a40a783cd25663d5c33b829705694ad680a884b061d4ace05981091b42369494b83eb003e4ac61b48f6f255f46047dd52ada55604247a18e830fea3db49458f2500ba07c404f87f31f36183c2bf80b904621fdc43191a722ae02cc08c822f0396006c08085c123e604a433b8177252e3d5a955c109255302cc07b52a7834a064c20f51579d0604247a187f51eda07c48ab52a583a23e8e222833b1f46028a8abc53b00ba15fc0848f431b3e368c01e90ad013e1fcc3fb854b1f363eac3f58e2b22ae02e4299853500e608e411d890305ce4a8e0c292a18c8223c294fcf9701794a7611880b8a537011c7fd5299830209e42118126a35b08248d652978092025418f80faa27b08d489e80b8a52b041409452939dfa4a460878047251f173c0d1814aa51b45c429051698bba16da3face83007a1fd402e857f22d14a2e02e857f046a075c91dd23b017145a67d080b9046245a2944c6c30d6d4a1e34086a6a2d322ac8b44fbb81363eea942c8c90c794a0e26b88c8a503156c323527f80a601ca3ebc7d7013d49f60bf8072a4a304247a18603017208c411a9250a4f719bc910527986ae457a229c44f08a63eb293bd06d23e549d601e924a8bdf175c2dc85eea4e71fd47d05271857200b2937c1490e9a052a936c77d08c549ae0a4814b0e9a0fba934c24b0395499e29a83510d021b72925d24b01412e1614b8b84a4cb19bc2915263804e0b4a930c3210d55443688683f0a4bf175c29941538a6a41ac7d0414d82a6004c0a6525d852e3d5a5c3c24b170d496e9268efd0afa043c792925983ca17ec81cd039013d495e33692558d0214d2929c4d5119149468e68f249247248c460524f9b52027a926c1f70b8242b2925d0730fe54926306872aa48f170409452459f3a3e82869c7fb0fe61f747cd90d2a487170429050e1a046438440052418fe6029291fc6810a6e48f62eb85eca4773e7405252398f6619228f0c58123c148de02b853f0fbe22dc2905235a2b614820d3c5fb038906560d38194a46722dc892809ea46314cc8e7c52123833eac456514d852a45328abce2b22ae4702084c109239e3b2a084c57f021148be00480b6a45b19dc14b86bb227e0cda915c5551275473e8e78108a40f010490352258de224ec3d9892ea3631ecc3224611820a07840e04109821218448d8417182da05c401651e39f3602e28dfc82b100a02e2308c109244a478c11886111d06220c40080e1237d48a6029920aa3c717ec8f152279056153a912c6111d063db40708e2b006e014c10c8571021208c405c8801110622bc2fa910f0c6d488e40080b8a4431e1435d521f908622bc3e982b5023a149a90ecf97066d486e3438675236948663a485d4a42f1d2433f515f852e0cda2ecc7490baa0cce392867e8213184474183331c5604242ec43338c22038474141098c223a0c084833300a6039c8af8f60866700dc02981d303fe08447928efd0bf6041444188cd100220bc3ef91d7066602ea90ac3cd23a93eee2c48fbaa42716242b5515fa41622a42fa85fb088a457a908c5651275483e37c920d8a2a4562084c10911563db2905c3571106482640080baa3cb0a5c3ef88cc92c7456c29148a986ae3ef48ce41098c223a0c08485d9819e3b2a2d7c87f123504267b786111d06042437491e482133dbc45489631ec20d7c3088e8304c6367c6d180e11c5647844008807213642d449686b90d6e0e641cb86cd0d9e1e1c3c5865f097e10ac2798301114a227c40585bb0bee04242ec85aea40f1adc7f091f2a40b220c4005203852e19dc19b913f0d6d480619b8861119947fe33b8f56a3fb1f5442d48a98c223a0c13180e11c5647f41af91e11002201c84d86e90d721adc39b88a8a3fb184474191e581ce3d828f0c0531f7d1846308857f1d96473e06d913b88c23d82497c5650db5230e0f280a28c2346bc8e788c3125e3db46d08da5227643cc8fc8e2b1dfa011c0cd80a303a6079479291cd021e15943088613029605243a6872b014200ec7ab91b9854246e28e3c54b0be546d64798912a27747944614b8783fa4732461c8c31ede1ba47b080db11863dbc3748f612276230c7b786e91ec21fcc7cd8ecb1ede03b48da4b8586d20cda461c8c3170a471a461cb851d9624bc7b688c3048e3c940f28b87222f1fcc0514b87925e476c7b648c3970a3b2c88b892f1eda2e143f988c3170e3dba8d5c5d70a712e1e8f0887e91871fec43e87f31d96036c7b082631b3e368c35c86b70f0e1e2c2c580d51c56230c1a880cb23b62e1a461c7fb125a42d43f986cf0d9a0e5c1cc865f060e0c0425f84f3114a227c40585bb0bee04242ec88c2970f3c9476587f30b163eac3fd892d04c636846cf8da31b4a006c028806700d221fc2fa85f70c3207448d5864b0cbe1e8c26c870f11e61b3c20f8837128e0d7421082410eca2e1a5c2c57f170a473c8d751fb853e00b28e7c92f0fe6473c7b64b85970a) (q (ReplayFast.packedGroup 6 0x4bfa980c4290ec94bfe1b48fa0a5fb408c7b052f99f3e4be476592fb819a094a97ccefd1e4a04247a18d9f1b464a6611a857f00ba04140208e8301722004401880500f61eb445788bd107a4a640e085350a6617f42ff86630a42170c479870f11d21f8c2ed8179024e0a5c1ea4f9f9f3e3bf40848f4325da38aa978c8b3116e204c3f8913ba27604a2976c04100ae14fc978513b800e01ca7cfc2531eda15c497680970b16180c7cf913b041a09640e68fef003600a4065856b06f61abc8cb513b8c064bb40848f431c5614fc77e8057008249f43f6883d0fce3eac3f487ad00f6094c0bf8f25020a1f4c09481270b8616f497c80d122754be677e8f25020a162c02081091e86367c6d185350a66198c2eb86470462070494c85ff0e1e0a5c3f183d4a5ef16e42904f9f9c56015c29f81091e863bf4020927d0fce3eac7b7857d0a66175c29a86830fda20f43f487ad00f63db4976858b25ee3c9412c8f9ea5ef3db430192ed0b1604247a18efd1c5605fc0208d9f1b46041409485c30b7a191c118827b038217fc32992f59212232a976c1091e863bf47158ecb25da004c97a8f6d0a7e4bca97acecb00a604247a18efd0082094c2bf853f227a49f479287e7041a3e6c7f7823123794bce029804125e349f48ad9242a5df135c0e74fbd86d23ef45c252ed9c563b2c02981091e863bf402082530afe14fc89e927d1e4a1fa43f388af1f3646f411892431eda15c492e52438082490a92ece2b1d96014c1298109041a02c47f780fd02020d0492e87d2a5d719bc7d4521d852e48747d052e780f63f04972c12925c7002c19b52e186d22e1496dcf971f4144f6019805324fa1fa43f387ad1f3644f2949c57f24b708d48de5223820211140e74e8380ba08d43e992228feb01c41e682fd059d095e33b8fa884a73a0c12981091e86095c0e981d703e207a479292931ed9095e92d825325ca3a0c12b803b0fea3b2c030809f0ff61f7496d92e101960d448af8256a5b7095c741803b02124b8c7b0809f0fe63e643fd87dd04a6011c15287f51d9601846d08da51e4a4b9c7b6822b0bf6068c2a58095127e49ac080810d0382252411882971f664b6a973c2571d0600ec9718f61013e1fec3ee8fc3052e3ecc7b782571d06094c023803b0fea3b2c03081091b4236940d1854b25ce025449f810d0636107c1bd825f22154ba611891cca5cf011c0d185cf0a9602540a782fd079a0aba972ce8304ae4b8c7b08efd052e00ec04f87fb0fba19dc7c989c1071a0cda971c7f51d96035c12952e18fea096476552d982ee02524a4c31b12914a960d68199083d3fee5c190a6962b10ec1f8425784a63d5c02487f51d96018496c8b151ff63a0c01e82531eae01243fa8ecb00c204247a18efd03d2429c3fb91a710c6095c7b6822f23e619bc193809502ee096496f81c924b6072c065861309aa465a12bce830fea3b2c1298f5701ae00f40248061064e02540bb8199035a095a87dc51d14dd095e12983270c1204247a18e831dfa429c3fb91a703d2012412b92df2549095e12983271d0604247a18efd03d2012433e83f125c2095c87d52e1804e43ea952d17704af1fd47658e831b42369414a829f083e095c95252df804e040416a83cd024d2c567ab92d916294b7604782d4a5b7032c1bd8f6e962b2c5412980490fea3b2c0308ffb864e3fea58ace83007a04247a18f2503ae027c3fc8fcf0fee469c3f98f991dfa041458a8f6d0bf61704308862b1b5b09b40944b1582123d0c77e8e83007a3c940eb809f0fee469c0828603044a496c3fd887d0fea3b2c12980d71ec201240308327012a05dc09485b925b618e42ab8785162a147435e86e50dd236b47b74b1586962c5296dc5b9021208944b052d98a96094a96bc25d25ab097c20f52d384124b4608781cea59f15ac0e78781232d4b363018634a59704040058151079a0ad27d1c6e50d51094e715853f1f46094a964c2bf0059094e715853f04a54b1e35d92bd8f0a18d2153c2a70fa1094e74190ff1eda1fd476580991d0604247a18da11b4a3d5c95e8f250c124b1c0e981e91dfa173c027810f239a052c0e7815104ae094c0d283eb083e01a414f802d0a32146c2a9872b0efa18f2963c057006204247a190ad013e16e43fb87eb24fa01cc77e8177009e46b295ece8300ae00c40848f430fea3b2c0eb90ad013e1fcc3fb8fab0fd6218c34b927d00e6148c218817d2579493e0f4924f24f945060d29140a5770dec885525b8fea162c7654fa39c563a0c01881091e8607c404f87f70fd6015c03981770d2e10c485685b9249a3bf443185230fe63eac3fa8ecb1b42369487f8f572576013c2eb925b021e053c1f0858b04b2183c32781d11f461364962c06700d2107a7d1ce2b1d0600c40848f4303e2027c3fb87eb00e605dc0ba81d101fe3d5c0848f431d0600c404f87f70fd601cc0be87f51d9636846cf8da31b4a0e24962841f096e3e8c16e8958a58b026414f8371005a156c065525b9d0604247a1924d1dfa43fc7ab804f006207c404f87f70fd6015c03981770d2e0bf443185230cde42b42dc87f31f3218543fa8ecb1e4a08ac2fd814b0036009c080925b05a607047b78231058e0e7c1a54b5d84ae2d72961c5fd0bfe4b062e292bf91c6232a942c609021e47342e781cf04ae4a1295ec73d20a24aee29985370afa) (ReplayFast.packedGroup 6 0x4247a181db1eda038c9288f61100222a46d2c1b71105368e76582ab03a6094c0da8e2b02123d0c0f68f6d0ae2038c7b09023100222bc7e0835703aa3c943048337000a4a320dac53f0369367e8ce83570fba201c05b41b5836a367c7b041b584a606d402b81091e860aac2b88f6d03b63c942aa81d303da3bf408781cf088a36844378eca9b4315fc4544d9f84a606d402b82ab03a604247a185711eda07b477e855503b63c948e68231021e012c01b80d11d9615fc6cf91bd0c3e2004596c8af0a4106d629f8b2d0556074c7cf81091e8606d47b681db10de3c926cfc88310fe1fa4456916a836b0aac0e98f9f165a06d49428f24836b015c1298b2d0556074c7cf80d11ec2012c01b81b5223e3d5a0dac05704a62cb415581d31f3e03447b0804b016200dc6d08d9f1b46369423081b500e605dc2e79071029a15942fa82c907d60af444186051176495a0dac7e90fce3f0445788831f56148c0da81b70bfa17fc29a86710cea1f4419c88c705360d6448b890aa0e30aac0e990709f3f3bf40848f4300ae14fc01b927d0fd222bc15581d51e4a07b47b6860924b92cb601b806d0556074c12981091d96014c7cf804b233e02c407e83411eae19dc14b857f237a200442188af0fa62cb49885077806e15fc29f91bd20ee148a7cfcf9f1df949760e9928c9f3f0aac0848f4303da3db40ea8f2502fe3b2c029803700da074c2bf853f00e61fa43f38f9b237a08c47f7801324b921be12c886e8e431d2c7cf42ab84a61c8415591e8a64f043420f52fb801201d2873d0e70195447e1818fb7052e1fa43f387d1108622bc08082af079a4bdc0a842ab8e424c9c7b08461223e4ca40848f43264e3d8429f8057006e4bec12982ab0096367c6d1932aa653094c2b88f6d0aaa4bec39093290555447e9938f610e42118488f532d8a7e4c1e01b9306a23f04247a193271ec214fc02b803725f6094c155804b1b3e368c88f932b910a23343f58863117a20bc03a80730a4645ac2908533060e0c040be86710cea040408785a51e4a114c0e2511f8bea4bec39082ab04a6447c7b693298bf63c9412c91cca64f1c840688252a64b465c3c0856aa62f1df45fc52fb8e424bec98b53238b5e095a96cc8cd105e218496c4fc59f8a0aca990c02d02720b5a98fc4c106dd4c762be8882a6371fc403a5319a382148a98bc2530e424c5c0688f60a62f1c84715853f00ae00dc12982ab043e3db41028f250bf61184441887f0fd222ec45680730a664c56290931382ee4c262eb85b90bd94c1e7db867712c54b6697181c0a40b16bc35b4721a5b24c2440088af240a1c842aa855305564c1c792810f239a073c26b82550346094c02580971b4236940a581490b724c447ab83e121ee47ec20f5311808619dc2935307a60e4c2296cd30910020aac76582530e4215c47b6820525b23c92986c05d26194c3e45e8884a6134c241558ecb233e4c362bf80b8a6130174765520584a63b2c155804b1c56014c9028801100622bc3f593091e4a0814087930b8a7e45ae01b852122d601ca8c1c5f90bee00dc29f853300e6056c8c15309a40a4c1e4008ecb04a61c842b88f6d25b317ec2bf8882a40b38ac76582ab233e15fc8de519f82123d0c11a92d91e491c86765919f0e4145ae2dc916aa33f0aac9028f250afe467c4008253040a038c7b0810f0c1e073c22292f99f8246728cfd2d904a6038c8cf52d984a60814118886ea40b15fc02e92d91eda17ec0848f43046a481405c52b1834617ca8c1c5210a4614cc29a85bf0cbe3ec2596c5b925951c8676582530556012c0848da11b4a460c7928205021e183c05891cd039e03f41cf834104b63d5c8cb86770e421c4c38f867f136a4ac45965249a49215aa8c1cecb230638aa96cc253223e0aaa8c1c1091e8608d415582530afe46f4400911f1eda45f62fd8882a23f180c88f4f9f85920fba7b7c7b30db50aae1558253019a3e7a155c253055602b47b791831ec23bf412982ab0ae23db42e08ecb0a763e7c02280412046200403d88af23e619bc8be51ff80ba02e2839c35f01790aae765907305563db219ac357066945f68ff832705a20b4c1e6801d25b204c2155cefd1f3e45f47b085c100ba408c4008fc10556002c963c357066d45f60718252a0e741cc765857f00ba3e7c129820d01c63d8430491710c7645f440082ab020246160e79283039545f605c8fbf22f90aae1298f9f008a3bf4020807b115e1f4c0978527052a0aaa839cecb0afe017477e81091e863c94082907325563db2839cefd1e4a0414765857f04a63e7c022804102123d0c8c18f6120e63a0c40688ad052a4614097852705570f34155866f1eae0c9c16a51859d963dbc30191831ec241cc48d85b90a3a4b1a8c1c25301c63e7a7dfc5811f7d3dbe1298f9f1ede03347654f6f9f3e3bf4129805d0afe038c7b091830aa215542b88f6d248622b47cd8fab017202ec299823106be175c9838f6ea3073e7c12980e31ec23bf48c18f6d248641cc4565183a6164be43048253041a01747cf80e31ec2460c2bf8efd008246147f78231261202e28c2c60904a6083404b8da11b4a4612985d2f90c12094c1068f9f01c63d8477e80411ede0d7c7d09309900222bc94651839dfa157402082532306200445792430a423db42dc820d0c6d4c1e3d9864ea60b490c45693039f36))) (q (ReplayFast.packedGroup 6 0x447c46788d31f561fac8c141ab806e3f3406881ab1d763b34026834125da4d640588e970bf6081475241ab806e148c3388fcd00ae4d642fa81ab0fce1fac7cd8fab11a63e84299911f06d2175c8d88f70835706ac7ac8d671ac6447c7a191828357015c01b807505fa4d0c29085230e7a19bc026834105a602c414a81ab119e447c77f8da71b564b0c1028f268357015c01b807302fa4d0c29085230e7a3eac3e885350a660f0c82887572305060e6808057006e14ec0d58d7f1b063cec7b180cf1d86060c9ac92430bea17ec77a8f1d04224caa0d5cd0100ae00dc29d80e701a235246a68f451d623ccc0c1c8ad116e22bc7cd87f1103e3e8405c8073030605ec1b081aa9e673d1401b8f3326b2490c02683410bf63b9405882051e1906ae1b281aa9e673f340738f32a57318dc31f85f50f0a466e43f891b0d71340629d919b1a021c1e02b8037115a22dc4318fab0fe2234c29a8533268601cc03a87fd02fa061438348ed922a23ac386c6870e1a176a383c2e10dce22142d585db11da23a448b8851202e249c34383090e0e0a641eb8fc69db705f48284d01806e148c29080571f9a19c49ac93570bea16e439e861500ae1ff437386372202074c10f820d00f63f04680817f24fa1f9c7d585350a66341448589131232405c477890307f2057c1ea81269a0b0a6c17383369a03341468092c31db5466e30a8057006e14ec95c8f3b0432466c01b85210b7218dc2fa9359806e148c7e688832202234437387fca57300dc29d93592572012c073821f01620d047e68f32a6b3185402b853b233722b445b88631f561fc4469853300e616540ad887f0b56195c8cd85daa573015c01b92b926af233c4698fab0fd614d4299807300ea0b84218815b0a423f349aac30910964d4e4738902a5731ff401b85210b72148c33780571f9a1b9c88088830bea18dc10c820d1dca3ccc786804d06820c8408292b3a6520b4a880c0570fd222ec03980750a6a10c495c4ca1a20215dc6504ca78dea1ecc45586a30f9a09743458fe2994314ec9598ca0994b1fac8b54ca1994232946538e85223e4d4646888cf11a622bc7d587eb269f460c441534da36a249a8c1c0572305329e02b80370c2a4d349a1807300ea39440bb817d05fa173c9a788af0a461484337873d194e233c7d590510a65329e6518ca70ffa1b9430186350d4617b43cc87930bba1cac37386891d0d4d3e45d923d0a654d3602b87e70fd63eac46985330ffa175c30191b10dce3a1a43bc85110ed4bbe97791cca56714ec959534980ae3d5c01b87e91176234403985330b2a05f4139809f215a1fdc82888630e7a148a880c53b0aee44049598e7aa20315dc8805237915e220c30b8520a20314ec8808057006e4d3408c92b3194232947358e85103e22bc29185210e7a16ec91b88cf11a63eac3f585350a6601cc03a865f02b610c40c4881b122224dc49385f9263948de2ca87fd0c2e1b9498e9348903f015c01b87e9117601cc03a85350a66056c218818905c2206c40f88e710a2240c2ed83090b5a0a5c91b534d80ae00dc9598e6b1ca23a1492188ad116e218c7d587f111a614cc03987fd0bae05dc37285150f9e17b43e687771fcd440629d91010b9e4acc735821512c14cc60c48ff9124d4ace02b803701421fcc3fb8b831f561fac468853500e601d43fe84310dce4aca889c6031e49440629d91131ca23b946808d05006e43fc0508b8322024cc29a5c66f0d020bf4351529d8c1218da889c057006e4a7446888cf11a6444c45788831f561fac6508ca51cd63f3429185210bea14d403980750ce219d42dc85bd03060b8431b83090406212c72f85ff126d4a7601b87fd0dca1b9c94e8b83014239ac9a4d20d1d0d4a7602b80370fd2200445d807300ea14d429981770306175c9598e6b1d0e145406d90c90bda3904319929d05254ace17090ff256625529a3c5650c6d444e01b88d111a62e0c45787eb2226027a9a2c04b043e02c29a1c03324f94d06307933f840a473299ec5332677175c8d8533980624cde0f8809ea66b41c42ca44018c12073a0d5c401106a476c11f41978356065c20f53338f0a18ea998c0db1d2d46c62c491b0a3c7478c3f3532f9f822e0c44180a3014206dc002833aa657092c8e65329852a1f4a97ec297067549a63079268a51b1f543fb50538862414a942c21f040a38b4702911f046a478c467525d9012235a92bc5fb24a321fc467524f919e3e6c8de51e9820a17ec8f24e83820a3a0a8cfc2350171447e328859490930acc4248924a0e31fc446b4f9f8f66162430186449edb042c3ec4f6180ae3d5e018924e85670a5c1594f43917a234a792c58b0c8d3bf646a85969d973e540504e2b934202826d1c0390141215e7cd886685570d5c7cd8fd521563efa129c04310ae3f320dac01b012904260848efd20e23b2c2bf805d1ead04b630781ce821306d471582530556074c02281091e8607b47b6857101c63d8405890711d963e7c40088af1f8201ec84d81d51e4a368c1ab86090a76467419b8347088a002c14a8327039e006c04a8177025a16e428e92210c7904b60208527025a19bc875507184a606d48f44f9f836a38ac12980e325f9368e765857f00ba368c77e8f57836a38ac15581d304a63d5c792810f01c63d84454920b088a17d40e74f578556074c12981b51c56) (q (ReplayFast.packedGroup 6 0x41403d87ad112a04a40e284810b7241baa30c7930e55511602b85412889517e20c8330a88b51143fe545d88760fb2a2dd44d01754c0e98188cea8b3041403d87ad112a049c0df826b08fd515e00980b0a8ab158c0165453a4a2164aa28c059047202e28f1d1e300e5513e460880925fd435e00790d6a89b201ca25c92d0d9d51262be931ea3a315f48e8931e80ef01dc4078126a88f15ec0298597288b41c403a54438bf608d40e1544186be3f667ec80a2a87f20b4a1ec7dd067550ee22481e7038909160898245039550e621c83eca86f0f941675435840e21baa19c313053e0b3aa18c66f05a14d262bb9348a85f10a41ec542d8f1e42f2a15c3bf09861902a14c29f0339509e26587aaa84b08ec8de54238af21b9c2cc516d8136184c22d916ca84315fca07486d8fee1fac3f98fab00ae15f4039886d0a65507e2bc8596a83b259c3d4526780ba3e6c7d592670175506e16982d105420f9c39548818892153c440882b0fba21ca7e6c0431f9a22d43ee887d0cee0a5c7e3833b0d760f34222878509655066276839aa82f17ec0ed81c0a82b07bc05251c5a38a1adaa09c0370a861482a08c03d0a41503e7d58f9b00ba4de405c85d727095036682890aa81715b42d1531f80ae14d28b8c1d322e115d62ba85771e0a4c7ca01c56d20bd4c7e2bb8f051a2e3c1c2bf8e9d01b2034c06e8dfd1cae3bac0f885450dfa14fc3eb90ad0cde16e4a0147158e4a1c542ea4f33a63e0cea1fcc4271e6506360b18902830f06341fc8186a8131dac3d2529d841a4a72a03c08f088206baa02c5d702ee17b2a01c5f30bd205ac5bf86ab080a023c0d7540180a615ec99ad33500e54ffe2a392b0a3cf015c8f353fd8afa14ca9fdc32105a14fe618490350ec94fde054834aa7eb1c042d1532b87b2405c99553f38b4a1712995c94726554fc61e88ad08fcb0c043f253efa16a452a8b6d16d039d16562a18594a7c704149f153ed801e4ada9f5c5790dd6165a9f4c235037d4f9e027814f27cb009c16a53e3889206fa9f0c5d727bf15fc9bc53dd844205329edc7330ec94f662b8822301614ef60a1813700592f965f293bd161e11ac58953bd97ca11b42388bd6a0570f141e5902a97e3041401c93bd03892f861e28bf127b22f8423a8b0e97cb2c445ea847717c94f665f8847308e22c829ebccfb07a2357a5f8c3c7078a2fc45ea847d16214f0e1e383c527854f563cc87ce97f74f545fd8be108d62fc29ead3d517ca11cc5eb53d588de11e45ea53d392c601ca9e8c03712c64f329ddc14527754f3e6fc89531c0d4f362a1803700e54f2e2bd80baa11f014c84780baa7931bc435553c784364f163ce8638a787086c287879d095d4f0646885968fc310d409187e08faf00f43eb53bf80920b529dec82b0ff202929ddc74d07e54ee646d8964a76f1f8c38753b5a0fe2412053c0a7069e012407c53b380ba15fc05f53b18af6165a9d7c96d0b2d4eb60208520a757165c020936a963b2c7458d86b316414ea639a9300a74f410449853a58a9617c29d1c03d20f614829d0c5770b2d4e7e2b2855d273b1d743ad86daa737014c03a5399809e05229cbc10d02914e562b0856708224e4e03590be9dfb0e640ae90b51df94e461cc88571f414c9e027814d02960f14993538fa1ee02529c6c7f3014141d62c29074a71715e443f53898dda16627efc7b31fbd4e1e37486b8a70b08c4323538383ca17ec0e04fd183ee47e47e8862aa7034dcc29e937f91a222bc921463f80ba14d231cc6390aaa18fa917c357073221a44338fc11f3648bc19b513d83aa44f29bec1d701454cde01e9336a17b42f4052537b84063fba9bcc05d0a654dde307824b0c8d18462fd8610a6eb148447e862aa6e714f488f537183424dbe1ef8148a6db015c299536b92da14829b4c2e106194d9e39887608317062c32c9365904624329b1c60f03990bc601690bf05e2107a9b0c15904da062a3bdc7790ef615aa9afc4c90f4d4d76007801d05ad4d6e1a8805101954d661ac8338a6af14f42ca53538ae2086431b532b8e6a1d9294cc773210d4a1639c86290f21484e3b587a6a41b1ce4216847920d11f8639987e1031147fe25f84f2a20312f42794fd7894e117a7acc74708bd3cce091818888c7071c2314e1b897a36ae21787651b4f410c2794d678dda1ff26b1c57b0b2e497405d4d4d8fee2e0c4318fcd2202148a6a4c6032425328601d80a098c33d0c3fe41838a7604240c18e230aee32846308001005e01040218df71c36039c1a08e11016203449428de698c331847168e231a92218c4698577223e039c7084d4981ce384432885770b2a233c9218df700963f3443f8e1b0bf60d046a48e0498c3388c630802f0082010c6fb8e1b043e31961a080b098c3388c632886311a622d443e857701ce384463085971c361b9433b86e70d763f5c7174c6581ce38446308fcd1c3531866328c61009a0d0405880d103a6083410f8de71c0a4a646fb4ca18a76375401e81090aee318c6338ca11c2243fc05089551c361fcc5c1866f06423e6c468911f0b2e38b43738e2f1156329c11891ff1bcd328601e810901422e0c46885970dca1b9c9068e2e830732842bb81829a9308140584d018bea4cca40fc17d1037249c383c91911de240a0d5c15b03124d4c40d41839a0214ec0c18707035635fc6c18f6326b2) (ReplayFast.packedGroup 6 0x49f46cb83352956014c63c8045016215c40708dc31ab21bb40f68599292e205c46b54ab905236ec2bd927d1b2e0f0c1e087d510063dd2a51c5c1262120a693e8d97066a0f0c1e080e50ade31e40298033105202c4074804d1ab235e43e8817f06061f9c038482981ca31e40198053105149f693e80eb1b7549f693e80e3006e31e293ed27d00a6528a93ed27d2947038c63c549787860ef4a40c5c1025d20a61e183c10fa21f544068829290149f6a4b8d1507860f042a187d10fce49f40738d58a92f15ec19a83c30782012ca4b80b10ae2039c6e185431ab21f44467911ea92f0f0c0e98211043e08146ac8dc3255634d2a40c3bf03a6525c6ac821903fe5202a4bc3c3077a523e0bf8126a20708248814335866a365c1df83c1291e32d419d87dd0ff646baa48c3bf07820ceaa47c3bf07820ef41a08d79067619dc42d884500860ad2a45d12b12421aeaa44c78f09054b6e02e83c30782525a19ac35725b60cd2a40cd3523ae370a19ac3bf07820cd29bfc05727994de69bf911ea63715dc2a0931ea603092c307820103954b762c1940aa53b1a048d58646a52b4a9404a528f83464a3a929c53d1f9544264678f9b11a23f0488450aba1563dd2927c84510b5471609a802ca2ab16e49d1513b926e255c3c851118a32455287ac10f22d542be3288543006e17040bf81ed215e1fc440b913aa153081443750a182fe41560ea9294a05b015c9a15029a38a1ff27e2c5790dce165a5c3c60f170d3d66340931e95c315ec927911e957322b445b88631f361fc446980bb00ea0e342cb4ab58ae24a72558cfc50a452ab69218188955314fc9bc4a9d839a0744087822e94db15ec88f4a5ba63622da249c49324a5072608781c89483177c3234a2d8ede1e42509c73f07ad27de04d809713af444487a49b3824a18949f949838e9a051458a494b827a5202445c2e70d86242a423c74d028a252a011c4330ec90046509802308d2211c5368ab10022259c82087a513ee522498047a588661d9a008c09b00222ad401184691fd61e9452d4847804611a442383b120a9211e0088ab5004611a404d8feb14b611ac520846d13663d644c18a9d04ee10b4a4489f7108e2ae42628aad072213dc450907f2955211e04d8011156a008c2348feb14b61efc3de8a6d153a2ac4556846d097211ac445842f1366284c52089511eb25224812898313ee09dc1c884f690432294246d0410ecd008e410848d14da211c52d89d7004520864109055142520862468a6d071220844ebc8a52082222e558887b885e1d9a246c011156a1efc2468515205112360088ab50f7e2ae42468a5b098a1f0c3d2896511164a648508289051e52b44eb448d813612347f5402389722a7443d802309e521ee0088ab504ea26cc2548a12908f004455a94a31425208604d8011156a3fac52d84b9004613c23d2c011156a1efc55c83db898a522a008cab10e5e00443d28ae112b900463c2801107b629b443d8a5b012e11a42398475142629044d9834b0a2a52423d2c01107b629b4558872f153a21ec52d876f0136025c3c886150c4e26cc509849d0696145411543db802221ec52d846f09722a741ed898304ee36ac55843db953a004443d8a5b097211bc04d8099156236ac131826f205a275a1d3d07f294d008e2178ab0802300443c287c88023008c0088a2c80472ae43b58099215227dc01183a715620e0439784330d7e1d944a2907f0f49008e26783a50ad2157c04c90a50701004655c876b0f0a025c2648aa9155a211c4b290171116236c41092dd14260044011834b093a0d2452d8a4108d226cc152873b0f22421c0f083daa5bb0eac509482193ee0e3496e8820955313243b58ab10e5e2aa44fb84330eca52844a24aa995622aa4578935e95531b2434a8aa8a6034ea452052dd875e284a909c15b0311006639a9300802321ec55c94a3156a025c1a5834908d21224248848f054a29b44d98a41097e0064211873b07aa21c480b907f1146484c27980110dd22ab2011c097075e523a008c3b1012e008c008809904c603d454e827504ee26cc4c184a325b9530e3978764a9831cec1eb54ab8ee612e404c94ab0f4e28b435f839f070152fe39a83d4a97b10dca5dc74707dd52e609e8224a96f222484354b59d62112474f54b382d20982a58c21b292552be18f82d2a95b06cc4d954ab8d8a1dcc9af54a98ede421aa53c76b0f51529626a8466a603410c98054a38136124c7f551e9807e47a2a50d07f0f51527e7ea8338a93b1d94a4dc7912933236c4a3529f8b024a7c5c2545b8b02516a836c03d014241b49884f919f220ad26d5c72f1b55525e94680a0a92b16e429354938f3a18eaa48c5670ab2026c04b82250456051c31a548f892e0d2aa45c7730f51016ea4581c080b3016402d880aa91b0c9c07a52678afe499aa45c54d0171522604b82c10699521e3a68147206552161b4922ca90741fc42554818136025c112822d027a159c2ac843b04360fc47ac874d0c6951fe4318884a8fb1edc128864aa51f011c0da928ea8f7173c2f95479872e10ac1cc54778446518aa3ac20d016151ce14b8fb2a8e31e64a30546f8f3e1caa083c10702b20702a34d1e106be51a2a36c35728d73dd4a34c857072d518e0269462a8cf1cac8c0851b1a9151963ce82230ae246222ccc6510b31518e1a280b0a0df))))) (q (q (q (ReplayFast.packedGroup 6 0x381c4138e310bf654c471885c11bf2012c5878e070bf616e47ff821d0cee010ca8782971c6646ec35d891b123e21f443f88450a564b2c3ed48278ae2448430195370c6e18d46fc810903a61e1408284ed07a2121444b91a7104e049a587c5b904b2183c99f8df90b822ad4718400daa8a381c8108e310bf60034a9848fb8dd2466a006d5451c0e076c1528469068a00345878df8801b013402085c123e619bc08281db0bf60034317862b0f0a4634719857d06b221fc96c880d1b59003647b88fb1f9e21fc8d3852b025e00341e6829505ad40867038c6d18d218542b891210c0651dc6fc8109008207542769531089217fc2fe8c2f0a4e16e431a878529161202617c6750ce2227c4798907128e194c9b38c2f204230aaaa2c58b04b2183c99f8df92a2a38c48f9866f2a860424276878f21a238cc374915186b24542aa1c60f04160d149b181cb08ae044c16c9262aa2b183ca3b91952a2955061a283e5043a12caa98c10908c25472a96c53f1c495446a8887930f32416c55a547582d2044c7f752878ae251d28eec53f1bad0596066853b0a7a018473e92871cc2059473a93110b72477437286e91d1654ec2f992a506f6097c16351dd9cfa4774736552b9212194a8eec67700860184a8782972406542c7458351123e24841638845107a08c412f825d05660ad44a4838b2536477472941659cfa018429d8049064e4a6c04a8e5302ee4aec74586e91cda075473e8ca9195a0414a95851d0b861adc48d892521363f5446c90fd1f660a740b2552b820a010429381290cea19c440a880d00f642d449687dd02c94aee2c592bb22160dec1bc92a482cb15f41ac93591f6621fc36694790376002414d85fd0a5a059422952bb864e018412f80c72a4a4a92943c58b0a7a39f412c860f250e39d4a8790d11d154a1e2c5825922160d44030860f0a7614f473e8e6d0132012419392bb253602547458e53035a06642be80412a5a149c943866f069654aaa96c6e90a3a54b2943c0410dd20d4430785270cde54acaa08e8903da54c449492870d9955061078fef26c6009c24782d4aa7f4a942f9553d821e081c0a5553b86361a2c35452bb8b1a4aeaa9cc5fb0b324e2c46755378ae2180c1118636aa6b0d148b850bb90fa42d435c83990f0a42eaa99c345161f0f9410e8b0f20622c7a16cc31505b154c603d8fc1066e002c14a90eb025d47760ea91dcaa5f1e8c325552d9f52246c46c864b0f461b3aa95d26305a6074401584d505e14aee0668327257554a610695278c1218f295dc06100920254193806125760de4a92c68b1fe54aee0d692a516ba4aeaa91c3e1059d54868838e30aa1f0d64a87551fa13621a2a8ec1d91101219e27684490732527c433551b821e08140a55519843a0542a8bc10f040e4e62a6cc34529b1545610695138c120732a88c571041a5402a87d15f227e095aa6bc60f29ad543633e872aaa1719dc35b550986b21b32a83c29505a5541626885168f3f540431b879f0c09540ea8087990c09540631d86390b9a1812969c60925a5404604c8061009242fa487c90f202207a40fb8f10a023243c8088edea5930b3496452638026498aa7fc3c507920b5aa7ec1ef03f63d22a7dc22f29ae08aa7a2d15f1eb53ba612c82c700360742772cee903f607dc7724ee99e8a07d477454f99e8e07ec7a654f783c607d46f751a1a486468430854f5807a53ce7158596a9e3190c2f6417580ce09742ef810d032605d2a77c57d26d953b60bb82fd00f153ae0bf934329d3001c09354e7863a5362a72c3cb078e073aa71c5790ae905b60b681692731538629e8596a9bf14f49d052e9840e4ba24b6c10f040e013c1f281508b3714844b6859aa9bb005c01582cea9b7162c06554d987ba0b42a6bc10f03a153562ad802ca9a71d2c1f754d18ebe05cc20f54cf8eba1a8aa66cfe30771532e42d88450569532601e853d286e4e82a63c3e505a12ac60218ab09d0715fc74152ab83b64aaa4d9c74113654a7e1b4929ea6e715dc9b953d18a864f425f8c1dd17e1386e3978e1a9b4301746d052258b12489288ec6e922392aa62bf8aa8a87717eca1d544383b6510aa62c7310ec950560189414a6e3011c9b85395881e4e52085c3c3021547ce02091f292871bdc4a154bf885252faa19c049286552f625f94a68c7f15fc31f542f8e6a50ba94cc4c5253145a63059168a95f092c8fa51d783c2475a9a2c571268951de2b89476a90f1264a4354ab893652f29ddc43b27753f5e3a38fd6a3731ab48dc4cef866a33baa4bd4370b2d443688682d0a86f25b4291536f8a961aaa948c20925214b6e2678384a51b1ba4366527d834a4dba93bc1fd049207242668292a37f0f0c1e0803d251a45e269ac049295d0cd619a8d35196945c602794369b5f00f493b91f89a6b00f496d4829a82245c48bc4335866a49f46cb88291a2a012c69a80b10ade36ec37687df18f203846d78d588fbf15ec1e183c100a6150c01b85970fbe235a6d7c335105234540258d35016215bc6dd857b24fa365c37685711b8644242cc4d359052345493e8d97077e0ef40e98211043a081410f8d591b5e34d46e184ed288620b444d847e905301044148dbb0af60f0c1df94ab03a60174a4b8dc3041a086469a8d59046a46fc0df549780ba52ac0e983c30782525ca56c813001952ae4148dbb0af6) (q (ReplayFast.packedGroup 6 0x17d46388c752a8238b4224878f25a23822716c5f51c5a17ec7748e0498eb17d46fd85fb1dd237ba638c6ed11a2426c35c8785088a163463884492b4a31d46f78c4d0ba6172c4a091b90e5531d62b8820d0c7531c6a3b8df718c656848dc85d30b96460439587b90f05312662482d4988b234445785230ce2148439e85b921361bb444186b90bea169c3c2876d0c3a311408c95a118ea31c496055a18ae2087c31e54e9809a0d14ad04c49804e0542622c8d1110622bc29086ed21361ae430e876d0b4e148c338873d29d2311462492c0a9d3234444188af0a421bb484d86b90c3a1db43c285a70bea148c338873d0b72233c7d588d5216a01ec35f82a52b46569c458941903d60d4cad28c7518e21c3c479885512260c343438181084a53a429a55a79c5a56962b88634ab47234444188af0a421bb484d86b90c3a1db42d385230ce21cf4234947718ea31c489d517389da45caad0c21d07ca567e0a8959d804e0b5aacdc11b0fa1566612c933eab2f180c8c5d1b923154b4610292d0ab2b137407f518b8f6646c48c594718bba51c2a84c6ed2abd47c61ac935910fe1ae41cc94790d9e1dbc23785a723e247fa682c8af28263f0484d86ed06b2524419b83392a12220c35c947907323414004876f09721d5c2d393cd11e605f43ec55938ce219d401b86ed1ace15dca2288d1119e426c45788831f561ae4a0985a70eda4d3498f50479222411aac5c5b9233722bca0944dd89ba466c066958aa5ab0a9496a5591868a0b4aac7c9371289562e26e800d193e15dc37694e111a222bc7e58c9721361d7435b866f064e2ffe2a586a689bb2ffc26e80cd1cf9137606684dc964f2c9c7ae55718dd2557aaa6c7db1169094e129915e9813552445a41a1834255c25e8c49d181113765ff84dd1cea0034593cfcb2a9a22d226ecbff054a0184036800d2b1e3a2c2be8327193a394c26e8e89248636b445a44dd80c246641938c9d0a963a2c26e8259164d13763018e8b0dd2162c065864b06a213741bf958b05ee19bc3534b279ca639b473081d50082012465580c704be4a9414f86e906b22b544338bd1164e19bc08484a305a9563e5ff8061233232ac95d51998092152c8cc558d8bf64e2aac5c6b715aa246c0028fd5066d2ac633b8ab0ab13154c099558788f240c2ac2c295066d560e81a830cab030f141e482d4aaff0b0421c84a307d92ffe0668bfeaafb1b949b755798d4e1a04a84432386460c4c20f4c998cde55d25ffc00d17fe39a42bb8c991ce63f2c43188d32af23a0437394e0aaf33f2c43188d3116a1f74abc957b86a2457aabcc58d0aee326c03082c729c24dcc3728e7f04ba097c3018949236246343d9854b0d5617743a19255a3021b7a64ec54b25353266193804917fe326c030854b012a326437392bb1d0132665ff832700c2152c94d8e4f008215dc64e8c99001a538446888d5119e22bc4968fab275a148c2e185bd0cde19c4abc92551d0155e6193804900c2152c04a8c9b257545de1a892d497ff00348bb834917fd55de10381ce97ff15dc37694e111a222bc7e5806d11aa233c7d592d506b239e42a586f117fd55d616982d507ca0d2a92ac6a70d023ebe29a85310d96017c9c587711f5d45de006925522ed4b5685a8fc1213636b435b8337072e51e4004829b061a14d44258911281949561a885770dda53844678fab11a23f0484d83270a961adc19b866f001249543535177a2ee0c9c0248061001a152c94d809525aa559e2c5910aa5ab06640d686ed0aee5384468909b0d6e19bc46a8049054a01b4aba82d5078a4b546d68e56a5ab15dc37694e111a2426c35c86b70ce219d444188cf1f56235449688af1f8201849d692d51fe61a04a848cb9196a559aabac3c9053e55ce12f92a4aae30f849cc517780c20b1c376857729c2234484d86b70cde0c9c024957122ee0c9c02485770dda5384468909b0d721e1435b866f2ae20b541698497219155c6193804900c2152c04a85770dda5384468909b0d721e141e4829f254a134486452958a964a52ab7d3eb11aa55b62bc8dacaad71e7486f556992ba1e42ab3c76d0b4e5596479891311d2503429a853100be176aab1c92d2a1155865ae9102aabf010c5e7555d8bf6556e0f38880aab317eca8e55578b72147aaaac4d506fd554e32187c8aa4701241919522aaa3009c16753dd87ca4f729b4c4dd099e1f22006c00d26d24f8e29e853f18dd4da6006853d2337033465748498cee212435b400da6d2466c29e800d11663f3c45688b52a5a4f8c29f954f9c3a553602195498cee1f6e43e87db0d6d4f8e43e93e32a91552e0ed803702fe041492355498a7e551e1528fff1c654f8e7cc853f1c26522c70393e31c624484a3b8df902120754aa2c105089245940df53e38bf646ec0ed86bb0a3a18ba889d12128ee444c6fc8109046207549f1548b8b1a477e12c91dea907387412b8e32a6d3466c29e91dca337033429e800d116a21f473e919b1cea19dc12b8e8b25b346ec35d507d83aa41f28cdccab1cfa0184036853b054a0124193809525763a2c7ffc57d1b5b1ba449690b510fa0d64413c6b90d9e1b341cb839928f252f4a4193688fb71f747e182b3071a457a006c00d0a7a32ac06681658a7e31aa006c53d02ca477429f800c8a570d64367400daa5a14ec709800d1ffe010c98885b9161e) (ReplayFast.packedGroup 6 0x2f3e3738bce98cf319c7a08f310dce31c69d78fca98cf3d646388c6711a222bc7e594131eaa3d4c2e086e72a723bb48548f1498e33d6463885970dce3d547e59121116e3bec3f88d3c98e3180c7ac88d111a6426c45787eb1f96504c7aa85b90dce506469e8eec8d630d4c30586b0918b16e42b8820d0c1242e431e46b18d6223147a08f3f0dce31c42cb4cf98bae4db2638c8d1119e22bcac69243225d23167ac88c518cf447c2cb86e71ed5231601b82a511a2234c45787eb0a4619d43388d391a7a231485488d1115e504c467888318ce56346908d2526a1319e6c78d9325863c82462cef919f233f49a846b19eb21ac47a086e72782180c2b8909b115e504c2dc8c708f03231446546b19eb251dc2b8803722421ac42cb85950dce3d9477d817f03d638b42dc8ab51e464dfc08287e908921e02358d1211eb2180c2b886150b16013401b809911a2234c03d88af0fd6504c29185b90cde19d43388637156a18d40e986b118ce3bec67c8cfd1db24b0c98e4f599c1e38a42bc86e71fea389c9e086e71eb13fd62bc86e70ca2164c46888cf115e56349218e03215237d27acc8af213615c48908df51b5b4eb42dc8dac9a7300dc46888af0a46234c3f588cf1f56015c98f937f00ea24be49382e1030a3fd23c0c7ad20de09bc0df460b8f020d4c305858d1a723cc42bb8fcb115a218c7d588d326da4c7c2eb8681125e1ff269ccd391eb2175c2bb8ff7223e3d4c7e591c126d93d662bb858d1fee447c2cb8f530dca3f2c3d991b1115a15947d58f590db53fde35f8ff69a7302642b888ab04be1bc430191b10bba1d7c3d987c50f3a4b04201851722b1182e3c083530b1a182c2bb8d391e7e462c45d936d263e175c34091f0925f1b943d9892ea3e31ecc8d885650de21b6a8c5c8af1106490c2fd912f9dc642a4785481f9f56207c43f4d398c06350c6a3918a8c1734e42bb86bf0c1616547fbc0371b2b234445785232826234c3f588cf1f563f049b6931f26fe056c481901f281934f60bf937e8c1719446ca8d910f6646e48c686f10f9a138c69e937f04e63fdc2fa860f0c163c84867951d1ec53fde3c287b31b2236542c691b10c96175c2ee825926da433c79088bb225e3d8a69ec7e90fce220c7d5881f8bea207a69cc5772242180c69c8cff19f6462a69cc60302fe4dfc3f38fab103f4cec9b6478186a6383c62e8c5f0b1a02643c08e191f96218c46993731c4e15c4301918d23621e4c3cc85dd20f11e0662e8c5f0f024dccacb8e268f0315dc40f44658f02119240fc8d1110617d440f8e2726f217ec6fa95991c05207e45787ad28ee44847118df503d64eb42dc8ab52a8a380a1a9cff706a6207cab695090dda34f469c80371e724fac46888af0a4619c4a0988d5125a233c84d8fc1216a15e433a91f0aadb1bb401b8d670aee511446888cf05fa22bc7d58523263e19bc3408d049fef0d4c40f8d6711a22354467909b1f8222bc85a892d1fee55b42bb956f006e148c338867528263eacad0556f8aee00dc46888af0a4619bca0985b91e9a55bc92194e91dd555b635f803711a222bc291941311a61fac4678fab0dda15dca22936d263e4dfc183875902b6249c48c90012ada0622ad0c6ed2b274db43ac949123e155be01b88d1115e148c33886752826233c7d5909b0dda35746ac8f47288a4db498f86b90b4a249c3c491b4aadb046c02b803711a222bc29188d30faa0f04ac9492f925e1912a33c11122d1207e1a98d67103e0d4a682c6f10d45207e01b88d1115e148c33894130e7a234c3f588d5125a42d468286ed006e234445785232826234c3f588cf1f5615dca22937f26da207c98f5419a172568297dc34726890abe97d82aea5ab16e4a9b52bd8dda5062682c5791a09470e150866c9fef51dc7fb5131a6da50149bf4ff78dda234484d86b90f0a22bca0985b90ae211847fb88829c5b00dc97894129b5b180c638d0b90c69319e0bf94eb00f20f343bdc2fd05a91ac601582a10ad61dec3584c4b8b724f9a622d1b9186b46348678c118c162f762ee91b0967f11240ec8b3e8ea31e6431a46e38fd21124837435397ba315c37685772a12165c62d88d111aa233c84d8fab06a631dc9bc915d1896319c10e94630aa2155c6d6875b0eba1b8c1a892d486a715dc3768597119e3eac46a90b511a23f0484d950918b630d43a894771c5a319c35f8c451162001400083530d6e0cec299853510fe242c33a8671089616ae2d591b497bb31c45ee95091c192f768988e1517ba385c60893eb248637c4467958d215237fa608c86311a64faa5eece150dda470c6f88bdd10fa23549d04bdd854a1ae43c78e110de20d141f28bdd206230428e1ce150dda490c8e188b4a26351dc89886ed08c2165a898c5710dda234484d88af0d721e148988df1043e4622898c571275a16e495e4c7198e21bb4a8493a111a2519c84d86ed2261519eab78e20a5831e4c3cc9466a57f4afc9f94c718dda31c49d085771c5a235446882a51b5b220c96093790bf636b470590a91bf94b06ab68e349c5b15dca3b8e2ca57b180c95e4e2d91a222bc7e08e2d0b724eb429080051f660cec7178dfd088a11249698e0a9c5b234444185f50dda234484d86b90f0a5692638c6ed274215dc6228005008231c263ac9410e5531c64688fc121361bb419b833b0d72220c1a884450f0a))) (q (ReplayFast.packedGroup 6 0x139c2de82330bfe3eb23b1c7850c7116fe242889d116d0f663c781f32ab2112424083d921b514de005812686ab0d5458785bf06aa2c3c29b8ee722423d248548f0f0bf6015c3b1810908c222e44404763806e3fd48ad807500e60bf40bb908c8a6f354c6a7858b006e02cc29b8f492486170445a88b310fa1f747e781071e1e0964307876302121e3c0fc862f0c6217e42fb86bb0cb219d433892f48ec7082c0e681cb088a006c8734107a48622cc7e78813115a3e642e081e1020a17ec8d091d7025218ac08384c304861964305c837121914de2df86e30a6e3c3a2dfc0371e6a30247e545378362180c2b88d531a9e00dca3b81090892077c23088810bfa17fc29b88b5115a1f7440f93591e9514de30a85210a4616e42e186710c6a232c49b8feb1212251432d8761185511360f5812887b3226c13688ff0ec50d5658793070b160d541ec8f1704b2183c8548eef02fe3fdc7ad820d156a191c2f085e315b62bac1348ad687b30d54587844d07b233f48548f2b1a5634bc01b80570a6e22d445688b710fa1f7444d8fab0fe201cc03a8177030a05f417e8301211a042423084ed0f1e07cc29a84810d72111c35d86e91032245ca06453780ae34ac69780370a423fd429185bf0b760424230866f0ce21e3c29b87e90fce3eac29a909b0d721ba4305453783e61e3c27685b900ae34ac6978d2d1a6200dc69c8db3079a46e42428f2d22561ba449086b887b32c3c1aa844d07b222dc3f887e51fee3b7430788ad1f5622d43ee887d006e015c03a878108c214da3c0c2590f02082c33793630d6e11141c683388fcb40b478143d9889a00dc291866f0f020424276804d08c21f947fb878f03e63b7412c860f07b21fa444a848509020f34222936303a202a4ace43d99fee015c6868d0903e61e3c27680370a4619d4983807300ea06140be8301164e224c242848107b2111c7d34b279f56460c43f47e58b163c0c79582590c1e015c9a187e71f5614cc2eb86468f0301341a294ff0fca3fdc68787811db91f96026834529fe36e4795878184b2550a226d121089a22dc3f886e3205a3b72371c58b1a7914de2c580570a664d0c2eb8edd04b2191a226d477021213b489086030ae2185401b85210a4616e433a86710c6e2ad431a81d31dba34bc69587850b7a118402b93430fd2225444184810eea1e021aacb0f260e113429b8f5b06aa22b49838ff71dde33f42fd8d6f1ad6162ca9887ef0dc50d5698380571fee3bbc67e804b0bf635bc6b5858b2a6208741aa87e9263a1b8e593918d0f661bc43cd90cf0d13460434486da86ab4c1c01b85230ce214842dd85bf1fee3bbc2fd81db1ada35a403a807322d60c1c180817d0202114c0e2882d0fba0ce49ac8355071a2c9c37887e516c914de587844d0a6e1b8c88988ad116622dc7e787f103b63e642fd858b2a6244be2fd81b1068a08741f2807928c616e42aa862f0f0a550425a8445099a070c23382310efe192a889c0371fea17eca984db380ae16e401b8d3900e60f341f5817d090a1cac44987691f563ec429946e3961e113429b80370dc622b445b87f11f5636cc6db805700ea01cc17e8307060205dc0be908d08c214cc0849531089217f4a4f85db06aa4a82846c21d07ca54d4810c02727311b8e6d98db70dc600dc2908ff50a4619d433892c32a611fb698e908c8a6f1b8c01b8f030a6e22d445688b710fa1fc42fd805700ea0bf4a9883450fd91fbe2be887e8fdb21fc2be8f050f66463437887cd0f0a4134a1886ba8a6f17ec29b87e92a62342c687931d188a3c1229bc057006e148c338866f0a4216ec2df85b90bf6342c6868d091a1e013403a807305fa0c1c180817d08a654c41a282d124c60b4c1f39169052a0a84395833b0ed2216c4638fb1117a245ca7789270a6d1b8e810810503aa05fc02680370a4619bc02b93430fd21fbc03d88950fa642d40938295079a0b5c16a834505fa0424276844907361acc240444da60e185489086e31dde40840ea817f0ae200dc7e585210a4635a46b685b90b8616f4338953708c2042402b84ed26861fa43f387ed20de3eac41e844d0a6609e44658c2f91de0632371c1b1006e51dc08484ed0dc63424686844908c254c42fe85ff185e148c56a88ad0dd2207c7825021916e1fc481646e3806e05fca3b810903b213b42b880570dc64d0a7d8c5bf0b763ec27fbc03702fe490c2e081ed25e101e61f2821d009a05340a88177004e01e417e95349feb148c290866f0b7253a27acd2431fe2552a69ec2592a292c3e7128e13161e010c02090211eb12c3e58788b51c4a34f47fa8e132a9e0a947fb8df929161184703947703aa38c48dd892a9a7b2c3c45a8e251a7a42e643e9547290534f658788b50fba22b47128e131a7a552470e4d3d9f563e6443f948b1c0e17ec7189477222604242eb84490a66002419d4b0f9c4a384c7e58d3d161e0104810cdf91fef387489090a91c62381c0ed846108d254ca7fac57d1c6534f67098d3d1f963d660208df9224242a47188e0703b601046fc8e1d2ab254cc0844e2d8f1e23ea69ece13161f3f2c70e85230a4216e43378b0f1c0e408471892430bf637e4a7495309a7301cc03a817705fa4f9a295c7a30a5533f62e4946698cf173c9ee46b1a3024922305cfc1110650342fc91b486a7137400695950aee0d4c30586b118cd) (q (ReplayFast.packedGroup 6 0x43fc35f803d0142185c70c85771a99185e01e80a10fe64e8c35f8577136e353443f8c5f18ba17d430b91b9231a46c4a388e269fef086c31c4ff5886e107a6b0c0d5001a34c46b0854b21fe00f40508955170619bc46893a10dca1b9c7aa83270d553fbe95d91989ac315dc6b090ff007a02844aa93a3136e449433788cd0c2e24e47a98f1504b222aa6cac03d005d358687f854b1b2a35847988327279238ae33789549ac31b942a590ff007a075c04f90ad0fae2e0c2dc866f11a24dcc49c8d611abe3d4c455953b2ae617ca6cac57727424cbc4684d31801a00f4376802e9273152c19393c88dab4e7c87846cf8cde1aaa02ac5d71f161a04298402f9c564e82006c00d019e00bc02a800d01aa47721f1c603127100be00680cf005d0d762be88808653067c083c211029103162fd8328805f003402a8e7d018a093c1ae8351005e004c13180b30b1603546eb93071cea013c72983e31d161ba46ca8e890d9e041c73043e380aa00340628e7d01aa375c9838e750b16093c1ae802f00261b546988e610c1e4c048ca81d086bb003c064c58b049e032a062c0c506a2031c06480551cfa0f8c74586e9001a03546eb8d951d120d74730860f170e191c72985d724864704a77435d80aa0f8c745857d001a39f406a8dd700ae1ba4aaf8e75006e098c059835d004e041c2fd8e53263a21fc3f488ad00ea148c64cc2fd193136562be90b10c06175c32594ef0f46512c45f40c580aa39f400683e31d16093ca6d801b018a0d74730937b1d121b3e5c393011ca63e9c084435d8afa03546eb80570dd200dc6548cad0166365474490b10c06175c32594ef0f4622ec45f88c1115e4c7449687f10a42148c2ff85fd0d961b3c03a80730cea19c4387868506ba0c1c961817b0c81365601b8263020e17ec6ca8e529f4f1ba49218fe122b930ae826829287c701540068e7d01aa375c9838e7507c646e406a8dd70b1a00dc6578cab04c602cc04c824f0daa0b1c00d801f1a7a15cc74486b11ca6041c730860f2602192c8c78ee88dab32bc655837906f61b547448c2b295e3982615ccaf1956065c13180b30bf6041c7298175083e0b641f084430a0e0424230955a8dab0dec127858d2162180c2ef864b05b21b5436c86a887c701540068e7d01aa375c9838e752372163402a8caf195600341278fa71cc2183c323864b127229042ee87b905b21cac33e8c2b058e007403482d507c6107a7d3c00d049e46e42c6805501aa375c01b8caf1956098c05980991a620b1c00d801f1a7a15cc74481071ca61ac60cf8cfd0d6236ce2e883eb029d3656441887f0fd2246c456915d22d6084c0844d3d80d2019c00e824f2372163485886030bba192c49c87b9083e0b64395867d21a934c6006824f1a621a449124d31801a0154657837919560dec0cb8263016634ac74481071ca605d420f82d907c2110c1688507069534ae1bd824f0b1a42c430185df0c960b64615c6d50db21a8a604c5b928252c3e4568fca95d7133c3e64adb8bf617040f0862a95af0f840a64055801a033c02a4aad8ebe1d6c32448f18f1e1af2465c3df08850ca6a3f924280ab003402a854301aa0e0a02ac055001a232c1948e7f0aee326c64f88f10dca1b9c7408927849e1ecc91286490f9a1a2c37048f191e23a042cb88d1119e22bcac692431cba2e1c72748f18d7e00dc26ecd950b2d0ca62bb84dd0dce0ca474048cb80aa003406a8dd2904723c44118aac917308540a540558aee015244ec50f2229206e0cf821307ca053202ac81b00a920de4938ff91559206e376878b8dc6165a273c057006e139c03a46e3919e234445794130b72234c363c7eb1f5644c229bd23d26d913762cb88cf1f561372273d36d0a6a4dfc0ad881a89bb33e48584353915e3eaca09930926d90c962248b1080ab015419295091ba10c9602a86ed001a0c946ec83531b961bb45c38dcd0aee0d562fd92510b2d0d4e921886311a64e82192c3250019091e123937a864b0a942c5824f2162175c2bb86ed29c2234446a88cf1f5614cc0289177019509ae4c183f10e8e18e2081c79d0f9d015606a800d801a13741a99595161e0d5479e826b1ea23f2c33b88b510fa0c947b38fb91f9622cc40988b50fba3f0c45686771b0e362c01b84e7052e0acc8af881f06763f1c17f830509821e1c3c59087111a21d440583d7020605f402a81ed054d139e2fd8fcb116a1f744568677006e457c56a881f10fe1e14363918d1ed1113601b817f07a207ac29b8fc6864b3d447e588b50fba162c1928f1f04b208347f7801b2af6032a192cf511f9622cc4098037064a11a41ec92fb1ded0f660ec817f07a245ba192cfcb1166204c084832522423bda192c03702fe075408292d5025109ae1aa8f3d161e11347b3858b1fee3bdc8548f1f03b61b8c084878f0bf609ac3f48895263a3da43d986f10f9a1124271848084d7162c7fb8ef721523c7c0ed86e30212076c6c38d8b006e02ccaac80570afa01cc03a818502fa0f64273826b064a0b7c1b746e3806e3fd445688b3116e3e647e787f1225d13ae47984eb0fb11136a3b810906aa2c3c371844d1e3d207e29188199fc21aea3f2c29521d51e062a685ff269a14d2226c44922423bdc0828f3d03d605fc2b88d871b1600dc02b93430fd201ec3d687d328b241bc22681bf038a0a7414d83cf07a6) (ReplayFast.packedGroup 6 0x96478f44d5a4421f3a230c231233205dc152800d03d2185c01e80990c2204142ff81bf024e04a412f8741084611ac08483d525761f8c35d895f0f21114e6158ef686f7003404e80ff0c2e05ec006809d007a02843fd887d1b1a36246ca8f510cee4b62123c2032a2506ae30e92c282f713549788263001a00f405087f70fd61fcc30b837b0a7e4cb402b8c31274601cc183817702f604640d5857d08c23d720d5cfab03564db20bdc00d09aa14fc4aa86710cea00f405087f70fd630c4180830727464cb497882630fe6185c1bd824702f63d72123c0a10fe63eac3fd87dd125a42d443e86e90afa564a0bdc00d0a7e4e8c2dc803d00ae01cc6188fab1f32185c04e8f05249a3fe42de811b02f604847b982951b7636fc33782fd25f6004c1238f2d08a61e040e246d9842a18e226ac37b0c2e1354006803d014242e43fd437b86f64bc430b92d5265a35ac6b786d8924f067c10a8639052652ac0a6437b924e4bc41bd819f04c61afc2304c2b809e02744aa8c9921d11186006803d01421fdc3f587f31f56013c08c809d0a7e015c6188955274601cc17e83070cde16e49f3957507ca0a5423087d10a6a055c9984927924e4bc245cc19f0b9e22e2493c4d50c2e249a1bdd2f1001a135430b803d01421fcc3fb8fab0fd60dec02889270a7e1a5c4aa93a300e60bf433785b92479249e6358c6f0db31bc4493437b801a00f405087f70fd61fec3ee90b510fa4bc426a861706f60bf461580c906a20e4c1cb84e30dca0cdc00490c90f9a43a43c286d90a761aec698c66f0d4130c629f869698570bf401e80a10ff642d46378c6b01920d44698839686f730c429f800d007a028461887f31f564bc430b8955274619bc2dc930106f60de46158d0f1a16065c8f84c2ba60200349d189550ce219d4337803d18624bc430b924d0b7a0d442dc80a10fee1fac3f98fab0ff61f7404e80570d2e01cc7fc8307060205dc0bd83c1049e30ac6db932f067211149b182010212112c223c4471f5930ae98382d11856118429b4c2b843630ac7fb4d2b955a34aa983d30706954cbe7958db708a6527a983c21b1fee127c149530181924bc27fcd59b00e530c6006803d01421fdc43192f109aa185c6378c6b1bf24c0429d80c906f60de40cb8c311ff2149a618c53b18614c06006803d01421fec3ee84d50c2e02744aa93a3249a19bc2dc8e3101920d4419c8337052a4bec00982471c0e11249e38108a5f70b4c16a834b094a3fda978c00d09aa027407f52df807a43fc0398f3502fe3bba96ac00d007a185c26a80a12a9e1fea8a0c04f228148fe33792d8a47b05dc8f8c057247e3412885c2591e1d135606a8617001a00f426a910b01423d2c2be86e90a961fec43e892d1f52095c3378f35064e55e28eed1251941442e26a8617001a00f405087fb013a35546a88d952a923cd286ac1e925bd1c9604c8fff0d1a3e0414f87249fff146c150802c904f152c7fc46d5878a053a26ac00d007a02843fd806d0c2e02747ff91dd0daa13542c5910b06a2552441344d5801a185c7ff91dd0daa00f405087fb10fa1352392d4d52215135619381a30a9602742c5910b09aa19bc33d8fa91f023c140f486a90dca270226ac327009206640d1854b00c20264353875d05ee3e0439287270a360a84952802d05a60b5426a81170696128c9b146d58346152c01e80a10ff61f74030809d058e0d4404780870daa47c47fc90d48dab163403080990de2434436a8561217e36528eec54b007a02843fb886300c201b404e919923ba162c8858351247a209e4138f5ca3bb0184163837b06a2466401e80a10ff61f748ee90d523e232740ba87db244947c68af8eeea3bb152c33b8ff9244a44b62ef93a4a1ab00f405087fb1b5e1f6c4558f5a9fff003401e80a10ff220f430b823123e205dc0d1924904f244b427184ed0c2e04240d1800d007a02843fd887d0fe6018404c825904be3ffc6848d0d1e0a3b742be8fa90fde4e1c8ed86750ce243527ffc54b007a02843fb91a700da477495d86771ffd4aee3378049064e560495d51dd807a02843fb88630ff621f42938fa91b5e16e48ee8f72a5770c9c02481770a9619bc35392df0eba4a9414f82d505a600b41e684a313521474098524983d2075c12c8edca25b05dc118912d04f147c68f8800d00c246642a5806d0c2e3ffc01e80a10fee218c91e4fff807a02843fd8fff1eb947c6006803d0142185c8f8806123321fec12e825f24925524912524980c246643fd8c9d2a923bba8f8c00d0c2e01848cc854b007a02843fb886304ba097c8f89225247b30c498852259ad635bc4a451f184be096412e81e900c24664118854b007a02843fb8863234e1fcc7cc87fb012a031c00a90992a9235ac6b48d6f1ada3c5c20f907d020a17fc2fe8421037e17cc2dc8527025e112433a8671276e0f52413c03d01421fec49690b510fa1ba42be8257104d3e8e7c08fa2a3bb1e748ebd5530bd1462e30481d08c2f14f430b51778cee1aea8b7c7430cfd44be3b39113a0961e9a873c7a9276a195a7f7cfef014143562ff85fd227541be0d1947a9ff319bc9e44fefaac61fea6cac0611fdd35862f994ed0d5534c63728926936f15e4a7a46c7807a02849d187f30fee16e436346179a6235840068617136e1b9c71486e7007a35362bb8d4d014126de6ca800c8c2f)))) (q (q (ReplayFast.packedGroup 6 0x1543da832b1e95329e19f9170936f1bfc351432b80ae00f49d180a10b721fcc3fb8fab0fd653bca028072863301543da805fa1fe3cd202ad411007a353402a90ff01422e0c468805f0b1a26dc19083190656316c62c93730f664b5c8838e1e936f50446a6805500be16341bb803d01422e0c46889550cde43fc4db94ff00be43fc4aa866f007a02845c188d1136e329c1e294ed05a1329e1bb94c70dea533c37a8c7d84ba31e63d994d4936f1bd4a678c5926e6329c70f405f807a02845c188d10fe63eac4aa86710cea19bc9d1846121fe15dc7108c7d18f2447c19086ff0b1638d443f86030d46169c34085310a6a175c02f8647120609644748e0b0bfe23ca02ad411136e1bd41bb8577007a02843f98fab10fe17d43d980552361544e3da90ff1c1926de6a687b5136e385aa7fc0cb21ae53b61d79114a9d30cfca1654e785be0cda30bc3e1034a185aa6dcc4b083d53567f187cc87d7107c1f592558f7633f492a54c780d25492a41c1e328cd51ee37f86aaa8e307a4a7554678892512e19d800b037d50b628683b885bb0b743e85419a5e222bc93254118f6a027407b4c2d9f1615943458fe30bbe46c2132c57b11a2233c4698b831f361fac61691bd04ca49fa6a6c389007a11846a647b581b61ed29fcc67f0d414f9e0fd81e31e5526de37389b6833b07f40ce53c78f0a12b29e2c33f29cd4f0621993f8a76f19dc40f53b5867e0ee2765cecb0d794ebe459881302614e8633f86a6962b1d2c58a537b8a9e4dae7e7862ea69b19bc93151e380a6478a998c75b1f154cbe75381dd1d3140861f29020802b009c00a81508b7f0f442df419d821e0672810d02122e14c1e6fc924d1c614c063019420a5f707d405252f1867e531a8fbc5b923ed4b66468909b256142e63ad87cca05b15eca7947b581da1ed481690b90dfe03cc70e86770a2a00f405087fb10fa135296ac4df0f9942e629e90b8a5631b9c35c523d8dce1ada85cc7b5205a00f487f920f08c238823dac0ed247a40b485c80f3256214f46378c6b0f6a00f471992bb8b020da486947b58dfe14ec28a93d5064246e486487cd0d521e4c3da868b0e56065c2e385f2a17303b491e853b064240b437f803d21724aec07980a10fe614f47188e330b0221fc2fd8e07170e37e43678daea5871e143e752bba47a40b495d50b9a47a0c8428a803d01421fec43e853b2171434e86980a0a57703cc958c53d1bd149ee9b58596a47b48f437f8321007a02843f98fab12aa19bc35186810c7d4906464918f0f9548f6079902d247a03b46f4523da05a00f490780ed08c237b2910c1fb285940b629f902ca39742c43a186aaa323187443f50d58cfa1d1c16850b9a19249ec9e450b18d561aa4333867ea14719bc35d502d807a02844aa93a30cde40b43fb87eb007a014c03980750b721bfc17e817700a61fcc7d5905b8bda1a8c2eb90a2a05b483c87f803d01422e0c46880f3205a0c844aa866f007a02843f98fab01e61bfc351868126365124769502d9d7a3f147604ff78892078ca4f9240816f0d4411880b69fe719f47d1c67b0e553ba60d28dbb8ba217ca6cac5cd20b5362e2b690749b0f1d543ab86ca9ac31bf4355427f8f0a188c3e784e304fd34f61f295169a5713f4625c7b70f9930ae37e8d6091c30fac2e8874e8f0315b48c847258412549a358c6e715a9185e01e8523282219bc62544618dce15e4a7944538cee3cd21bdc60f1dd1093e104886e82f708849e240c98bf64b0a006c37b0c2e05ec00680c91ea243fc06a952c8193003401e80a10fee218c3f5861702f61fcc1bd8d8d1b12027404c80d52a5a38941278f69019216348dc801b001e007c69e85731ece1ac49268ef6849f3eac6c38d8b0afa53bc59385d721623d9a064c00d0c2e05ec1bd80d52a5a25543378e2500ae00f405087f70fd61fec3ee8d891ed2093c06483511a563d9c19b924d052a114a1bdc61702f60dec7b4857d1e7a003401e80a10fe61fdc3f788631b2a118477b8ff31dee00f405087f710c61fac3f987ef1f5615f46c38d8b054a3264a968e2512aa5124a7793a30d2e015c8c186750d0a4fcc03988e1030a21441844461801a185c0bd8f3d06f63da42be803d01421fcc3f78d950f020d443fd87dd08c2457c7a844618c2e05ec0068f3d007a02843fb87eb1856152c1bd8f690afa1fcc3f78d950f02469c3fd887d00924664193846102ee1c94337867b1f461ada6cac03d01421fdc43187eb0fe63eac6c68d891b0e362c00d806900c254b47128c2b12aa43fc9d191831dee19d43388f510b723d9c96191411b291e06006803d01421fdc431861702f60dec7b487811dee36ec7f9cf5121fe4c4429d952d0b724ac26ddcef7007a02843fb88630fd61fcc3f78fab0afa36346c48d871b163264a968e2512aa51249d1869700ae460c33786750ce21a042dc82fd1a723d9c9618ff307c23656ab08f1e9933068c8cc47818c2e05ec006837b1ed200f405087f30fde17d43fc883d0fee218c3f587fb10fa3cf404e81e91856152c3c08f510cee4c446d786bb0d6e16e47b387850dca1f3c2f9863509c605dc2a891cb04f130aea96902d1c491e0630b817b001a0dec79e809d08c2559a392c09d0d4e435439244618c2e05ec006919902ee07a401e80a10ff220f43fb91a71ed21fcc3f78f990ff621f4118827908c2) (q (ReplayFast.packedGroup 6 0xab450a5543807e07ac1e88126aa830f4415a4f9183ea0f447c880a490b321640df4bcf80862f3a645cc8b1912107aa9ac0491fe951be2a586a8a04f218c2934f2783ba3c9a76fd02703c607ec76f4d099a124dca3cbc79728dd4e863ae87110e3a4e82a99c6ff2a6335345bc551787ca545a832d06503e2075c70454f7a9ee38140ee8df6aa2f013ca8b552d80a64d0aa1dc1b1287608ac080800722d520a62b693010fe622b441455278b02478a18ec31d0622107aa90c24908ae091a8bac23522ea505aa8bc5230a4219bc2dc959e85eb15dc9ab42f185e20bd420f5515875a1c921c3c407070d544e6178522a9ff19bcabe54ed8242148292fc44924bd4c062c19300a9d716e48db4387880a0e1a7b6c43100a63e3405c82df1ed9539e28a87cea4bf1534439502d807a02843fb88630a461fcc7d58f9b274651c48165013a4be17aa7b6c159098e404a40ec81d0311055e0ab8f6c87d71fac1f554db8a8a173ca05d129281553560fe8148a99b08d4a0b5489834634f2947c54b251d51c66158918a8230f948b88027280b068c0a442658af600f4132859504d209cc8f15065a0ca38526b6cf9b1ad930be337936e923318fc9ef930d1f420b9c4858c2f12314ff66a6806516f113aea3384490bfe08cc275847ea79f134c36f53079f2e0ce28fdd1fb2ac14a0e33792829a1b0dcc68646d587961b5296fc05512aa4aee337832d25071bfc9b75255840e4732924c4fb21ed47c601e92baa217143488a505b9f420d4418c4ff5878a0f241674d6da20635a6118930c9a9b1d7435441038a1a040a686c375083d34264d09336964f148c290866f0b722c9a615cfa10d8618fa593c04f067e0f94110959e80ab255433780548d2f07c40f48dfa80ab1a5c190872500a92ac611a946692b319bc392c5451ac11a5e02a80df03860e2401e86970e4a19dc7e5829704a6207c45a88b715623f1c3ee912505be109419d80a5061e130423a876f03ae52dc42547258386015401e8de301421fcc7cd8fab0e4a25642c2857f261a4f7c43f82310bae17d432347259bc60da43924959a1fe3882392cde30b02434a34bc1c32a25185e7bc86aa88a3440c96992830e490fae2a28c2a838701540e0c03d01421fdc3f58545274616e44aa866f185505d61e28ff480bf143425a405580aa017c6358c6f0f6a384ca08803d0b1643fc70e832102ea070c065805100d2019c0e08955274602841e6866f0b721fec3f990d711363eac19f83b1075e04240f783eb083e10ec82d43eb8f6e1384a9084452911070e02f805528221ed470990ff1c3a0c846348c6d18d631bc01e823104ba097c12c8e0703ae02943fd87f30fee1f747cc91a710c6148c290866f0cea19c4a338109067e4f1497882d1083e37e49e783cd05b604142de85ff037e049c479844f02f206043ec41c1803a003c01e82cf05aa0cfc33781090a4607bc9194175a822015402f87b51c2643fc70e817506ee38cc1a883210b1600f44aa80a10cde1fec3f987dd1f560cdc19c8009088a070498386030c8e175c9fe41c1a5e2535c0848ff71c0d05d61b8835118d631bc01e825925ae381c0eb8ff7014a04243fb93c510c6499202fd41100aa017c0ba81c1064200f405087f710c61fac3f98fab274616e44aa86750cde162c1f580cb001e0144034806721ae56047ab8073067e0ec41d7817702fa0424a6781ef237e070c8f88f050c2e536a1f5c03d2822017c050817500aa07043fd87dd06a20ddc228810907d63fdc19b83391e5a002422294d71eae3c121f5c05f06a200f405087f710c61fac3fd87dd0fe6255433a93a329220cdc0048f5707d601ca228c37706a20c8401e80a10fee218c8d387eb0ff61f743f989550cea19bc9d1833f25e20b4419b83cd00120f04a3880731e0a0fae0be81c2838308c4190803d01421fdc43191a70fd61fcc7cc87fb0fba2554337825907d60ddc37a94c7299e070408481ef00ae3d5ca338edd1a5a185c96b43eb807a255433793a301421fcc7cc87f70fd6469c12c823110c61fec3ee86710cea0fac08481ef00ae3d5c03991bf02fa070ca418f2c87d70964190833f25e20b4492483cd29d634246868edd08a23c120e1cfab28921d5c0e141c1867e4bc49e282d124920f141e692d729d6343a0bac03d01421fdc3f5817505fa1a5a0bad41100aa017c1f590ff1ade35b46b48d6b007a02843fb88630fd61fcc9d185b912aa19d43da809d0382015c7ab92df00e605dc0be81c30b1605d47ae80cb0dea006c0078069029e0f7c1a694cc87bf0fa41ef910a83873eac2be94ef164e41420e0c05f00aa50441c4823121fe35b46b4803d01421fdc3f587f31f321fec3ee89550ce219d49d182591e2e075c02b8c311eae01cc064817d03860704227800b29ce2562228c0570fde3d5c06443eba1fe35b46b4803d01421fdc3f587fb0fba2554338867527461ed41c4835106720cdc222800905364b7c8748073030a05f418489591096113c22889371e2e16ec9698f5a86573eac3f943198dfe50b202fc0550f6a0c64190805e86331ed402a941106320cac1bb858d0dea531c4aa866f1a9a0b1c007801d00ce0b541f58ee7249a22ac7a443eb9aa235541f083eaa217495420f4d4d8f6a35341bb94c71aa235549e292d69a9b042411887b5007a02843fd87f30fba3e64a41910a8657) (ReplayFast.packedGroup 6 0x42c1b18383038600f402a80d7021638c40f880a5224a38c42be858b119a17d42fd8e0710de0964103919529f50d8e96f810b0386114c06b805506c615f496f80d709d637622a7c66f2aad13ae3288321009e1b9c8ad85931baa234419f83e50632143484d8fc106a21ad2229c0d725be375a0e1c453021601540e1853d01ae4b7c1b1cbcf1ba1070e0e180d706c637541b3c53d25bd0d8e19080d706c614ec1c181ef01461fec43e86cf24790d8e06b854f187630dc190804f0dce15f41278dcd03b21124a8e94e10bfa2344467909b0f5a3f0444a949f247a0cec1b183670cde19d4338829521d613aa2a7c6e703de028c4d0941e88a7042c02a80d71bae114c01e92df0a76173c2a781090442057a2a7c5cf0642035c63786bf013207bc05287fb0fe621f43f785f50dfe51ec5bc85f30cde01a414f86bb0f0a18d4ac4863888a31b9c814415f809e0cfc19083e502bd111e8f586a8838708841f2833f009e173c190815f82a2009c8b8410b81a2111c02a810b02be14fc06b8451038614fc2be8c29179e39da228c57d08a222b443f85f52ad51146a0985b902f5057e01b853f1f8a0c84a0c88d082170154223845301ae114419f80370a7e015c08c857d0a9e0c848b892f1052a19bc29188ad1f5621fc3e894ef0bee17ec0af810a8a9f070c7444451806e14fc59388b70fe200dc29f805700e605dc63340c9915e0324441444781a20154228854f0b4e14fc02b857d0212111ca7e9415237e1fcc3fb8fab10fe1fac431931f0eae460c3ba8f5a888f111c73a454f80aa153c2d3c1190b4d400e9a88fc48b4f14fc2be85a71853447c468909b115e220ca09861d2561153e29f80d70386042402a804f08a214fc2be8e89185239842fd91db0a9e1f9c456882b287530a62c582590d87183c8ca94d688a301543618450910f0c847fa46c3823218542d340c9a8260324291445188a614fc02a92df0642114429f92df1cc2042444392fd195a32a402a81190dfe162c2be951d0bea14fc3614451995632bc0278099021e440c06085cf08a246b42a981a523f51b0e98990030c2a169c2be951d089232b465480370a7e015c95f88b5115a22dc3ee8f991f561fc4a33931f00e609b43618c28a62708c495f88b5115a1f747cc9466a57f00dc2918521019319d433880c88b4f00dc29f857d0dce1ac47e286750ce2234446a88cf21363f04457931d125a3eac95894912826361ca77876d0b4e4afa97ec4490a7e00dc2be8339293e216c45688bd0a464c7c96cc66f22d1456e37386510f1e4b642c94d0180ae1ff4838934292473f14468909b263a340495848e98cde0bf44db44198192220a02ac0d100aa035c20c8dd71ca600cc02b8e6d02fe14fc474866f27a523a6474841900aa035c6eb853f124639b2135c43b04d5248e19080d71bae394c0bf803300ae26dc34089232891409e12c864a8833015447486bf01ae0c8497e8c6f1c2637e48ad866f25be14ec01e86ff16f2106420381af0be6429c2dc90270fed456e8ad92dea5fb035cab152018bae17c28adc53b064251ea7d7c03100e636a46d1405580aa23a406b915b1b96010406b8c3b186e0c8429e8fc511a2235446788af125a148429185c30b7a19bc3388faf22d31a044db4faf9f561b9c2be8fae8d971b9c2be86ff0d461a0498d88bb117e426c49686b90d961e143d187c4a2b714f47e288d1119e234c4578fab0fd6504ca77931326fd3c9630782591e493d1629d947a91d3035c7a288e91dde3cd470e87d91ce923a606b853d00aa37447268e6700ae23a27a2cf4508a5437e37f81029f5b015c29e88d1119e234c4578fab0fd6148c98d934b00e93d1629e8bce80ab035c29e805488c300c42304db78f621caa636d2cd22d21e5a474c6e7268641c4a0f47d98a7e3d82085c10b11d2176a223c1091d1239b408c857d18da1f9c45684470bf61124466886125f9111e6568ca90a7e010c29085bb0a4619cc33c829700ae15f40398075030a05f417f87d910b6221497e85f9088d1f6629f85210b76015c2be88bd0faa460c085920106ce1f62636ce890afa3f5443f91db25fa17d4730844504b253ec43747759b6e015c29f80430afa0a5c9d180a10ff61fcc3fb87dd1f5621fc3e887eb10c63d1497e931f29de169c0af80730a460d9c1b187750d06061433c8fac98d352b4aa1493784b2535a229c45301be035cab3445381be114a46ec10f2aed199635d82b508e64bf2229d15b08a603442be80d72ac219dc021811918da375c63480a10ff61fcc3fb887d0fde218c35d85f526221e1430e8e310cca437c08446658cee010c0f780a50ff61fcc3fb912510fa1fbc43186bb26221e243c685a70b8a237449b868305330a64332515ba2b6037c229c0d71c2614fc229515b81be035c8ad95679c3a14fc96f80d11ce9456e068915aaac314fc7e588ad1f564c7c7e588b510fa19dc9448252a2b7035cab395610a7e015c7e5915b2685559e7298df92ac714fc02a55618cee375c0f48055214e270429d87fb0fee1b9443e88630d764c443c285b90f9e17a42f9851102d606baaa7d2270c211b3e37f86ceaa9710cc18453c78f1e18c2229c0d71c263cd422993c6889b3f2c45988130cee11329e3cfcb116a22b4129887d1f564a24a2446b5859e0b4414a866f067a1ad422293c6aa8f00ec0525545940a))) (q (q (ReplayFast.packedGroup 6 0x3e6c31680810af62bcc6398c2723792bce47b857b15e601747cd83c7079633d2579c08104fa31348578543181123de316827d01021f9c46788f715e62bd46638d33189a15045364af595ea34cc639820500a62b346894af594da2bd42a08c4c95eb081410586510af62bd42ca8c4695eb194485785c10c02318a579c8cf115a18b413e8081008a20e4663820526e60f241e28d13008214f42918fcb0cde0cb416a8d7295df0a5c01f954090734dcc699462d84fa0204206841117ae26441308cf30c5a1f9c57780e3189918b67cd8bd725fe22ac69b427d810215ec1e38c891a3609f49698af5190a163c45688cf01ee0104a70853d0dca148c1968c2e84fb331c0e98cb10ca24c344028f9b107a233c13e942309c6445465b40818af6020441c8cb103b617ec6a58651119e23dca11862d237632da41cc40d082206c413082350af620e40828af30bf6489ca0b4af3846a2bcc57acf9b26192bce3f38aef01c631ca577c053159920e60718838931f15ec8be48399072344c4c78c46907308d42bd804b15de31cc32881db0bf6352c41c88f704f618ac0bb85b90da92bbe02582350af646f47cd88cf131e150c7e28dc50b124e54868498f8af608d48de917d100102062068411036209844c780809323012c61d488786820134443498f846a263c11194770686038c9a28aed03aa311c67b85431f99263e07182350af6263c2248c6300a646f440088030fd636944c8821f1a062b360bf93cc9323318c11a84030822448468181af02fe2b324c7c235078e263c63191bd10021eb44c88aef03aa4484681499183a6087c0df81051a05263e0ec8aef01522dda040c40d082206c413082350b1e02046ab80f68103163c04080f703aa022c64240819ab6103420881b104c208d42c7898f132203dc0408af315da0ec457b859115e9356e2068411036209842c780f70442321411a8d5b1846325494f88ab196d356e19f8c95052e00fc7414d5783620f1c651844903b22bbc04582249a973e6c7cc91749a770f1c1e58ae89a3708c41e383cb15d23222663c60f29c9309e1188c269813194401b8cc719e629b4a00804b11a205dc4578c090da933d65a380b8984f0f1c1e58ae91a652cf649b8ad1167a309a61bc58922c52cf6666857b01c6314c0298543186e33d468d8b3d1aae490c456886311a63f146ad8589272a503a68dc0e318a600dc2a187270e32013469d867f0cee3f2c45a88ad1f863eac159853505fa45a259ecb3d0446352c0548d1b110e34ea68dc7270e320f1415283d10cee19fc5ed4b3d8ae21c9c38c83c501622b7c1a183411a36352c69d867f03be0f4433b8b3c986f012c61b8d571877087c8154c378096038c1e383c5186e0d0c10e850d095530de30a80970e461c6420784111a961e843c79393078e0f145258a6308e2270c0548a1c984f309c5684c298fba2e12613c53d184d308e18f9534926f2b4406b893718a6150c6118c27a5be323a5f5c57724ae447a49bcc2315a2035c49b853d17d64b7c61c4beb81ae104420181af0aee015c96f8c8526861fa43f388af1f56504c9848532926f308c568893701ae163c1b38c3917d6015465b85cf00ae00dc1e28c271176230445787f10a463f2c3378d391929309e02b85770c064cf249bc0d7126e31cc3ba8cb0926f1944207840d080610441e389371a12322c2fd857724a24d5a611c0d115a130862bb925726e5307e9a8937297d7035c2a08c3897af083456f408b8b9e022a5a3c23115d3183c0e84ae7841e2b7a045c04703461b52040c081011642fa56ec73b1459089e0d8822695a3350c2c78ad115ba2b9c5ec83c507960114574821d28092ba60668cd90af601146c88651211633ec5748051166e348c5a2c10525552cde307820b29c92ba667d8d910e321ca485f85d50b822a1a573cadd1b22350c6848c9a95bf1824a724add95a2163ca328bf695a7088c2b8949295a3350c2c7840d080610441e285171b022d1c3288d9115d209d4137827715a611ac2378adf01fe44840d78ad101522b7256fc58f168a2fda569cd81081a100c28b858f078e0f145698b8115ce2cdc56f80fb01fe09640d1822495bf10342018411224208340d780cd04c12b4e2c7840308220f1c23c8bf722422d140d78adf01522b4a5a2c0cd19b24c34400909b222a4ac46cc4ae99a862d1c3288d911b021034201851717ae0f141e38c1f1a86163c201841117ee448467d81eb168a31740d7817f15d12f5e6a18b470ca236446c0840d0806145c2c783c517d62fdc8908cfb03d62ce40548bd697ef003407d4beb9b0211c46a18b470ca236446c0840d0806145c2c78b4517b3003407e4b458b1e0f241e2800d0a7a03ec022912127ae0c9c2a582cf01522d125a3cd81081a100c28b858f078e0f145ec8c23184e29ac2388b4718522fda5ecc3c7078a2f646108a5908ee2d046148bea97b30f14235846d17b22cec51f8c2981520d3c07d901101fd2c9e65089a19f2a48f23bac54325bd1b2e7cc925f23b51ad6087845b2aed18060f993c68b4f1e1486545938e961caa230c0d101ae01542308dcf06ce384a275d2b110fa23543fe446180aa13ac2a08461179e399c19086e70a8200dc56a866f0d9513ae02a853f25be39b2229d58d119d0156068805486c7449405141c38cde48f2085c6410c0101561b1853d01ae) (ReplayFast.packedGroup 6 0x3e6c3f5853f0afe30c49269400983f14fc9268b871de921b67cd887f017217d49c243eb9ec23bd40368265006e0fac7b1856d0a8a173c83a93d31eca3c74436937c87d701b413281f1266e1f5c85687f70cde16e41f5486b8afe4f7cab385d7105315948d848238b06500a273c603105109961328e2309ce56a408486c78aee14fc36344e7821215dc01b8f6304c614fc02b85bb246e1fa445d807326da05dc2eb85ed0b72003427345bb8aee00dc29f805705ea4cd446888cf11a622bc7d587eb0a424db403a85bb02b610c441185da84cb04242bb8e231b0635fc79d8265183e3d8a132ce231e76042401b853f10d639ec9a48b83013e0994ad355a99cf621ae084853f22423bd443593ad0b724d4c55a8f3b1e3a44f4ad3c00d1d8521ae30185770a7e00dc02b88ad116e218c3f888d326863cec0678ec3273650842c4886a82a701742bf8152ab4b15ec8849388931f15ec11a80b9131e2002ad1c57724b11b8637891150be254ec37044f5858213d2174c2e90059568636284c92b3f1d9482587aaab3b3b0c69e8ea2ab3719dc9194fd18b823f429a3c3270e4926863a682d689cf150c01b9413115a22dc43187f111a601d42cb886b0d7e52bc3768ec31e3a17ec273486b8b2e3eac7cd886b01760e346158f6490d73b0c9f58ece9087268405142b78aae4d1a157c03510d221ac42187eb055d0ac615b80050561519e3d68fc128cd44fe14b86bb227e0cea9b5d36b12414ede02193b68e3f1c4c38f867e92d31dcc3d349338d8a1e9c377893312d156667f49197021e184c96753258826101419853138f1e4c4a430c86112494c3e307933f25a2096c9849324a2eb15ec8ba8a6c86ab15ec1aa44e78af621fc01b857b0fce22b4a098523261e139aacbd30d24ba0bd2acac231232b183ca6b9255232932964578ca4ab27015c99a55898aca499aac3c5830b452c9e33b8b26a3d301748f453a78b221e949d386ee89f30ab4ac344f5887252ea1fbc4f907ee13d2abec5a301f12da659a838d16d155ee39a902fa05e4ea25cec4bb09722e72abcc6ed0dce3d92abbc17f24fd531e0f881e91dfd2b762398adc80ab098c02a4315862a531a470c67d11c136ce0278db2924f173c4935525862a549288ec581223955d606995429ab7085c6ad52ef821e4bba857c047215d0f8e12883e2a98710cca614d518102354277ec58f1df90a9e01f82a6a59f026c967545983d6516203bc03300ed506eac0941aa69334249a45321809e4c82965c003259555ce2c1905eaadf1ebc36d53538c064d4aab6cf9b1f562462ab5c60f0462072aab3c05d0f6616240a9c6df0db60d4434081529fbf16247ef55638072434aab0c53d2059555e01e853d005d45d64689175119d450e2639142aa87034400655418a8654d61b48d62a0e3165c838927ea9fb150c5e753358aee150499a54d59f5252b684e917ea48b0d7c92254918a7e499a95cc58520bd43162dc92b8a0e716048394805a18a2012a32c53f02fe48d691a927ea87716e4a0cc19f236d505683593dea81f136c1c25233807a48cc293439386ae0e4c7ba540580ea50067b6927e9ff73fec40053d38c12082431b46b58c261ad27fcc0331ff14f1e2229358a1a70d5c86953b1801a03e29cac0db08c10cf67cb833ca2eb1eb47cd9174a4b300f492c5393900222ec4688c2b27614de6374915ca6eb0f6c82593a8a583180c8d887b30bba4b043e253578dda4d462cc934b91a2426c8ae533d8b7221b2989c0a916114c261059462a5fb08d4986487787aa21dc18652bf809e0f9416b4e5f9d0a39440f08e5ea56f012495b809498cb079404f416f8b6a05bc08b4873809a3192430c82f10c221ca630cc612635495e2b29251846224ea8e3c215033e471a913c047078a0f2c0cd94d4a3f70f141e59056a3d700147d94fc9808e3f228e3c5cf029946ee0408d578c1e0f1c1e58d56820f0f141e5804b020d46b60408329878a0f2c0258328a2d30f241e2804f05a9458e207840d06f9456e01b8041188d43ae46987eb119e3eac27350d184062b7a857c19b0da9422e28e812ea11316e4815c1a9238d40460d4854b0bd53eb606b800c9b4b0f1c1e2850b067e12aa6adc3c7078a0d0c28584aa9aaf092c0e84ad1a2320e5a040c0810712163c0068ad09a971bb4a6f4d1b98fe08d468d4d3b928e1d92568c58f01020e2456880fa9a6f0d6469b4857806e3eb21c9c857072534de1ab8cf09a3f194402093790b8215349ba4ad181020e242c7800d15a234046664c3b8aee4e02568c58f01020e245688c3b001a011468f8cf507920f142bb8d0119be1bb4a7088d111aa426c85a86b7257a19bc3bd4d339f36233c37694e09a3f334c680c53d181301746044cf5808a0f241e28345211130ee0408c278a7a5422611c3572405302637683571ac52dde23b8ba6967b00dca224af787122bce2c7800c95a302041c489378b1e2f6247bcf9722bd20e62a08d008c5b0c0c01a86ed288909f663d83031af502065688937167a020413e836701c631fa13ec08104fa31fc4438cd30c5a1b9c6788839187e00d433b91bb103d20e60408541187d18b6040827d18fe221c6698c3f0a8230fc3fe88d1115e3f2a13ec775187d02061b3808104fa18b447b8af300ba15ec7cd80b904622bd469d883911a222bc9298d1e95eb0d046114af391ee)) (q (ReplayFast.packedGroup 6 0x145447742b986e217943898e230c260a1c15c816712d523be21d82ed005a517402481ae857302142a985590876184c14380c11b020f1406b829107660edc0d790ef05da3f8c17986a2818302142aa83710bca15443898e230c260a1c06081670c8d03061b880850bca15542a880c10c8d0a1e21d81351e39059e1439334810b0ae41b885e508760fbc38883c51fc61404a698b5d1c46252c0428f79136e059c761834d13310ae61528e23010a0e244c188ef05720c844b242b993262d740cf8713026a388c99a8099133610ec1e282ed1b020ae414f8fe30dfe533a4c9c99b16ba0dc42f288ef054a388c042838913060c844b283a513260bb414f896a9337388c3898b5d0346067c1b885e5026a252c4d5854501ee01a44b5d1c50c9125964ca89ad12ca1ccc8c593c105c226e24b2c99d132a39ec4d648ef96ba388c042898308762d44477873d16c21c8458f48ef9c4602141b885e516ae266c8e28b6d0e262d0c4c18b5112ca134457c818d11de25ac1ed4965810a1c4c71183711686266c8e28b6d0ee617945ab83bf13062d442d28759137e26f40cf8135087605d43ae83db16c625944b388f311d6197c0c68b6115f236044d5c0c12669266e04287131c460dc45a189bf137a260c5a885e516ae2d6c0cf813502320a7c1768069266a2be40b1818d11de25ac1ed8b6d0f7e2dac39c862320a1264e4d589bd132639ec4cd4e2386e202445bcc43b1ec9252e43983af28ba0504058461381361c4c21d83c516ba04d409e81c925a6073c14384d1266a1584309894b1fc63de40348ec31b0226da4a5c6ff0e221d6c4a54b5d86e210ec28a89f6810b1bfc04244ff853e0b4a042c3b316ba1d2c27f871b0eb602144a5c7a10f89021621d83b316ba534c3a583f109fe106c09a894b03a60dc429d898316f244a415b939d0a2a181496480850a8a01ac96f8e228c0b154c2b0863689ff0f1421d83b316ba534c33d874b09fe18141f8813506e2074c4c185e50c7216dca3044ff88760ecc5ae874b07e204d4a6982cd075e252c0e983710e26024476f841309fe02c4068855300d64b2276fc371076610ec5ae94d30e960fc404882910bca1c4c1d7813503a64d24166894b02ea4e0405880d10aa2155499a864696bb1a8ca6783af1296074c1b887130876462c1488091035e15140a08edf16ba02c406885510aa6155c76191c500d61b7c176866b8cd61a325aec13503a610ec1e289d701ee07240e78b5d0ac23b0a76fc43b075e074c4c183c50c721d1ca5d910d053e3f8a72fcf3b1cbe3b7c0fb8f269cbf3cec72f49f78a9606ba4a5c5670ab2026c04b81d3130618dc28a89d686e3260c1b885590ace252c14893a70c6e27da9d3c3af06e2252c4cb539385be4f0273dc2df1cf54e163ae86a6a68f1a3435343718dfe0dc25bcc3af26890dc61b8874b0e220f1435585011ef10dc621d83f1033e10ec1f7832106e20e944c1845f056e44a46a6843b07e20fbc1e286ab0d5219ec30286370aa63b0c8e286df16f10dc621d83ef0642353421d83f108be0fbc1c483c51fc60a7c9a3938506e201a41769111137626a44ce89950f6226fc4d889c50d8a4e9a9c2c43b07e2068c1e293851fc540d63d290352a954e1622f843b07e20fbc3548ec30ab6154c82f887301ed4d1e21d83ef078a3f8c14f83f1026a050422f8713075e4d241699347270221cc2a98ec30d514d1e0719346a70303dc4eb8069039e15846c0534981d64d1e09689d6a66b134482451cd8b6e1e0c39551c58eb6134c0ba518b899e1d7417b817495832b0456192c8a09304b413044ff89a213fc0e489d69ecb0a3409e81ae9ec71c440cf83f09e9f08bc8c582249e773cec7a78e4903ce39527a7c1df20913cee0fa8ede9e3b0fc438b81169d870bcc7614ef58c52189c5434ec385f20bb2389c43b099a1c4c28b918f11921bfc3e24e7b8e664f02711c46119751c4e143828d0e26133471191cd1fd1388e2ae856127091c4e21d84cd07e21c4c8cb4b538f1e07e42e08b529b0b2c645908623162d360696494d285db05048e242e985da0ba26bfc2eb018e503a684c441280e023ca2f4c1f8ee641fc1ac935e87d750843f3426584ca0fac73d80e502120334761857b01c23cec6c08f630a7a4dcc9c09175119e3bd478e8f9b040a043cab5930c87d709946c08f6307d63b0c06a80d91e76342408443eb807a36047b1826507d604240778f3b266e07c43fb8863183e149cacd866f268e3d3a60fc2651b023d8c2dc85c127fe3bd2461c949271d0fae01e853d07d61fcc3fb8b831f56218c9c985210a463e6c48c43eb9b023d8c29e924d1dea02cc04e858f01f6230c5c38f1c84cb09947118d851cf636047b183eb1e7603746bf8c1f1e390fae6c28e7b1c4614fc1f54d859b0a04247b0c56f2ae536162c782649b03208c0848f611cf63d9407080cd1d863cec9a48571012e36146c0853d22423bd4020933529c21b949609578a66b234446788af1f36148497e85b9156a3c727b2c82304c93d867b28f61013a4ec27b0ce23013a15b47b080f50b0e417a7b0c0dd1ec13d9699a80d91d8615b42a3907523e23d9299ac1090a7a4cd29c2c5552b314d262c7857b2b4d4cd699a80d5205a3b0a99ac58f260302745fb4f619ec243cc73d4f619d86360e3f9853f260135fe0188ec31b0635fc63287f30fee) (ReplayFast.packedGroup 6 0x20c0a29407277610ec0d7808709fe435c42392631ffe02445744085811e021419840838046020c24b84990936269a041c08d034626ac011808d07ca04d40a0841b0106125c21d81c92aea1c4c73b8dd90a1a39fc1818b9283930a444d58023011a04d420d8083092e1264243816703922be47378e451cc608d45bd4af98522008c0468141092e1264058856f0a1a03f24d5c08d0282008c1f2841b0106125c24c8487135602c42aa88dd016215bcaba829102ee19dc79b8f5b1e323afc2bd82350346387c01b854323c526ae33b8e7687e70fcc8038e4a87e707b40ed8e48811b10ec14881af00fa021ca03808d07e6008a432d49914590fce35587c10d4e1d7424b8499090e126c23483c5134e13f494a84ff07e61cb44328b1f162225ac591486593562be45f78c13182a1dbc18584c510c92be63988761128e236c3988af9180e0c2c5f44af98e622be428e8c0095f3251c46d830b250a1dac5f949ab981e30145f68c0d17261ce4314876f0866527220dc08d0522106ca0386ab076e26aa20dc09d004610ec0a0813507ca1c4c20d49f78dfa2fda389c291011e0ecc389833101fe161c042905e88370234011843b078a106c046829113573584980441b89f60edc18942af8a7e4b7a057d1a30cb50236011850d0046125c24c849b134e008c148843b012206bc1f483e5011a26ac2f2853b0106125c24c848709360abc05787c10836151407f441b826a42540588553010a3b0c35140af8522106c09a909501220f143e280af0b4202c407e85530aaa155c03491cd05460bb2157c49b09fa471427183cd02ea31dc6bb87c506061b94157839a9357008c24d853b0106125c24c89ab1f9a269c7a949ab9356008c21d83e513ed023621d8141011a06ba4e2c56f016126ae2878022935315ec83849a79b0a26a44d38c0a935318a43138c02934f189460349938ad25152477c5670ac200b2189c3130d55181e02293d886273e2435040838046126424d843b0c720514041850f035d020e0118499093618e49dd84970092020c08bc31309fd020e0118499093618e49dd8049028a125c2e385e71326159c2b086090c0e045c04188ee9327008c24c849b0c72178c8e2863b0aa21912477d3852835020e024808324e121969dc87a88b6705bc08b85b30bd11de62d985d48e270a4484140858ab2154c17440238876021401184130522145a265c76b0996439a22ac4c308a912de26594a6861711d451642bd8ec2468c32b42b9934626b44e289bf0e6625aa008c9b5002200b2060c9a7135200b2057c0910522168407f4023810a02bc82680230182134420b91c5078a430c3e181a301fe1514143c3712b0d09ae362935e815f0214011834b13061de4057802304d62c5c06084b7238a0a1c146c7330e722daa143cb2116462c7c57894a684d70a34a5c40239306264c2b880231fae4b32011c2911326260c01187c30c71008e4c982b90ef202bc143857111de4d141358983018212dc8e287130c722d045af84f50ee6008a135c9930c2a025c3bc80c1096e0ae48e280850e26260c21d826b0c7218149a294bb05221c8427a82bd054a1f0c176807d06162bfc58189ab160d0c2e4328af916522d0c5b6877306152ca621993da95f3253c48486532aea26f62c780fc90cb2ca45aa8b51169e2d3421987312b41008e5af8b2b16962d6c5ac8b050e661b14889802286172db45988b65160e0f6c36282df071a259c4998865109e163c059830b00da03f24d5c7330ec225144a6907f10a20f6c59a8b0b16d20b7caa54993937a068c4de8141087602bc1e280c1082e430c4d5808513260cc416080b10ade55d407e4993878a030420b90c3137a050405789ab09a2471404289930e4a2f624c9c43b0e42264a4dec0af078a030420b90c313561de415c945d050e23bc21d81af00da0fc439682a513792ba69e49346937b02b4a038afb163e1d84219894d10a20c3416f8b0c91df10ec0d7806d07e21cb4a2e804d054a025ca0380b1057a01f4477899d137e265416f87610866560a4d5c13d045102be06084d1010a1c4c4d58555039a074422f813d16f21d2ca2e80af069626f2057c0af137b0c9c93149ab81821344389898313560a347eb845f027a1d2ca2e9407137a3dfc9318ae8937b182431a49ab8e260304268936292d71d844a5d04b07b51de60e980c109a20ae48e280850e26260c4a5896b03921de44eb8639056e44a43e186df069626ac4de8af9133639740f78f0a95f339940f78f12937b07640f18e69133639c24d5c26513363ca47a381d71d0d266e374835917a51de64b581a30ef120ee04786a68ef31de44a5808517b11de63bc91c50dfa1f123bcc0c109a2074c8e289830ef244a4883477983a610eca5d80c109a225ac0a091c50ef20b044c94779a38a0304268896b03a61d1c3d0877922ce050441d899386e202c241dc08512961f0c21d80c10e421aac04885450d4603f441d868c92d7252c06084d1238a1c4c21d945d035e01240e9826b200a01f40e9826b28ba4d8c1b882871cbe02c415e802d12cb156c2b0864a9297140c0604613821207e40f38edc86e315442aa864a818310ec04280c08573021421d84cf0183145c7b18174810b021430982870aa6156421d80c11b020ae41b8945d02823b0c17489b686e30ae40428613050e03042a98559053e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13140408263081e1034287837f078e0f145cf8b89173a2e6c21184a909e62e94452873b10ea0f52262c081081e103415284c5042e0dfc1a48b88898b3f6c040840f081a100c2088db1194615e410c81ff169234a42fd9322803300641d3c3c7078a2c147f68935074e11cc23a8afc874f0f1c1e28ba708fa2bfa00cc3c7078a00641d38bb3174e2bfc3e087c317762edc5dc8bb50ed61cd49d4862729350e9e00c80810de21b9447d8905074e1304262839510d23f044ab8bbf0f822f2a4abd15f206124163e18996874f0064378808111f60f1c1e283a708524ea48188945128e405c4ab8b8f178212bc48249578de21b9428787c11b62255c5e689051731255e60f947322320e521d3cbbf15f62f243e08957074e2f2a57dcbbf0f862c1c5e48add0c4e2f1247dc3c51752143c57d40198102098c1e383c5003223ec5d34afb9b62103c20683c506b20dfc5cd48fb89722eb421781b7904213ca00cc4e30102098c2118019097213cc45288a1114621d4820888920fe236c9d481b70f7a2c7a0dbc6f1081e10342018411078e0f142578db10af22bec5a48add15be2c2469481b711f52bee5e4876f2982241484381e115f5241639d83d509df0a941a3401989c60204131840f081a100c20883c7078a2e3457f8019177212bc48284ef1691241627183c70102098c00c83c7078a12bc5db9031054a46242b8834e89df0f1c3138bb48033108c3de8018815f1b941e383c5015e138c48284ef04c62c045828109095e1ef45858423164600665dd8bb7003247fa591c423097213cc45288a1208241fc9d48b1f87b62f2a585c3c7078a2e9c5d68bb1085e47fc84083da960b0f1c1e28b0508da2dda582c3c7078a2bf42358afe96031c8c38c81d3160204243bc87a1042a08645854b0183a6085c1098b0a89df241405786f11b7a1b946a884ed09de2c145804b0b9956342c01c90bc960b13b408486b912363e6c5828bc709522e42582c26f20e600346724b018212138c1e383c5095e1e743de8db5160209d45838afd15fe4dd45854b0197562f1458281ed2af5241637889051b7a103c206835906fe2e82482c0af09c60f1c1e287850ec6042425786f11b7a1b94482821d0426081c1108cab1aa234b46da937d0c321fbc3f9490589c60f1c1e287850ec6042425781d31a162c0413193c3042e080432c8db5195634b4482890d0c325104418902517e2254c1ff84b904852c0627183c7078a1e143b18109095e12b458080a901fd2c067d689f799ca26ae02e87ed8afe0d7ca3540af815e26ac08486f11b7a1b941e383c513ee2ea45d98bbf2752251c46d8add177a18643f649f788220f1c1e283cb0a1e1f046a889f717162e9c5d58bad176212743b7872f15fa189c134879116e2255c99a80c7183e2e6a4fbc411078e0f2c39d89f7172a2edc5e28bcb093a1dbc583862704d21e445ba8957266a031c60f8ba293ef1cec21493a92af625144a3907f11b627dc5c68bbb176a12743b58aff155b189c3c849f795ba07b4556849d13ee2e62556cb0b13ef1314a5349ab82120f1c1e289ab0a1e1f043e18d51179a2ee45d78b9717921dcc262849d08524ea4584957b128a0754a5b49ab82120f1c1e28b8f17522ecc5e08bbf0f3a12a43de8429275236d45808bc32af625140f08773098a52da057c0af078e0f1449a8ba917662f044cbcbbf0f7a1cd44b58bc2926b0f1c1e287c10f862f345dc8baf26ea2f22057c469081a100c1e383c50f1e1e3447b87c10a2e098c057847308fa2eec5da8aff0506132c5b940af97562eb4057876091ef0f1c1e28ba908e62eca3bcc3c7078a451c3b1c3c7078a11bc23c8ba68cd319bc2dac6b7213a3dd22d9c57f23d1159e026958086ab336462e857b0102355c691854306aa165c6c888d12b164d4a24dc57b21a510ee64d94c91b110fce35c891b10fe17ec6ab8d22859b0d5c47b9022857f1fec57c887d0b721d8c35e428d9b1235ac0069203037b0d5c6724175898e056480a41419f820a5c44187d3010706f419d407d80a64f42011c43b0046126424b80830e9601f414881af07ca0a3415f814107e6026427e816f02ea01a42da42bf8e3a19fa146c50d0045059e7138dd303ee37d203ec1a90106008c24b8499090e126c03e893507ca059c14682bf0ab2159ca499005132d0a3616283e50e9611a401485530ac2524c4d781cf022e26ac4d689bf1386268c4ca828d1652188c43242bf82ce008c49a83e501060b3415f807d0a1a126c01682c50e960f1433d854b13ee1f146a685b3022a36da0b3c43b004613f424c8487078a006c03090f702ce2ab20b7c51b0cfd01f6041874b0046125c24c843b012e0114058807d0aa605bc80685b58cd219fa0b7c023092e126402280b10aa601f49ec809701061d2c1f292c90ef2008c1f28497093201140588557090e01f404180970aa64b242aa80910e96126c1e285e90ebe05bc2da81cd0c861e0c7d14b039fe2149a57cc03d15d341ec29349af8a32154c31d85d4935726c44d792c891df0b3415f874b078a4b244c988ef121d24d6041843b03464032487c7832221237630788dc8cd319a41764847a9320c2a389d4c3086624d220dc7330ec10fce07e89c501e9072602091f30b824eba09acb4f16b2188c5b34117921e0fcc7318e5503aa39ba046c049022d020e01184970522) (q (ReplayFast.packedGroup 6 0x19dc1e28bdb078e2fb404085670a86038462e4567a76e11cc13282171f99157e15287270e32157c64d867f0cee039462e853f0a8a2ff22afc297054a1c9c38c867f0cee3e4c265c2fd0e490eee0408d88874f1704619428d987231fc029954080331bfc00c427d806214fc99e93a2814f00c405380a083fb33641e383cb01d202a46a1812d24b6348a045cd371b320da466c40198dfa00340458d890de236f400c82fd0dca27da053cda91861022e00c82fd0de21b94045800d014e31ec62e89ab187d029e01b8057014d02be2af90be814f150c03a94470fd633c4469941e8117029c17e8327011602040fe80d5015e357c5938c9a815f0eec02080af0776368c1d390ca814f0bf4193808b0102003407083bb014e326c057cc7f192a016412b40a78776029c8d787fb0fe621f485a892d25620a3413e40a78102357c67d83f30cee074c421408b9af6010c42440198de21b94053808b015e0064265800d19e215ec0fe9563196d132e29e84cb0c363e6c2b380410d6219bc017461b919e507a2b3cbcf22fe334a265c0d5010101662bc891b11b2361c49290fd1f360d7c88e8fbf073251e425f938b00b21dc4a0e43a78ff61fcc85a892d0fba0a34a398cd2851b15e46c38f9b06be44747df839928f21dac25f8059283909f612b8cd283fb0384040402f8092560200cc6f1015e022c05380190dca00340178c7b187e0aac48d87f303fa368c61c41fda47a19bc12b856718b1041e2bc91091f8900be019830303fa1ff48148541005e233c3378f9b23c2041a0feccf100a6150c69b8d62820f31fc2b38cd2815f029c00c86f10dca36f40578c6b060635ac0068c6b19ca47844008b83213643cc65591c90acd02be0578fad19c902be37880a71b7a1b941e483c5015e35ac02483a705a902be152828c8117029c00c86f1015e36f4685810718d6022c6da827d03fa33921d3c66f29a909f60308c9c83fb342c13e91691ad619dc68586f103fa36f213ec6f11b7a19bc0fec581078e3ea448d892510fe44942fa85fb1a5a489c9688d51266e32aa083c3031ad645a4337800d1f52339448d8f9b23c102be05380190de21b941e483c5010202bc9e190d103fa074c10a82191a2e340c6798c85020e448c4218b830cde2344a0f8543188e542c9df8cf683fb020437886e50032029c05793c3078a471c0408d171a06041c35c86b70f0a19bc5f0834b01c2159c623830319ed041e04090d119e6246c4928f9b224a448c64280e1188e47840678cbe815f02040838d1729c6344c0fe827d190a431c68183290f0a4ac448d892510fa449446a80ae84fb02041e383c504fa340c287832909561e141a292b119ee0e5648d8fd528e509f6689915d123656349c58cf30bea53920fecd13010207f464281ff042e33cc68185fb1c5907f60e98081218e028c68187f30402476c67941078102103c20684030822041c8d6827d042607f45a48ca32b4634a213ec10701020e9c1f9839504f90fce1e283cb1f910e56040839506521e14958887d11aa14f4a0f43959aca0c0c6314329878e0f1428784ae820f020419483950422041c1d3819b04f90e566e290c7196d0ca6391871908d21e8404083c7078a0ca41ca8cb107e6074c421866f22d20d3c1478bfa87e71c8c38c84690f420e9c1a78be0872b084408383a7033635cc1818c7286531c8c38c84690f4202048ae891b218e0ca4040821103fa563464440a78de21b946cc8d8901020e540538cfb0996246c1f9821503fa3644ac68d2289971adc33791690cee357a1f9cd8901020f148e3846901021c8c38c87a106532f841d38329069d0e9e02791fa814f1b943788d89072a11a46cc87230e321ca408c80a7074e36443d085d516a50e9e08c80810af22b7c691810503be0e9c2b880e118ba00cc1f992b1123e469c26293d7218a04ba262c5670cde150c40f43f38102038462e80330ae22b7c69181df020a04643c286390c7616e42fa938b1236203435b812f0cde159c9eb43a795be348c0ef8469193600e485e878506962f82053c1190dca1bc46c4839508d23664040871908060f241e383c503a60e9c6c88219014e326c4e080390cde42f488687850f1a4f5c5fd8bd50f822f8c4b58bde874f074c040878f2562246c4928fd5224a47e464d81ff0d96348a1cacd991b12020413293c30a1e36441ca8d991b1202042bc83c7078a0fca057c0a32846186c9c540198de21b941e383c5003236646c48579010202bc13293c30a1e36441d383f3895e1e141f943a784ca02041cac2170402084c64d8d2319f647e4ac687f2815f0064391871908d20e9c1ca80a71b221e843c78762814f362404082190695006637886e50e461c641e280af0102098c00c84c508d2029c1528395069e086410887a10ef21d8c47b878f0f820a0c68983d117622eac2658b708ec71de449a8bc0872b0f1c1e28b8d171611ac2398935171d029e23481d301021c8c38c80a71af600341ca8cb7043201343d08dc526263fd21cacd371fb1029e23481d30102103c20685790ec60d641ca88fb001a51ac1c28051171227a44f380a7217d0e5623487230e3208643d08779072a21a484d915d0d6e35cc33785668ec7028c3fd887d216a1ae43b1839a91f7003463f44c5898a003469b44c583a6103c20684c51b6200341c28cdf171251040548ca2898b) (ReplayFast.packedGroup 6 0xb4a08dc7291e1e014c2a187711cb2346468e83510ef219bc33b8f09009a0d0419093fb05a6498c14a836506d20d8478986f50772046c43985510aae15c478892670fce22b48b592431dad046e27183cd1a3200dc2bd8d1d00a6150c0e984991e1a2094a09880d0fd61f549cd927f0b52046c2188156901b225c4064825916a218c44d880d91a6121435985968ef315ec0298543006e148c9e888ad116e3e6c3f880b92736131c0ac82df20a51dc639487751e1d1ca639480f11bfd1ca629f92df01d63962385d0f3170623446b346d5a3d60282358c11f031240f49d445c58c4e06ee23e81250375157e21a84c58e5e527224ac42f04cf099c880427184e236aa241c3e5009e312221dc42f04ea369c9ed43f98e7611e41ea43c984ee13ca1ddc60d0c890e9e2118741136611dc47287e307ad0d5668482a520610ca6054822e8597056413683f8851b125498b41bb8e720f5c43c87e311c6257c2e2870b0f21050600280a4825b14fc98f40af828200bc0758355005e04b496f8c8f013e30e405783c5051a31fc68d81bb20ee19bc9fd428d8282037c017412d86aa050404f802f051a14fc06f8c53007a0f1c1e58c3f2516313409681d322f21fcc7cd8328851b14fc61c40af874e14ec01787270e320a3433f833f0596050404f83bb01be15b400c91350ab602ba1ddc7230e321e840178019075e1f3a1d3c02f0e4e1c64146867f067e0b2c3378141013e4b7c61c8ca3006e148c40f88b70f0a1e3c3f88cb101be31fc1d38c8f2aee49fc64281770b9e1b521d3c01929cd0d560a080f3005d0a360a09515005d06ee61c8c95191e31fc33b8d1b20ed05962c088cc828306ec0a0802f19564b7c04f8164828306ec146810902821c9c38c83bb0cfe35ac33b8b371a5a00bc1a18d51013e0d544c8821d1b6a076c58d43559aa231ac20184111a1606bc0bf8ae2828300bc6ad8140851b0a340dd802f06aa0e9a1ddc887005d0e9e44381fd1ad50d5604f81bb02c90a3604f81bb18d600bc1578caa837700bc00c80810f6a06ec1d38cb7051a1e1428a91ee851b00bc04087b5013e30e42a183bb192a0a346518403081a1044207835521a2322c22480370642207c3379169190a036c0ef8c7f0af622042fa858928421f9c44988ad24fe120c091941286ab00bc04087b50776325404f8c39006e150c1468321194632c43c7881f0cde45a4642835523763222146c40f081a100c20883c7078a0cfc6d2850b03a6086c1098201095a32c46428c8b0f0a0a321ddc02f01021ed404f8c390a8600dc00c867703fa207c65187850a1647ba1d3c02f01ce02021aac1df0f1e0a3649580c483fb0a5c33b8fcb276e3f1c45a8473287906ee0179395005e02043da809f01ce1b9c146409f805e03c401780d70e4e1c642068411037602046a88ce503fa32ac57a857f0cfe35ac33b835504c234b404f823502120d0c5bd435581021c8c38c8729078e0f2c5eb8b37025a36d43d08109040a1e3c68585d5074d07f601781bb0102035c67283c7079600f405087f31f3607f4194c60f1ad207420fecd51005e035c0408ce5007a4a2c69641bb81da00ba0a0c02f0f6a32aa057c019081e10442d1806b015d027e6728d51081a10441e383c51a5a098411a9559089236d45c0899107a2342a045c29723ca05043ea880110b602e40dd833a805f027c017800d19b100be04f8d89005e31741948d5f011601341aa8c9a8117103c208802f016601ac04f8d8918ba150404583291abe00641e483cb132600dc1aa8c9b03fa1b9c6cc94910fce22b49cd852305fa1acc26243558a8240b21a4cb8321e507f604f8d8906aa00be1948d5f013e3624193802f0cde14f40fe8cfb0082148c45b912507761ac20fec3291abe0c9c017866f013e362404090af07e616e40e982112466326a045c1fd18ba015c04f8d890a82027c6c4858b0b1233646cc86e70116358a0fec09f1b1202041948d5f00320f1c7d681fd1aae16240458d231b321b9c60b844904ca0c9c017866f19ea10ea0fec09f1f5a458a04fc09f18ba07f46a183c70796039406c8c9b19b200f4945805d1a460d24096880103a620920fec09f01de317204fc3291abe07f464d855f009e33ec04f87d91a85027e1948d5f0abe013c67d81fd193600dc3b88d9101ba434466c8d2303ba360c04f47718652357c2af804f19f607f464d87638a7e49322afc5450032561c03681fd1936103c208856d21823644035855f01ba350a2afc53f00ae00dc1948d5f078a4cdc7ab81f10fee33ec3eb90ad0fd619bc2dc8d3883fb0ca46af806d009a157c20783c908220f2caba806b13260ca46af853f0b0a013401b8019081e10341e483c519b20df42bf86dd0d024c7c45d88c1115e2024291866f03fa0b5a2afc3291abe013404b806d081e1034208853f01a60e14045806b217e151451343bb81ca03841dd43498afe0f1c1e580b925fa2d1c6914329865243342af432986920ca40728d888653010c2af82a5010214f433b8347103e085c3c283288693157c1528c5d006a0d246c48081001a19dc2a18fcb19b2218c2bd88d30b2a207c4428619068e4f0c6c846b18142326a1a4c2a50abe0d2495c8545054a103c201833100321c9c38c868d0cfe1a921a4c56f0691159e3d08bfa8abf157c6c482a50e4e1c6433f85671936186e29e90fe8acf))) (q (ReplayFast.packedGroup 6 0x1e0c7588935142a241428b9145069e10dc52183d11d2202a40a4478391ee1e0c757892b1c760d0c50a47838a6e13a47568fcb116a010c47b87da89d30f9c3c184e9092e0d144f38e3a8f071e0c00b802b07ce25ac49a85168f070f9c01580170f060ecc169496b886e10f416a493591ee0f9c2b08029099a134452e81d1296923de1f385610056005c01486771d5a23dc16982d50f06125c21b8eaf0a2e133426884cf03a252d44f68a23071a0d6452f86f11d6d23de33b8ead0a6e0f9c2b185610ab600a421e83211d5e23dc28b84cd09a2134c26781d1296a288c52883590d3e1b7c75b48f78cee3ab42748345136638ea274c3e70aa600ac00b82d7093202c44c98e3a87cf13a429b83e71d5a3f2c45a887d0d6e1b9429b83e71d5a3f2c45a8fc309d2010c3ed82b304a63abc17e81fd06a224ac75883b9068638ea274c3e70cee3ab21f3c93507ce13a447b8e3b11f714dc71548f78f063abc161866f068a3ac447d853711ee2b5247dc391135523de16180411d2200dc6f0801f19391e0e1a0892b1c7513a61f3866f09d238ec01e8fd30a6f154c2ad896a89d313a429e853f1d6603946f044e989d2378407280e31d663abc3768a0d0d322862274c519002e154c33e80b103a619bc015803700ae148c45988b710261fc403a82fd059e0f3429b8e9109d216e42ea812f250e041408d4537806e005c2a98523116a21f4058821d268a3ac47dc8eb489d300dc02b866f0a4622dc3f8807302ee22b47d58a0d0a8a3acc2bb853687cf24d41f38e3b09d23abc3c183451d62265c47b8de113560e4475880a901ca3acc0ae88fb29c23adc46886f1213626ec23d86b89357158401480a9132a11ec23689ff13da46147f548f7926a0f9c71d84e91d5e265c47b87251d6523de29f80370aee1bb4a22838b11ed265e1f38e3b09d23abc17e89631d661bb41938b3d1bc1258e2a9855b20bd1e0e274802b002e0b4c1938de101fa14fc2a28a0c89d300ac00b834122a50f9e01580171996333c3c1872d12563abc4cb89b31d220b541f387470e9a3ac4274896313f227fc4f989fd0ce21e242de958f0ec91e0e28d851919a2333439587831d22265c495c92b25bd265e4b1801f014e32646f049639d5e154c2ad83912aae258a3c1c993013a1e0c75889050695264e015801713660b4a3c1c33f1d5e279c19f85630ac2154c2ad84a3091e1294160916d0f06046c0ee89c3136a2654359838b137640ec4ce49358ac6154c28d85190ab633446668935132638ec4cb8e9114da26ac4f383e70e56282c25189a522da077408d49ab932e3a4449a85530a3600a46688ccd135616e42e08c6d1d6929b64cb8e91132638ec2b085530a363ab433b8a6f1b5e19fc75a87490e8618d24cbc93508d204644cb8a0b094628e453a89f7885255ea4f3c02b002e279a4cbc9931c7624d401580170052265c1f281510b7226ac4f3c2d513670bf419380a71bc126ae4c98e3b134300f43378ae8932f146c00b80291d5a19dc537867f0e921d2c0a84993926a146c00b802913263ab433b8a6f0cfe1d243a589972a323a424cbc9931d5a19dc537851b0cfe1d2c51c874914d224d409285c1134a088c75a4993926a154c01580170a3251dca3183451d6a087474885c114d226462ea867d134124d62a9855b126a25ae29e8962926b3ac450589051d5e299c4b589350d3229ba49aca0b120a3abc533896b0cea1a7c349893514ea27bc53886bf08660b84823890a92d7154c2ad8a730dda258e82f8eb292af158c28d85190ab619f4348956f0e5524164958904926b3abc75b838106b22892495c53d0a7e3acc0788de0920b4b7c71d834103fa3ab247bc0370dda480c756859729ea49ec46888d51c76426c7e08883216a1ae419c861d11ee0e6247dc3890b1e0034a878ead06b215e437694e12aae234446a8e3b21363f0485a804d0d6e1ae49ac8fb3072e0e64337846f052a0bf4ac88eb091ef11bc75a94771d61239618180350e51238e2bb8541223d008657680211621236616f838d2a95223e17386c9121504f609e945c906b130c843823f106a223a466c2df07160c22464c8c9231e1f2244bc4bb1b55224e2bd80b924ba29b2443c60f039521e62c490ec8ef3162445695890ef121a6029857b006e150c55c44558ede1152424c289018e03d2412c5830b3e15aa3eac0c720751de629e942111590446088804f04420f942e581508b5300f43bc44cb806e258c9cd411b8b52396408d8f0b0faa37fc01b80a1170623446b38f0f0a7e1fdc43185230cde132c05345a98b5255d474f45a9904a20044018f9b115e1fac45e88cf0faa37fc2bf853f263e1a0408d8f0b006e015c03a82fd1ace3c3c291866f0a8a16a435286f31e25210e06c800c8fab1f54072811b1e163c3c7d685771d3e34cc412c11b20463c2a3eace5902363c2c01e80a10fe63e6c3ea8f0f101b1bb4aab47d582363c2c06c90231d3d16a608d8f0b0dd247842d4858106be200440382fd213624b47d486cd0cde1a0437e86a48ef3499c9c6477195a251ca394c05327361ffc7df45a98dd251a21cac3951f51055e3fd87dd28e5046e08d8e590e520d9c787411b8236038c6ff411b8ee2396408d80d11d3d046e3948f0f0a8600dc3b88e5900a6046c9e5880110063f0445787eb1f96148c9cd8f090cde0bf402683412b0a) (q (ReplayFast.packedGroup 6 0x105c266890e97032a4428e8ab695272a1455d851d15252dee50a851d141d28be517851d14512de64ec851d13a52dde53e869513e12dd62a980170162518c1a195751de23be41668e9a96e7147454f4b71955e14745464b6d8a321d342ea4993947e0494543497f932628f408f897e96d72a340928a4684d300a40e98561039e298c552826913c12da64e5812513a52d9e3a5867e95ff10c457f47e193ba261c5618a8d148e05643f04b2b8056005c3a18b2a96cb463c58d4b638ac6156c5b0c4cf279d2d7e2a2958696bb1acc50a4b578aa6005c1d780b096ab154c00b828f01612d4e3a285d48da7146c3698f8096a3463c5304b4f802e007c8054b4d8eb61ddc88843f988460fe25a5c623136127ee4fd82ad148d2d261968c9c968f175c9564b3da5fa08d456dd4671001184656d905504da184248ac56112292cd67cd8fab18552cc6018908e85df0bbc3464b2b8e8e0b52594c54b01fd2c9e4008ca510052c8e51c8473149d2c2e87d8a68938f282c2378a1c92e7282c2358a04827b280c4f28a05138e0b7c09e8a1b161625ca58fca05163728242398a1c96171d4c21994c3126a2542434c03710d21484291857b21d6359a584c6eb29c12c16373953496034c3457fc2df15fb05d44258308832f065c2214afb8b824eaa57ac9a5149e11d453b405b801600247cc8f9b00b50216220808495bf4b847464aada6ca061a48ac029039612440e847db84964d8a02dc23500b51c1656f87db03de07cc0f58e548cbf1c143d443fb8cbe245444f83fb12151016397876b15590e162028407018e0e14576c6bf28110a0e26882830a2d2ba626783a515c5241621a890495c70a448a240598dd201649584adf9dca1f6c72581f91cdd2b463be87a09573548c01381a08fb72ae4a6387db1d092ae67728e6a94db183c2c590269463109c08f873b08fa4072233c1c708cd288e3a685f289eb18cc7f344d7838e135c14644a5894a13d24fcc2c128710eae21e83ab0a2d089e131822693cf12ec27849b3886e125c28b49aba28a11a48184997885e13dc82194c4906b0b84187455f8ede157a0d9c1b3106908f64a4854b271d058696280ca816b02d40b0823c859725bc8b0899f138626b421382cb02464064a604993824a04844bb4269836609a408d496b932a267c15689b490ef55d408b473f8e7e0ab443b49578eae0b9c0ba455f8c4e157a49ac159285524ae81f8764920b1cd408f902e91f71d7417b841e91ef4214a8246db8db60bdc36f47db83da07cc728479f89760b7c21592b48f071bd43d99115185a3f7a36cc2092291172e2e585d320f11b1e1ab90d3000a000419b8f971ee916a602182b284fb1d7c2f8417b82f6381c37e81d303ba37bc0bd8e0704fa16a470481fb1c0a143c2a2819f0be20a4c32187cc8b5315b404e803d0f6a380c37e80dd1bbe02842e787fb0db244a415b887d0f0a55f49c3853b0b52382a13ec17b1c0e07746f781d3023641940f78e0504fa1b1c01e87831c064b7c29d879f0b722ba23cfc33f07ca013c00a82cf076a502a3c1c03d014225543fd853b10fa3ea46c58e0a8d8f173c363477b852a1dea363c66f0ada313c626848329b60adc3cf8695238509f6700867704fa1b1c2dc8af88d8f14eca0586e5007a18e43c28eca84fb00f429191dd116d05ee0ee8def04fa046c83281ef1c0a173c0bd449b8a1e1f3a13ec80d0d8d07760f481dd0072046c13e88f70f06381c3da8e03093600346ef47838fb623dc0f481dd023607d40e9878311f604223c1c78303d20774076811a8af315ec2bc8eaa8f0720343c148fb8f3a143c0d4854b0be2554c82e478383ba07a408d87db03ea099447d86e71e461e743c148fb83ba00e447b8fad1d4615ec0508b8311a253820abc15719411f6e47b81dd03ee3cac3ed8f210dda07dc0ee88f72aae3caa47bc27d03d2077408d81f711ee03bc70448f784fa07a40ee811b007204640e9856d11ee03bc62694f7189e1e7c06e80a11bbe1fcc1558e0b0b0a1ab46c5853b0b42499a47bc1e903ba046c13e80ef0d8f1ed4701427d83d2077408d803911ee23ec36380dd014215b42a2907504fa3aaa363c8fb0d8e07a40ee811b02324cbc3da800c8f3f54043cf85c70f2d23ee29f8053274604847d748f783ee07743638f2b03d2046c47b80dd1d5123de0ee81f70d8e3cac3ed8f210072014c47b854501421fcc7cd8fbf1e5e161483a8557292123de02981dd03ee1b1c79587db1e4207dc01c81dd0de63cbc0508f9d1f7d1f6e0f481dd0f6a046a3c1c50f219113be09283d689d3188c56e4451843a518a1f3c53709d219bc1f389551c750f9e1f38eaf08a213a4337853709de0d1475680432a9a3f2a277c45109d2154c00b851901624f6410e8eb51d22170490c8a0e87cf114428683e688a313a4337853707ce158c2ad8eb109de24ac4828e3b01c60e941db80eb1bc23acc50684510d221b7475b44ef89d214dc6688ccd1d5e1e0c71d84ef141a1f6c50c86ed0dd23acc75b80e50d3a255c6f089e506063ab23edc69909d11e0e47d84e889df3abc1f384e90ac2146c28c855b0052334466684ef1d5a1f6c28b84cd09a2133c0e88783296a3adc1ac8a228fb73abc27485370a3614642ad8cd1199a101c202837d0f063adc374835914621a6451347838cfa31d2274c3e7002e00a447b84e91d5a) (ReplayFast.packedGroup 6 0x253c484802b002e007c014837f17da03021bfc169050a04fc1bf46c58056005c00f802904c609d413780c113a204fc0b4837fa80e27c41c5837e8d832a045418a67085e29ec53c862327b6253c48486c104de475c4e846c18cae29ea1c2c5f314ce1ef4541851b0a320e1423c846f147629443a68ffc870b29ec5408a670f7a2a0c4be82771c36225c4e8837f8752289a0dbca6714f62a1425f8a810f9210bc1bf838512fa09dc0db438594f62a142b0855b070a29e421dc5e30c890e1621784bf0056005c00f802927b610ec4a28951018241fc81291ff04de274426b8c2c86ff00642b0855b06fe0e143608fd7147611ac6058a508d8311a42b085530056005c00f8029018218dc23b846d147629443a38ad0870b11a40158017003e00a46008983018211dc51d437f8a3600ac00b8519003e00a42f9874504fa1cac3be8a5108d611b451d8633018109ae0ba87cd04d605d43e7426b84d605d45338a812172156c2a985a30a3614645a690cf0e8e28ec6238379a7522544812846b11ea0424a84903084d705d45338a7f1502146c1e283c70e3202bc51d8a51071e11ac5138f8320620a949fc417586f21efc1bc87c318920de42a9802b002e007c2ad80290b462a0446c8175078a100c2068a3b15c6145c214897d04c60a2414789d101820564358417586f22a1453f8a810ac6156c0ba837f144e1b7c362838d13e228345e284a514fa28ec17393a9128a244483f86870e1209aa1bfc3791892156c2a985a314fe23643608385087a0dfa46cc553002e128424f850f0eab02c45fb438594fe1b041bc855b0aa6168c624851b002e146400f875482eb0de45428a7f0ab6154c2d18c490a36005c28c801f02ea1b041c287559a9a433c0068ae906fe025428980fc8d83146c35f86c11f0229f21c2c43d0ac6146c28c855b06fe433c9ce8d9c86ff133c5408ae90a2e25f414484350ece27444a2907f284d05d61bc8a8514fe156c2a985a30eaa31242b1851b0a32289c36f86c51b3a365c867800d1d9205d417e8bc50d4219bc3a184cb0cfe0c9c7144175950229fc4f8953123960b7c219840708260a9428b8ae311b20a244be884b02ea27421bccc4906f21ecc1bc87c1070a289c28d8f8309a60dfc17586a8870b2a0c1bc8a810e5e1f04269838515c625f45df8945111230cc28b843d135726ac3544c338ac200ac00b801f00520a2414789d10182072c22a881114a126ae28d84070e271ecc346438586f22a04269850f070a25f46198a0c870b0e14541837915021f0453f855b0aa6168c2698a7b0ac205dc2f1816b16ee29e431a802313e2188c51d838d05be3d9c4d582ad0e26015c9e8438595060de454087c114fe156c2a985a30a360e1453e8f83144e17c41488b7713e20e3416f871300da2f64624c3af1419311e8c78a50870b0de43e0855b0aa6168c1c28b770be130ce234802b002e007c01489b3093a28ec48280c096ef0ecc047829117b10e1634083790f821aa21bcc37913e22a0c542876b070a29f454087c508661b4c3b38a27128a1324a50438595062a143b58a7b0056005c00f802915021f1439783b70ec225144a3907f11b61b2425b8a2713a24da414483850a2e11a41ed840514a2122c060437995062a1417e8c3314fe2ddc540872f15e21dac36484b72812289c4e886bf06f130ce37287c4985b0f6c5284c2b90ae4dca345c6a906fa1a2c1c04be9885e1cbc5f44c1f982a2a3a60bc53d1c253056540851d1565304e161867e95770f143a3872a92d32aec4b48a5c981f1bb40844c0d98024ea43b287331479302e26b864a94cb12fc25c8a64940739ec5014633828e18ca603c9510ecd2fd600b802917e9301600b85190052415c2ea4c038ac200a43be8793039e275a600c13f17fb1d143194bfb8e8a2d32319c5190c6617524c9c99313612fce268816920912fbe21982e1206d2fb6313865697d31d944a2907f29792f5629f8bd497c70b245b34be18d66004423a8a5c97bf00347644bdb8dce3a025eac53d1c492ea65d489fe97a72adc521847914dd2f365e686b3156640c45214bcd948e40c45614bcb940a40c450d40118056005c00f802900221acc4dd4b678a362d9a2c9c51b0a320f142c94b23975a2c8a5e4c1bd005d2f1e1ac83691d892f1628d82ee978710a499541d18ac200a40e88283039d2f062b0855b0496192a5dfc4350ec92ef621a842d14e92eee39d872f14911b26364935e97730bac96d4bb7885e13dc45290410eca1cbc3988ab6976b14f47624bb38f6e1f225d8c53d1ea12d7650e8b5d14312ebe152867e975b11e42378a36975712e423784f0975327ac23c89ee974f39bc3c78e6a9267132449948cd807e3e42365c1e70d95105e269841680b7075c02d4741806e479a05ac4c7016913be3a084ee9087035c4214849885623323eac3a510910ea61d487d4884f109c83443a7824a0e9a5d2c43524252e8e01e852288ab11d422a466b85e619aa4b0c56d12c12e86025951a86f30e8c6bf431586f20c525cfc54d23050f7e1e283de973b00fc6344b9b8afe559a0d5c73903552e663739538972f1554a8146cb9faa1b2a5cac3272449217e2bb885e972707b468f4b918066523a1ecc03507b12e3e5eb9510971b55144f24b7396e62a1a5c5c5610ab609345204b89933211d4504490f851e26c220bc5630ac2)))) (q (q (ReplayFast.packedGroup 6 0x28da08ec5530ac21ef431a86e5023a2a8c4fe862307162b7450d8a33076a298208ec2a503a60e244fb81230b82047456e87910eda542c4e0891b123e3e648d391a50792285c4f282a70a5e21fa1e4c0a9069e2fdc1008e6284e32eec1c48017003e2a3c51e842f0eca251c80b83f904e21a6c37e8a0f01522fdc9d8828b012909c633b8a88828f032c060801902ea01bc1aa8271028e0e245bd84a327ed0ef6529851d14b9051e3ad851b0a321d340a38ffd0e562db43b48615077a10bc26243bd828e2db430a874d1546298455984b90e6e1e444af9025070a262422f84a314350e165de83c884e30d5406581750f7a15842a9863b04e22a8c4df81b714c2305455982750c4e12e45478737145a0c044af8989204a2ef4279427182ea1ef41aa80cb085e1cbc3b28951204a0e1451180190eb6146c28c8ffd0e561da41384385885e15842a9863b01820c041d8826707090ec64d6851d13690d563ad83b0860305145b64271860229644c089b1097209c2180c72f085e1d9c4a388db0f22189c4d1896f097209dc6d540cb818205d43de806f158e2a942178767128e254480b902501961a3c55f830106aa298c25c84f304de2784aa9852d15350ec63d8859286ab10bc3de83890eb6146c28c877f1ffa164c396874914962a444fb84ef084e04644e1898b05160d544ff838b143a0ed451a43018f7a11a41808a6309b22322180c46b138e2f8c52540cb818200643de8ac7154a10bc3b38951204a251c80b89450eb6146c28c8ab70a3a2a440658a4b04d71d346db40cb885e1ef41c48a1d019652fc4fb82ad023227fc13584f3097612e451a83b514c509ae131827706aa262a065c3bd122210bc00f855b08d213b423b846b1386298c3bf83b508c628d44f080cb071627fc34a8abf05ce255c485898b06be0a2c1f34175803203040ba8a7717f6197c585417594d6030453a875300de1e14397817514de14749b38a69128e253c4a8901711b640041358a4f09e21d341d88a0b08d22bd4360845f028e0a044bd89f9139e2ef49b08935060227ba135ca6f0a3a29a428d85190efe3ff426c874d147213e4215417594d61cbc3c2875b0a3614643b08947202e236c135877f1ffa13642c98749147229a421485c5134a05d427cc469232d05d61c494bf054a282c2488f7a80df0064060817514ea01bc3478a710cbe29dc397869b13de14fc5f7426b94ee1cbc527826b07622f8c4e343b18ede3e3c5168a690c2a189c5b68147134909ae51c8a4f0a362c8c27494bf14d20a9490b406f82ea29ac0608a750032146c28c8a6f0a3a1cc45348bfb14ee4d9c4a3894f11b64004135874d106a3ff45278a0b07621c242348af513060a040a3957f12f6273c4f7806f177a4d82135ca6b0a3a29a49b3894f1212251c80b84f904d520d600c8bfb14ee29d43988a6b0a3614643a68ffd149e282c1d886c10e1328b4132862709462692360c02908d22bd44c1814701523d3caa985f089f300645fd8a7714d615842ad8a3909e21dfc26c842b08d211f45fc89a5038e273c323826d0bc625ea278ca39164610ae33b94be876b1dfc8c794a5075224520bac0c10a3614640ba82630f7a1b045518aa5085e1cbc21586f1153e1d9428e8951150e40945d58a591ffa1d3451f847909f2279c4fa8a2b076a0bacaaa442b95461ef4552872f085e00643ad842b0eca2a1c4a38951202e40945d58a590efe13642c98a3f08f2530490684f113ce264c4c084bd1456275406381c729651b06360817504ea26fc13186ff0d8b1bf45fb80a914351b060ba827704de09d406080190f7a098c3ad851b0a3210bc3b3894d10a21b04362870909be1ec4395874d0e921bfc37e800d17ee03f4036802b002e17c4952808f05b60b541878bb1132a02a45c6482182d217c2384c56125011b16aa985e312e11b06060842f0ece253c484817504de1ef42f4955313c2274c311853d0ca50fde28d85191b6d0e168eb8b7882eb00640608175154610bc1c2842b150e1ccc3b28951204a0fda32fc74316990fde1fb84f708d212e48c78a5888572a8c217851b0a322fec3a48aa51ffa1cbc52c876520862eaa1c2caa300322a7c28e8a8717f62edc25e84bb13aa28acaa986d3152a14b455041758f7a05d4215842f177a108c4fe8ac7131229240db8a610ede11bc1fb88a311b63e3c54793bb0582286a0dbc75b0a3614643bf8ffd0b261d3460f4175818205d41fb84f7097206dc3b3894f06ff2424135c53d0cb106de2348b5082eb03044529041109e1d9c0ba80c11566146c0db8abd0d2a3e0c4fe8a330cee21220dbc53f106a27f41da86fd17aa19dc1938bb082eb22948208767109e1a3c55e853f106a1a6c4fe40c194f605d4533826b036e2a04217837f0f7a2a0c1c288210056005c00f802917560fdc7c28a5108d211ec4e8877f08c603021c2ca8314ce2a04217802b002e007c014827504de03044e884df0ece25448128bab14a21dfc233437f94ce29ec540842f0056005c00f80290f920dfc13a826f04ee03044e8897d1fae135c51d8c0d14a2410c47a437f950a12fc540842f09ee228483f88a520822a0432f8764836f05d413581b714ce29ec540842f0f7a2a0c1c286c10ece254481286c506fe2744880846908f2260c51d437f94f605d4533826b036e2a043de8a83070a1b0421787670d8a) (q (ReplayFast.packedGroup 6 0x14fc635824108d60f445ca89ec84831d0c28d8baf2061089e11380c100de06ec05a865f078e1d6c3bb85930e86154c2ad8a39149e4ea44a785a314d624242c8853f18d60904685826714d2170432942678a3217545fe879d134a11c408442418e86146c00f8c990cfd089e3df80b4837702d432f80af00de2b0c3a1851b0f7e29d41c889fd1826286a065c0c720cd02d605a806f018215842a9855b0052168c3e780cb158a2b1c55285910e6a10a49d48947202e089c234850f07ae046450e849d0912270c31d81bb039e09a443b8bf2844f134c0848b65079a005c01483af15c603fc0dbc149028e17ca07fc3af15c6005c00f81b6819701bc3e784d30ab6154c2d180b50182005c00f80cb1546089c50883af15c6090423e89b1121e03fa120c53d0211089e9d48947202e10a439d83cd08d20f5c113849d1421089e08c81471325032e05a873b00de1f3c2ad85530b460f341138ac308521d9c4a3901711b6032c234850d0a1e0f541eb82a50232090424e89bb028e2daa120c5530a36005c33f8bf70e9202c4546848b09d2297a065c06f044e2b0c05a84290ece253c80087cf01962864060854300de134c1d78ae3130e4d844ee82890a2e0eac4d5422780de156c2a985a3016a03042c88227048204242398b50848316443e785610aa600a42878a1b093a122431d81cf137e189c7a48f2b0a7e09cc0ea8e311312068c78142278182164403787cf0ab6154c2d180170196143428782270912122c3aa4227816a1cec03780c12752251c80b84290b22032c23483d702320f5415288db0f9e089c24e81470482294c4d6862715b9090621484ef09d2268a113c51b0cfe1d2450784e9141106ee08c83cd028e25fc4d6842712dd051e2b08226819701bc3e784d30ab6154c2d180b5002e007c084847d08e62d941d78ae3019606dc4d140cb8a3614647fe87490be502d603780c10aa6156c05a80cb09a6168c1aa8a47177628fc52485910ec2251c4a788db1212051c5028017003e0ebc571897702ea267c0dbc28f01ff02a41d5809501fd05d631382730cb5051e502849d0912267c51b86270615047620384392a61032e03787ce816b01bc3ad851b158a2b1c5258593016a29dc3d7842f019611a408e8f83178a28d44ff838f13ce410c3d240cb819604763a5851b0cfe0b1435440cb8eb6164c3d78a770efe298c562851b1f061a345e28a35080e0e3c39083b9138e099205ac437016a11a43908a1c816b01bc56280c10aa6005c2ad8aa50b461644084850d0a1e125c24c875480df1f040ba80cb023a11e4237806f149206dc530406f8182032c0ba811d08f211bc23d814700de13b427284690f7a1b940dd8bad140a0a9c3bf881108c60ed44a281b1139628844888831071602d45d48695148a0b9c120890b0d362f4a120c7ed048106ee00c875b0a361464133826b0375099e3ad85930efe1c7c1648a0883771cbc0608b73077a06ec31182bc8377283c1da8a29071627cc1608f7c828f1d6c28d8519133e268c3bf8ffd0b261d341d8411d819605d43de86e5028e2eec08e8267085e0ab44d88a3f03763bd469d8561202e0fe41eb867702322a7c113c749135d06ee21793a90376251c80b8226855b05d406080cb028e0474133842f0ece253c48482ad133e09d4313853d0cb50ab606081750196051c08e8267085e1d9c4a390170ac21ef45dd83f907ae046415686270c4626b44d787490cee26d2156c767128e236c5dd87bd00321b943ad851b0a321e443b4876d0e5609c4a8585b90b8a246c3a7887f0d1e14a44dc42678dca2a8c4df8a4904ea108c156826709e6277c25d83a914650ab621188a510ea13bc113c27107f104760658147177605d403783890eb6146c28c811d07922a8c5248423044e29843bf8ffd09b21d2455982ad070a229443a845e855b13643bf8175097a0ab21c2c4f304de0ab623389de844f108c25c876f08562acc24882ad145a19dc30a8a1b07f202a443890171112228c843822709e50ab6211895d12be21d481283f909e60e1415282ad04c6262468489fc8923108c08c813f1426262480b88a3070910ae25c80190a3614643a4872b0e3e0a941fc90170fc6228c4af8385145a262430a813f0ba90f260658147177605d42178765023a032c0a38bbb003205d43ad851b0a32251c4a8901711b640941e487491ffa1cac3b4871f0f220a9430a83f90baa28fc51b813f09720e144bb43c9928e05d408e85b90196051c5dd806f0856128c2628a430c2a2544812894511121e1c33b8bcb01520f2451b84b9210e36ac1c281b104c6425c4bb43c98efe12441da846314420f244e544c5928e405c21783f907ae010c262954d23e513164a3901708bd128e80b8a9f147e117e33b83f88857236c80b8bbb0dca1e44516876904e20fe451b8bcb09220ed42318a21139628fc1e4c26f112d09c69888fe12a1504760658147177603040ba87bd00de146c28c82710a3a04743a78b73182a30947fe86230ece21941de411d80de05d4065814704e204744ae887520820a9c90693a913120a2c1c486c4854f21ec524411d818200640ba80cb028e01bc13882a70a3a154c2b087bd0c6a2eec3ad851b0a321e443b4872b023a1bf433e853d1eb50a9e31185c1154627dc51f411d8d1e2eec34d86fd023a28fc4f58623071628b45028a21076a) (ReplayFast.packedGroup 6 0x3cf40c3c4491b4105761af811f807a49ca065c0cb0dfa156c06585530b45032e133806f0182158428d8519023e1d1406582ad0f9a1b9400c86ff27624f8c867872b0efa1e4c2ea92d1001a14fc29e8bd51c0e37a4718815d0bf605d602e920a819709d4065806d04d6099c08f874500de146c00b8519003e00a439587690efa05d486787930baa046449f929b0346326493583ef1efa06ec5328a1b26ce25144a7907f20021ea45538187131906ee53a8a4f147225cc4fb417584ce047c3a2851b0a32032c39581750f261752065c06f0ac6156c00c81bb0dbe02bc1c4840f00de15842ad80cb0c9509d63ae883b04f909ae08f82670e8a146413585d5153e2acc30a8bfd136a03041568a6f085e09d43b3894f0a7a1952156c06f023e158c2ad87c30d5606ec1d982c884d701bc08f85630aa6005c2ad802904d60ab43e186ab03760ecc21e86df16c6236428b8ae9051e052425280b127610ab6060826b023201bc5598a6f085e1d9c4a79001055a26145378a9f0a7e061a156c19f0f9a09de37f8bd884d70464559806d02ea29bc2178a9f0ece253c8008187034626120c3c277030d05d600f893f023e005c01487c30d5606ec047832707662d8ca5588d902920a3c28b411f80de099c2b0855b0876047a0aac4250e7d047e03787c902aa0ab403787c902aa15842ad82c1023d05562b0855b04d1047e03787c90f8a0edc378800d177210f434a801904d6099c2b08553002e00a45ec8bf70a2e01b41aa80b1136605244d787110e5a17c44a4817302aa047c1bf8175158e26244df8a49146209cc55141758ec225144a7891120fe4004180817486ff28cc4ba8a21120a26721aac06d0f8a1a5400c8519044602a410e85d50e221cb42f8894902e6055408f8a1b0ec225144a7891120fe40040ba8301146a12dc4e44175954e26340ba89e28603223c55f84b713b50b2600690630dbd0b1624580b0855b005c00f809528f62f62135c26b08d201bc1338561002e007c2ad87c50f9200641db8bd9055a0b1404a843d0506192a162c43f15c604fc266841703a2173411442ad80de09ac3e287c9076e2f6423482670ac2154c01580170c760ab41628301011e2b8c16a84cd068e2e22162c5610f8a1f241db8017003e156c04a843d0a2e0b06268864a855b01bc3e287c9076e09ac23480c1002e007c5638ab715962a944e187310ec2251483f83db14c613348a28517131610f413980950a7e305a135c06f0ac2156c3e482698512192a133c2ad018201bc549826704d61bfc5c08c1f002e007c13486fd001a2fdc07e8be916162dcc9b38945128e41fc46d84b716f213441608469228a427c28b42c18a3a101450780a9076109a660f80c104d62e043978a8904d2163c5b986230ec254ac4a7426980de09ac60f80c117021cbc1338a9304d21bfc3b0800d128a41fc160876b0d2a2aac3648381145d0b06037826b183e03045c0872f0ec2251483f8a930ed6099c35386d3145e13243d4426b84ce0ab437f826a855b01bc153c5610ab6192c14285f284d7307c06082670f862c2c2178b730f0a01bc54985610ab617cc325826b04ea0ec47eb84d7181a252c1de426b846212fc21782a704d613dc1bf88a6854f1eac246896684d71b9435c891b1f3641cc1f386fd001909a61538c1f018209ac54487330d7e099c0378a930f8609a458542a7983e09ac544873315e201bc0608a9315da2e02135c6bf04ce01bc5498c1f018214741358b810ed64d9c4a2891120fe1e9c9af83fd1452242c3698a8a84d70304133806f1526307c13587c3161509ae39886bf04d310bc25f959e84cf01bc5498c1f0182158c2ad80b504ce2c2c21784bf03761afc36f82690a3a53144a2907f0f4e1dcc1de8493141d09a625f8a890836251483f896909262852133c0b500de156c2a985a30ac606ec36f83a511b22ba42f941bb8d562f1435040b58f8a01be05a806f0376154c2ad85a304d21f3c5bb85f282eb10d49b0411f9566261454f89d9086a09b449540b58eb606ec03782670a36146413480b50d422f143d7872b0e5a1f3c269855b0aa6168c5bb80c116ba047c1358aaf1566261454f8bbf0b22253c4848175136a127407f426b823e02d403781bb16ba1d6c133851b0a3209a43508bc50f5e1cac3a687cf09a6156c2a985a30cee1acc5e68a4708d211f407f89ba823f02d403781bb16ba1d6c133851b0a3209a43508bc50f5e1cac3a6872d0f9e134c2ad85530b462ddc5638ab71316292c33b8bc32062047c23480ff138509a605a806f0d55089e4a486aa837706ec05a806f0eb603042a9851b0a32156c2d1822704ce2fec8678b7116e61644084846b231e0ef2133c06f016a146c20787130d41089e0dd875b0eee090405a806f0182146c5218a470a3a28f45fd80af071e1a847c18a2083771d6c3bb8241044e06ec3df8a388483146c28c8aba844f1efc53a41bb816a03040dd8bfb0f7e2c2a0ddc0c100de02d42a9855b078e1c643df93a90b4629ac5278a73161629bc4a3859104ce405c08c8677285d02d603780b5044e06ec3df8a72837702d432f83c700de089c52f875b0eee164c52381bb08d60902113c06f037602d432f80af0eb61ddc2c987430aa6146c2ad82270722168c3768269140a304c4f54269818214fc6358269048241bc2348fb484d3103420883c71a16))) (q (q (ReplayFast.packedGroup 6 0x2bc065838911b105be2a58bd8822f016403782768197100c05783890a2d016605a85610ab6192c0d680b5002e032c073811702de00942f285e10052052c3af80cf04c614ec3c2851b0a3208c414487cd17821b9400c869f0d321a4c68290cf24da0ae402c81b7008246842e0857924f506dea7180c18b2e453c46840598aee06dc0608e9b1a22016478341b78b2e23444578041275a525c39e812113120af44c041ad816a005c08b816f004a17942f0802902961d7c2b0851b0a32156c5e0864b05121f3400c90cf24da042415c86131e06077c795416f8ac202d42ad8644824b17ec90541178c0a158405a855b23520092065c0cb004a152c07fc6ff2761032e05a85610ab609a43e640c19db209940f38ef8816b1ef405a875b0eee090401285530056005c06080930d3a0b5c0658117071200349d880fd264a02c413181ff05160a045aa828d09ea1f8407f8c0e822f032c00b80b50eb61ddc120802b004a030434e82d70126154c08b800d04ca4ec407e9325016207fc5aa828d01fd045e04985530766463c0c180ff92e62822065c0250182024c05a875b0a3614640658389015e433a065c553002e00349d880fd042e02c2060c0c108d202d43ad87770482537416d8b8d1795030606087450e5a02d428d87bd0eb61ddc12094dd05b61a8c7c1918f171a009429d87bf27aa0ee407f8fe514363d4c2e08bc31409030605a851b0f7a1d6c3bb824129ba0b6c3518f83169a02bc3df8fe4816b1ef43ad8777016a0304054806f27620e241d680af22222cac1a640c1816a1efc3ad877704820094060872d0e8a1d0c3cc8017005205442a580cb022e2f640688389075a0e7c382896b132a26749c989be822f154c07e8389231e060c08b8a39149e11c44d24117822e267c2368a36822f11dc23589a28197005c01481510a76158406585e5050a072c40880ff022e292454c8aa314ea0e9c4df4117883625144a888e7204a045c092899f1472272c2368494824b158401481cb06f2273c53590451349045e4e6818d14a903fe51e8a8f14a60de453440cba9e20a4a060c75b0eee0904012853b0f0a15842a9801700522d343d080af0c6e16e42f381490a96456c29088b50f6621f435c86ed0dd236f205ac7bf0eb61ddc12080250a361464867879b095202bc1c4800d0712103c206840308d2154c28d854b01f2518c33f833106fa02d437680ff179227a205acac3148e40c44fd8aae80df152c012c553002e007c06580b50dfe009434d86fd00de2f8c08b809501823f5c3aa4117819602d437f802500de2f8c3a186fd0aa6005c9d880b11fae18cc2f9406f816a032c37f80250e861bf434d816f0056005c167811701824ec4054806e818302d4065869b169d01be08b80b501961bfc012851b0e861bf400c806f018214649f1872b0f2630141534117816a032c37f80250e861a6c0b7802b002e0b3c37e806f0182158400f855b00522fdc5ec8267015202548c28feb0c8a178c94d81bb057100962a9855b20be01bc0658025036e04942a98017003e2fdc5ec8095022e06b42668ae309120b120d6c06f0f91045e03780cb004a06dc5ec8125002e007c04a81ad25362fdc00685610aa6146c0158117039202c4167867f0e9218d411481d10f91072603780cb036e02a43e4802917e625920dbc01700521f24148828f036d045e01280cb00de07248728bf701520d1408b84ae839300340128125016a0064065851b0056005c00f82cf096612b434786f10cfe4e841c0828f09fa1d2417d953f17b1009609280cb0cde01bc0608553002e009400f8029079a2f8c5b3826b11de4f8c04a8b4f253605dc5fb8b150162181c0e982c9039214f4687426b81962d9c5f1874b016a0064037801f0f92105c243843715c6145c8cc8b552761049605a869b019502d603787c5016a158c16080cb0e860c04a6e86a904d60494037801f0ab60bdc36f811d07e2327415642f78aa6156c82f800d05ee2bac1be43018582472a16dc51b22dd0b2629e8db885830b04065806f0a3645bc3e242c184d602d40378327055b1f342a9855b0b4600349d88b5501f909ae1c480af016a032c037851b0a320ab4160826b0e962d9c6a686a9054a1cac3b482c907723e0435f8a1b0866301c42a8a1f0866552c1fe912e8593032c160826b0e960e24057851b0a3201bc1568d4d0e561da45b382a50d5203042b1801f0ab600a41d286df0d1a0b6c81a8ac1159228cc29e8932858301bc06582ad016a2792156c51b07661f1c3a183210cfd09ae05a806f0056005c17e82cf23961f1205ac06f016a1f3207fc38d0722289205ac0cb0a3602d43a1867f058635345f1812500de158c2a9855b075e168c00680ff2a621b7c5b1868a81ff0ebc28d8519081e101c209872b15c6145c07f8793180a17ca092c06f04d61f1208bc4890052158424e81cf0a3619fc3968749055a005c01481510ac2154c31e8ac7137e29245478117024a18a45ba42ad891212741568a3d149628dc4cf841b0c52211a156c49d002e00a40a885610aa618f424481cf08d227dc9d48429128a251c444901711b609d4277897f10ee294c5488bf308aa2da213ac9a3135a270c2e08a2c84d701bc13587cc84cf00342a98bf701fa518c1a2832704cd09ae2a9855b0a1a168c46c4267894e53720ddc00d0a7a04248e985370236) (ReplayFast.packedGroup 6 0x41420c4275831208f413a86e71e721b9469f82738ae2025c1394189847a0624373823d04ee062437283410a820a2c068828d05210a9e57f930c85230c840408cd103750a36190918d222a2e6c86a850d0d5e1e82145c0370dca01341a0838900ae15046ac8d5d01a23adc142866f27a2148c2658431115a3e6c58093ca850b0c84169866b0d450a060b18281047d062613b834107120c840c44281906623ac2ed41898a8215dc3fe88cf1f564db446987eb18c2013402b8037292e49ec3a094450cde10c40ad82e105a60c2414a885320023fe40c442778a82020469f82750dca1b9c79c91150f0614441bb8d0d1d5a177c4148b9a84eb15dc01b854118c25114a4b868111d109ae376826a84e70204960426b8aee15043c5426980ae15dc2a087fd288a525c46882fd0cde4aca133c2971e66457a120d4970dca1de211ec06d126d06de2a081b70ff908a62bb85412005089641b949683a30ddc3c141c98be604f42f841bb8b1244543d9918d0f06143428890d51a1a1e842ef83ba836f014c2bd88cf11a63e6c3f580bb01724e6c93f836506c205647d241b3a696165a0d6c58f08c1060e1ac83030ee1051e1e083c30fa104f63a48b7c81070a5c7e588b5115a1f7443f80830fa104c601b85268257076455840038262000c0954123868603f2090c05d0afe4aac001928a81ff004417982f9005902a624f851681274c6c19590f2812305442f3814880df1bc47b740598ca25692015c541070500a6a97945a804b47b429c401f8f621f12008c0110051005e2bb82f51e8614d2008c0590022009400f87c900221bfc2d0800d0de21a7c09e854b01fe02a40ff82171022005c1c08fe504c9007e00f86ff004a04f402c802500221f24015828529e100ae2b0855b0c8e1794149401f8022016401287c90eb6168434985e10dfe04f42f3800d0de21a7c00c802b003e0e0417d806f012217441fb4091802201643e4829309be15842a9863b0eb62db42218b8b083d01be2b0855b0502191a014c05900221f3a00bc01100b2271c504401180de004401287c10ac2156c8d4401180b2004400b809316b9005e03780250022521c1478017075e02a42a9855b20be2ca200bc7490a3600ac00b867f0d3a0b3a008c06f004a179c02c80910f8a154c28d80170a32156c01480110e92051c7fe814917ea04843908b890162417c2a5818307124ec2090c51b07ca19fa05ad18f039d004603780250bce178402c80910f8a158401481c9002202d413182890a1e072c40881210d662a5c52f89dd02b61dbc23a81b28243004454f8aaf156629745f0855e816b01645ae83af0451024e1d7849d27ed024602c8ac700de00942f085610122156c3e086448123009403780590ac2154c28d87c50eb6134c2f3898b086a1d9c048863b051e024c24e80cb0f623652048c05900de00942f3898b0bc22a6c552894f20020244525948716da270c08c82731749024602c802500de178454d85e71316056c3e284d30eb62a9404889c3051e024c0e8849d0ba2032c1fb409380b22872048c43504e61ac2037c0b500b2024c0d6812300de2a4454789ad0e5e1d844a388db0616294c243918e80df02d40db809100b215842a98635044a134c0378093035a048c0dd851b0a32170c09089c3137e26ec20d89470d66236c4da874b1ffa40cc2348274824304844c489870836262c4a388db0a36146439c86b3130a0c2c3a58ffd12f106ee01285530ab63be482f854b1e0637ec42b8d668247024c05a8091044a01640db823d045211a4269806f0ac2154c31a855b0052098c14487e1039620440dd81231df2417c3768f02824725fc4b78123133d08f604980b509a60244112806f00b215842a9863509c608f42878eff12fe0b2c4c9423d812208a609e802481270244012828f027901be00b802900de024a112c02501220a4409e41d1893a0ca20e4c9870d6626120ddca91135a11d4529413d8aa6156c82f816e812306dc05a85530ab60ecc1d283af0122143482f8389004a154c09e854b030504f68c7805907122c7c09e8b67054a286c5078a0313c904f602c8a1d231e2e24a78801700560b4c58d813d14be1acc52e4091875e00ac1d98389004a02d402c8553002e10fc048850d231e258c0c18b1f0046064c1f68b1505a506de3e080b4835b06b454889c30c4a2a920d6cef5169626b2049c0170052053c0499090816b00942b0855b04d2016405a87c5076e05ba08bc409236502d602c85a10f89024e00b802921c501be147814a80b3258c05a80930f9a016405a85610ab601bc13b82810c95024e04987c3022d024e02c828f004a024c1d98bd8822f01641478117071206da08bc059051e00940b785110a020ebc1d280b5015e01641478025022e06b407195750ac600ac2ad86df0a76158400b801f0c9619142ef94d10bca178413082fb156a2e8434882d303763af47778f5b1e6a4bcc70e41bb8376383470f8b931be506ee0dd86e7143106ee7af8c2b1e7106b628885010ab602d41d283af00b2128414780250ac200ac00b801f005243b4325864529a205cc2f282fb0bc21a44169823d295603dc0a78a6d0449045e15282db29562e3202cc0b50ac2156c0148059022e1f340d681bb16ae0ebc28691851332300c4eb879921da44420ddc059036f05bc01241ad816a045c3e68059081a)) (q (ReplayFast.packedGroup 6 0xf5e71a86eb1c4d0f5602b8fb726863be21e4d2111fbd0db60ef811a85031b9c02e85771f8a09cc6b188d1119e0db498e8f9b1f5617dc98682810a650f0e928930c87831b7c0638370802300444124171802205c2178c01105e10ef6008930e85d3004417442ed80220bb21ddc01127790ede00890be876b00446a443b380224b3a1d8c01126410eb600892ae875700447dd42bb80220aea1d4c0110ad504ce0088132805b004401642c583ca046a041c2c501050c6637891cb23190b161b3858f001a555c37695611d5d02d637694f2810702d4041858f1b9e413c1d483ad058a0eac18f833f0b1e3eb471d857706320d447d088011006220c45e85f526764f7a1d6c0b50b1e413c0418dcf07520eac16286f5063e3eb471d854b28de4dbc340866f0c7e22ec84d88af0d76148c5d3804120de392a162c3ab0752163c7d68e3b058a399a1d5ce710b1e3eb41948e3a8753163c7d68e3b181239a21d3c35128590e860239410873b1a04698852287232e0c7e086d4871f163c030c06101f50e16193936e86ff0074a91402188920082030c06119310b768c6854b239509ce2298fc4824b01742bd812482eb15ec16e40b585b6020c0ba80e31bc202d413994771c1a090429e8bcf1c2d09ce0ba80e301060b6c6f080b51c2209cc2b8809718a2315c62a808106f30d341aac6e5258109ce0ba80e30106385c041817501c60b6c0d98de0816b020c0ba80e305b6378470a80b50366385c1208e0d0a7a1bd41908355248637c410e8153a5e2153c0af40b582ea038c0418e1505b63784708857b18a2315429e81b31c2e0904706955d069a046c3728355248637c4102810f10e615442aa8557016a054a0d9c53d065105d616d817503663abc13994771e624b841208f4084e706cc13281b305b63abc139817486bb54045cb87931b2a18da139cd411a8a0d34372853d06523d046a38272869b14f4194805d0aee537c6b188d1119e0d8484d88831f561adc35c863f27be19c433a890b0f1216aa194d2ff24ba3f120d9c17505b606cca3b8d01184e3ab217dd1b9171d06ce68082db0b1e03f40d9853d0dda5424a6f8ead11a2426c37686b70cde24e20d9cd0103650bde3408bfe83670b6c2bb82fb1d6e14f411e417585b605d40d98eaf06523cfc29e82f702360d3437282411e624c242ab8b9a869b14f4a6f88d1119e22bc7cd860f24864c349748ee285ef14f479f85770bf609047988883018a2004771930d08a208c491542418a7a15dc9298677008609020d9c17505ee06ca181d0231002426c37695a52416186435c42f786060bdc3768357204642ec40342f78d7e0b6c6678ccb0aee14f437685972a1223444678ead21363f044578fab068a490c748821d2a2e000429a86b70d72220c3388675281a1e1c2fb91b483670bdc68086ed0aee0b6c75b81b30a7a2c2410e955f11a23ab47e088af068a47aca8b42f785b60bda0d9c5771d6e3a44375853d15f505d60d98f3f04ca0b6c2c780fd02ea3abc29e8329069a1b943078b9b231a44542a5893b0d5e13445718fe70be50d369a594de865314f416d8eaf00ba2c147a041b382ea0b6c2c780fd06520c0c0d986ed06990d5629e8778869b183c49d91150462138c91741b385b63ac42bb853d0dda06ca194c2db05ee0b6c1a6853d06510d3637685771d623adc9a58b08865717043154329a04620044018f9b115e22f446793df27d6175c92193a503463baa17bc57705ed0c2e3788b9a82eb046c0ba8f3f04ca15dcaae417585b60c0c08d85fb0aee05d42bb85fb2ab63ac2181c2db1a023ad2180d17f263a200217dceb105ba3d1a17bceb51e9a0b768bf925d16110b6e0688af28597216419d42c997ba4602160d55d023508f61ac86eb27d63bf4468909b1f8245ec9584169a436148a049c5fb06b9020e0b4823d0106024c160428b873a4452049c54101260a2c162c6f50591024e88583770dea0b14049868112b50b162a081fd1cd50b060418169047a15045e782c08173015c30188ab017246c2041c23d010605a416282ca817308c42eb80b920d64db2165d10b0dea0b2c2a081fc8597150475882c98ef2494a162c0d1047906b63ae9330810705a411e854101062f3c75b81ad068615049298677099622b417e8f9b20b506b62a081fd1e8d020e0b48035047a015c2bb8541035a07f40418f4702360d0c1058fcc85834b7c738428ba5be38ea13ad11517361e0c1d086d71a0906dea3b8f46831331841738541288a26a42188afc82d3062401b823d071215042c7816908c24b7c71d8c91191a1b9c0db4169831209d4145823d06ce39c437a81691c76324c2a0808117360af62b48557258105a61b386f523720c541bb858d1282456464980810a0214447f1816129a205a46ca85ec857315dc2a084dc855b4b5c0b0428b847a150414592df1cde32446468228851708f401b85770a8202041b38e6f192639c437a88570b2a48dc3c1880106a20ddc7d08e3a84ef15dc2a087fd11a248dc2dd4275831208f43ba8e668313062411e827506820134943811b0ae203449a28615012e09dc37286e705160204148c60310f24b02145c037047a0e2402b85770a823bac75b810510ae165414286570cde241c9e885230996213c21888ad05ba0c2213bc037009a15dc2a087fd18c2525c93d826911a21d5c33a86710786) (ReplayFast.packedGroup 6 0x325c3d9918d0de23e7c2c487990f261774344872a88730e2420b426d8a7a101493f826d02fa4c34828941483fb05bc0e880830a7a10e4194853d1cf2309c2298e810dca07f40818e86887314f42c7843905ea2f3c71e44398a7a15dc2c78e791c8e19dc9298fad115a22dc6ed8fab0fe2015c9e8936d159a05dc2eb90b71cad0d8673291031cad05be0e8816f06c110ae3d68fc12895087e2c4860321da15c404b83b50d5e087c2e582b68523076459e416f885602040b7843908a505be29e8571012e02042c78603076a162487686ad0d5e3654a9b8ab508ca05bc37a829082df0d1c0068ebb1d4211240b78be6885715c404b8081085510e63728571012e0a42215c53d0c060eee2c49421119e537c372829083131bc4960417582ea15dc373853d1f8a23544968d87179e00dc3ef818886c30744041853d07760ca429e805d0c2a15dc19a842b008619dc92988b5115a218c7e187dd1f363eac14b921d05664bf4a28863f27be1f4415a833b276e22141b283610eae16b4212876f021510ae8908ef300821014710842b0dda038c7aa442b8a7a15dca6f927b119e16e47cd8ab525fa3c6a202c05d0a7a4d0c0bf87e90fce4f44457956d27590eee29e85710b1e0eec3738fc5179e234484d88af22420bd46d68e928777163c1dd8c2724a622d47e18bdf2242101407191210cee37f43018ad315de38ba202d253116e1fc44568fab116a1f7461380430a7a015c98d934326fe01d43ab818502fa0bfc21543bbaaea3b021d5d56d119d0d4e1738903203e1a1a17ac461001909d629e857705ea564c46888cf02ee0d4a0e8c08303a20eec13a8439080a0eaa231cc3d0f050eae02e898f1cb61944ad28e730dea183c328805d0b1e15cc1d5853d1876565c00b86af1c9a08c434094d724aa463c8cb83751f1510e604183bb080a10e222fc6ed17b5110e9708dda8873074404183bb0ca209d473c841ba606508a1ddc27503a20eec1208e76877709d473b8adf03a3074413a80830836163c7d6808303a209d41dd841b880a38f21ddc08303a209d41dd8af7083610146e8441b8d7e194447188d1119e234c4578fab0fd6101420b43bb8b1e2bcc23084051cf1074613a80810b1e39140e88fad1bb1074673b8541196639142118bcf03a23a3213ac083087209d41dd8443083601744c786511876565c118845f01c64d04776445f81c63c52221c05901050eee1dd84050b1e3eb40718eb88777020461386510aee4e2461d88d11f8215dc9ab858f08be110c1dd8555019a118c75d8e931d824f1c46e4463808a025c0668cd51d763a4c10588dd24aa043c977844504aa4dc419d894905e2107c87b829521310eee02280971f5a335475d8e930416237408780b1088a115c2479371067605248ea90f7052a0eea22fc8d10aee45f2221cfad1d41106e221805d0ca214f420d804326e6565c00b88d1119e08e44578f9b1f5614847d093df0e0e222a221c5770b32233c7cd94511f560174328853d0836010c00b859b27be19cc0a387571f6217e4a29443984ea10e4680844308a61b9c120845581c63daa229c5770a7a31c2221c0e31ea50bde33782f688771404625443984ea10e42c7853d1f5a108c5e78ed5065a1bd416e44398b1e3eb475f4267828e099a21bc801078510d63c7910488671d5c3ac8530885734541334427840a0ece08792ef07650fb62c4939f21d90f5632594d10c8909d62bb80830a7a09d43288c3b26e6234446788af1f363eac1ea805d22ea224c7d094510c7e4f7c118823b05ce1d5c214925308550f56041827526e6234445783d524a64dcc46987eb119e3eac46888af187619441c483ed0d7e105c6f98de3184242a470044178a7a015c01b9593263601d4497852287db4dcc46987eb119e3eac46888af187619442bb858f07da11847108d791afa4d3a13ac08307aa14f4040842704ea105ca6f82f50dca19dc5e7925300fa1de471a407da0ee09b403e442f917a2aa213ac53d0712387c6bb8d711aea00dc0c48f5f0dea1de4291866f04e9062602e8fc50dce233c6b18f9b03124c32213c53d0aee020c213842f01a237ac33b925300ae4f4445681771f56162488a85330f66463428685d7120110be02183890a7a19dc5e792531b8e370c71a88b5116e015c3ee87f127a201d40c2817d05fe099a213c0810b1e35dc75f846103a23d7a1eac53d0aee0f543288c3b26e6234446788af1f363eac202842700ba45d44498fa128a218fc9ef823104760b9c3ab8429085737cc9a08e00885300dcac99413028e4a8c0c64427915e163c00685771bc63a4c01b9593282605dc2dc8ba122fa3a82202c41726e50fb629e8ec11bc63a4c13980372b26504c75083d782ee10121eac3d50d7e0f5c120842287af163c006853d1c3e3d4c4348ebe87ab163c00683f90a7a108c02e83ed082e537c17a83d707aa109c3f487e704da22bc7cd8fab166a4f4448c9412882f2344457925287db14f4211811907da537c17a83d7082e109e33b9076882f09b41ed84170e81108e2c7800d184e3b1a0dac0130369106e29e9373008650da20bcb350fcd102697f8e34880b16e45d043fda5fa3c821fccf5f1ea605d475f43f79daa0f6cacb43ef8d02005a1f6c53d008615dc46888cf115e3e6c7d585230a4251449ef867920a10f9e2fd931c87b708c411a93411e5d))))) (q (q (q (ReplayFast.packedGroup 6 0x2344a2c82858cde0f349fd41ab80ae06ac41c817f050906ae01b85771d3a330465e8e971d1e1b9c4408c6124f613ac34181aa850b4f443728284858f08f474e428b9bce20e474b40178df2256a000c28d01060a2c0e8801700024dcc16383270102233c7cd8fa106a20ef437a83ef0a7635343c143ef877a1bd416388cf1f5618fc340832728dd0ef616380b306f7163c07d42c7a6e615dc040858f11a215cc29e82c70dea035c6418c3b22fa38dc71c83850cfa33f41d642c7915e15dc49c866f15e638fc61d851f26ae2fac71b85b91c8225b471c428d83a2005c000828d01060a2c02e86510aee163c4c782c70706373461d93732b2e372c467823129ae3eac2c4860f0a6649545a342c780ba19442bb854111c62b8446888cf047208ec4578f9b1f563e849b6931b05ce1d64214428d81060a2c9b980830516074400b800111a61fac4678fab11a222bc32886bf054a15dc1468dc90a82015c566841726fe38dc9ab8beb02ee390469e8e38851b234c3f588cf1f56234432882a50aee163c57986f506ee0a341c18c3b1b9645f46e6825906f650d4163918f00a20fbc7c5428d915e194435f84388517074400b8001010602041de8e4505163764193828d119e0fec29e86f519662e6ca3786d70f050fee6a58e7e851b39142c48f9b25fa398c307853d28410a2e0e8801700020ef47228cb3010215041fd87fd1ace1b9473f828d05161e0a1fdce450a82020c02e85890aee233c4698f9b1f561fac97e930d26da2b3473182310bae3954a6b860f0c9e49548c743bd83a2005c000808115e60ddc6598782837744541d28782800306ec041800126e615dc46888cf11063e6c2fa83c280f34d8c443845b022a543493140018376020c00080e301a24dcc15286bf071219442bb88d1119e234c46b88f9115e45f47d587eb1082105c6208c3b00f23772000c53d00010d36376834c800306ec04186bf010224dc2bb911f11a2220c2fa917d1f82163c7d68c3b00023a8c74a8cdd07ed00062bb911f11a2220c2fb85f922fa233c7d58fc12136194437693570d6e1ae433a861d0b360014000833b066e14d426094a90eae0fec446434d8aee2344441909b0d7218748cd88d08377020c1a681ba84db504c33a956d04d90d3629e841b01c60c9c35f834d18123be402083ab0dca1de4a8943ab80820e862bb859724f60eaca4b434d812e30242c4834d0dca2e6c2ab8451077a09941488f20869b30246c78d930aee165c1a688cf04ca3e6c1d083fc8837106c1a086f505190ae601b82b8883702cc4de426d8fce09b20ddc0810376038c193858f1f5a3b1c37694df11a2426c41386b687ef013404b8205021e4b440d0c1a125de111487b833b052a00b21edc6ed29be233c7d588d11f82426c2bb88830d721adc2fe85ff0e6e19c4ab241bb87520d0419080d119da06ea1d4c6bf05b7163c0068deb1d8e00dc37682b884f7003475441fd8c1e46c20a9c60d0d5e0ea202cc80f20a9005e0e8808301020b6c02c815303fa005c328841a802f01744c78651196a32ec65c8e650a7a30ec9b99597002e395c46888cf046208e411d804f021e23e44578f9b1f56535c3078fa127be495417385d708523a1c6ed8601086a0c9c2dc85f90b6e3ec42a581a3228219746d9938f08ba1caa0fec1b31d19054e2bb8e451c8e19443738b99284614f461d8e3911a238dc45784771c7e4d44720820702a5016604181fd04f6194420d81fd04f601744c783db18764dcc4678f9b00b2408c0718efa80b31944acb823100ba263c1ed805901c64d0479143db8ca2017429e8c3b26e6005cacb88d1119e1d5c1188239047622bc7cd8fab1f424f7c17384291c164d046fe427b83fa06cc29e827b1c6a302422a427b880a00dc78383f707b601f498686751002200c45787eb04da504a0fec1fd08e209ec19380e30ca2508c4688c3b08f20f5c74a44798aee2e6437384771d460e849a88264874308141a283a088ef1944a11847587ae2342239d2ef083d0f5e29e8fc121361b9c2bb8fb311061ae4002861d24f509ee4de86e70aee1944a1188d5125a361c46b884111a61fac4678fab11a222bc47c8b99187601e46ee8cbd045101e629e865100f2377c10288730aaa4cfc11881531bce07cc30083d704f5054e190815280f314f4328805728264f342dc817700f22e846628ea5173e10d2238c57718764dcc74e88d1213611c46f6832708e6038c76444738dda4d5c767834507ca50c435b4471a6e6234c3f588cf1f5623444578c3b1d3a14f432882a50aee504c20b85b926ae01e476741fd9daa11c419381fd01c63b1a0fec53d1f8a235485a88d11f82426c373804d03fa3ecc35b8ecd052a19bcac844718a7a3f1446987eb119e3eac46888af0aee37ac02b803728264db456693cd0a46056c33a9050811b023416982a10d1a2ffa232c6e528dd0a1633782848873163c21c800c85b7020c23281d105b6163c17a8651054a163c9b9800d1086234446788d30712376c4578fab0fd6105a232c2db0b1e0bd474641fd8dd645ca0e8c08303a205bc23281fc88cf25248e54465810211942338c270c06162412090ed1c7e44547cf878308db14442ef8d0c88cf163c00683771f5a118c0599253116e1fc44568fab116a1f7461380430a7a1afc2bb805726fe01d49b6818502fa0bfc3ac826688cb) (q (ReplayFast.packedGroup 6 0x1b9c3f487e7028e1f4c03d8fab17224db498d83d30eb2169417286630d0e244c47985ff110105a60928571051609a40b482c701a2038c621827b84c6020404b827a851709a41318125013a0a2ca3b816e851708941328269051605a42bb858f05ce54742ff85fd001a11240ea8cdb19ae3b247e288d1119e426c7e09467293e4ac491e833b046e08cc171878d0cc200143879459079e1902173c22504ca09a41458169024a15c404b85770b1e10e406686bf04c6020466d8cdd19ae0b9c1aa859685cf11240ea88d1119e3f04a33949f067608dc11982e3000a0dbc1e79458858f098c21a428b82d208940dfc3070b1e0b1a0b4c26904c608940928571060e027405992fd046a20043d681d128ee0a2c43981d301c60ef408281bf077e08d497e88010f5a41f42fe85ff100622f431f87571f36233c7e288af0082148c741867105ca05a2145c263013a0744a3b829104c909a613480e7010509a6134828b024a020c07082250aee163c21c803305ce4d4c06785b908ba3b22173c269024a020c11280af0ae2025c9a980cf076a054c66e86ad1b290b6e37384ea84d30b6c1458269006602cc082812501060864112857102ea022c7aa83a126a64624a3b95790b721e147f5838103be4eb422488b5103e2c945a1889b06ca265c24042db84d202e40924269824a020c10c80e1044a02bc2b88c5f08b6386419482691c510a2e041828b044a0c1c2c780e7058f003474a428b8106039c0928083043208942b883070516248c77d428b810604940708225060e37d405cc577017109ee0d586f5258109ce7f59188844b15dc3768597119e3e6c46a90b511a222547e0909b04e6049413d82c700da0a2c376827301060b1c41c838904490a2ea3b804d0dda020c1c4830725fa0a2c27692bd03b20b9a163c2c7024a15dc376859711a2426c45786ed0ae236b2163c389044a049413985770dda165c468909b1f82225446a90b5119e3e6c13d82db28ee020c183858f25fa0b1c7d68e96858f049413985770dda165c468909b1f82225446a90b5119e3e6c13d82db019a1bb42bb859704e6020c4678f9b25fa049413d9477060e0b1c18385770dda165c4678f9b25fa32f466086bf07b50b6ea3b86ed01060e24183858f05b60d74702800d11620d5c6ef435da8ee1bb40418389060e075497e835d0517163c006828a86bb013437684ed257a0b9e17e86b7089219bc19d87e508fd0b6e6f792fd001a377213dc43504e715dc09282190ae21bb42cb88d121361ae43c2918884d346e41ae423d88920cea092c09d0002039c13981250b1e08f47908c0904f508f62c7800d009a0c1c1738e9b1d8e010408286ed01c20fbc16d8269068a08f476642e786520b9c1d080e107dd0b9e60484291ed509ce09280e704e5022e02e8577011509ce2c7800d05ce09cc2118ebe85cf163c00686bf179e0fe2139cc091ea609047b541258aee049402092430b8249ec37286e70dda03140738470824b04940738225860e163c0068ed918123a3a092c263060e04940738577006e09cc112858f001a3bec74a83a10dca1de4a09852322fa11d2092c0e7060e163c006812501c23772092c307024a03846fa423f9222239c38642258dda08920b1d30d1f4218fc9ef84c705ce058c11f88ed106511c62c7800d08e23a8a23bc57728fe494a23ac80111762344a3894de88e31de4791445d8dce49ea22dcbcf048238a2183d121060d11560708435813a074220dc1ff24d10fbe2c7800d1c4e30246f543a995ae4c9a183c09d0002038404e800101ce14f418383ef013a0004378841a860f0ea404e800107de0c1c21a4439801a379221ac5770b1e00345c391151d46143caae8264860f14f437683a9013a00041f785770b2e23441838434833b09140ce44358b1e45f400694af1bbd0c1e1a683a8844b15dc2cb88cf1f564db463088d30fd62344457803726fe51140ad830704490ea61f7809d00020ea429e8c091c4e1afc15c84298dca106e5cd84178f6615948c9893a82a716240a943ef87de02741fec0e700010fbe2c7800d0a7a027400083ef07fa105c60480e11c51105e0708dec87fb027400080e707de0ff429e809d0002163c140800d082d0a061318280882f0274000841701c2379220bc4751f890ff61f7809d000214f42c78329001a03846f543ef813a0004073858f001a0fbc02b8541013a000413181190aee33bc1fd834d1d920ff47aa867724a64f4426588ad08623e6c7d58fa1261a4db498d816312ae406a1fec0370aee3b242a0821107422e1c79185fb2aba21fcabc88ad068a545a1d0c0370a820e821fdc5411ed621a476a43ef8b1e00342a08fc511a61fac46888af00ae0274000821104c6012c08c83ef04e6067c14083fb21ea3a8a1fdc54104e63f1446987eb11a222bc84d86e700ae012c316915d006e45aca22810f05fa3a848468ea487df15042bb8fc5119e3eac9b688d30fd6234445786e702ea3b1c01b85210a464dfca22873d27e6056c183881c869b0d346b3409383ce024a1dec3ef1bb9016602b803302fe016456641aba8ee01342b88083126e0d044399345250e074c0d5853d077a0ca47058b3d1c5d0fbe6f78b3d1bed0ef60ba84051dc22cf478041ab8ae2034429e887303a601341a09287268a51dc2bb81ab1bda377c6f38ddd0dce3f140208449292e) (ReplayFast.packedGroup 6 0x1fa445d9130802f14f400b81690001005e29e80010c2a033c1318081011602e411482a7002e320c8dc86f5051a22ac0b9805f03560dd41b982611fc64904969405f867e088408883e50f2e017a00bc0cf0002022c00b826301021b9418a83ed18fa22aa00bc001049e0ddc06b808b019e098c04080b90aee165c468826b055a31843408016855b37546e681d922ca519a153c229000218540678263010202e41538c830dea0a340d5846d22290a9e11482a70dca0ddc0678263010206aa153c2290172033c06b83770d7e098c04082a71072118a153c0b90572372a140c0b9019e010404583210aee20e4a4b92831b9109ae1bb85890dea0c5419093b50a0a13ec0d682ac8453033c13180b90b1e2bcc07d41b9a2e208841f280148003033c1318000820f11840dc40cf819e041c9078082819f041c06782290a7a05a2114c0b90b1e08a40068e3e845309ac14040cf8b1e02e415380b3019e01b407c40cf820e020c05c8229196632c40678dd88453041c1538083017208a40178c9f1ba6033e2a580ce854f02e41408af31c7e0d3472242818106022c05c857715e638fc6e48049064e06a42a5809500a21bb429e94df119e3eac9008532820f022c1408321071202e40838cb9196a020c15280ed0056376c01b80db1c8e0e8437294e70f0a207c33789b70d0218fc46087f110124dfc9cd82a71f410a060838083050202e422f8e810aee163c29e800d29be391c467805d1f5614cc2eb82c7202221a46ed42c78b72173c9d58e56850302e40838e8d1d022bcc1148e46820f020c05c858f020e036c140854101da0e0a140c6e71f8a234c3f588cf11a222bc1c480ed03663eac2bb936d18c21a1404582a5006e504c9bf94450862056c9aa41b381720ca46e44107810602e4579828108be041c16381b31c7d0b1e29e85770b2e233c7cd8fab22fe022c1938049017215dc0d4854b233206d402888b90a6638dc2eb93ab0b724042083c0b9020e00ae2c7802a820f15dc2cb86e3020d0a0629e80b915e60b1c73f82811c7d0b1e7e288cf1f36234405c917f07ae3912083c0b91b92041c6e9429180264f92146cf9f1c890a2e2fc888283a3112450341b99bb6035c723416991563e7c11885d7282a4c320b1ce97170e3a92045c28b03a205a405c808b02c6483c73c416381720a2c045816903a20a3406d81751c79022e0b4828b03a20a3413194fd011602e406d920f1c8d022e01a85411f9622b47cd8fab261a058c23b81b901150a3614581d102d202e414680ed1ba10a360b4828b03a2036c0b483890516074405780b901da3724221921d06a2118a145c36702d1089637a822484f71d6429c42778dea06aa120d29d0db908961bb81ab87da1e0a0b4c169035602e4739853d0172163c00684531f9638fc372877908bd06ae30d81690b1e0034ab08eb882d3309c40680b90b1e00346808e3c824b1e7424d40c18de20302067c1a90dc1030649d8565186d02e609280b9018201341a092870449030604e81d101ce02e629e8125060e15dc05c81690182033c0d580cd1d2a3b247e286e704f506ae2c7800d0182163c0b48439024a02e410680cf0ae21824764933305b5033e05c8125019e03340b480c101c2337404e82fb03a1033e2c78bd902d2030409280b917ae08343048571019e337412040c1824a02e410685710c1215dc31d87850dda03020b7d3ef100d05a609281690ae202e410681ab060e15dc13b816f064e0a2c372804123121e14617881e8517165c13dc8d1008249ec84d88c484ef049405c8bd70c1215c404b83ba835711540b4c0b30b1e049405c81ab01fa09dc604816918be0ca417d8e2882d3049413180b9041a15c430486370c7616e43c282db02d109de09280b903560c1c0b78c0919fe0bea134cbd7041a18242b882418c6e171c2e683ac82d302e40d881688357049405c820d0c1215c431d879d068e515c8c2416982d222b49d641258a7a02741fe809d0002163c00681ab060e15dc0928ec71d361bb4020859724f6233c46985b91f561fac070913107dd049607081ab0b1e003409283ef02ea52bc1fd41ab813a06ac000422980ba15dc18141ab81c206ac04e80e70519089629e80b883570274146853d04c604940678225048252bc0d58cd719b63b241148de4835715dc0d54241860e377474a80370dda09da112c1b104c615dc11292430b820104456927b0dce05a2112c307295e05be604816e837f01742da41ab8b820104376927a82df0ca477d41699f363eac0b140b9860e025c0928571044a05a405c81ab010602040b780d101c63a3c6648ddf10721b9437392c11d5505be1128169017205ba0d5c0e7019e3a8a0b7c58f001a3a8a05cc16f024a06fc073824100da06ac09280b9048305bc0b48125037e039c07181ab0ae2038c0738081012e1bd462792c0837f05a4112812502de51dc1328571012e06fc6928d271a4200bc1bc416f84820274073816e848305a41128f15048206fe1948f2282d304942b8809704d2098c0408169037e0b1ca3b80d1051609ec41c80590dca1b9c7678ce1258109ee2b880d1060e330c036827a851704941348169058e51dc13180810ae20c1c04b92fd227a3e6c46787fd1f8a1b941488f011a0e4b020dfc16904d2089409282c728ee099414881bf00b3076402b8577020a20e456680590066))) (q (ReplayFast.packedGroup 6 0x4245008ff71d4e18241018245161a07d474c819b24ee067411f810f00ca00b20d4c60328f9065611480e123e20b1a0aec00d0002057407080250dca390c6118e7482bb003400080250de240ac2dc8af90cee05720adc00101c20094114902b03524e942d885b90dca3eb40ca81fb1d123a2c1388e750602056c2fd9219170e39820cacfad004a08a481585b90dca0a3c4d0815b804a152c0d493a50ebe0064024832705024664032902b0b622ffc9f6868d0e9a17540ad83e122ce2ecc0ca428f84e2057675e815d1eb908a6378802483f70034721418b90024eca0adc1a92332006c17341258db6430a012c0010049041e2bf955c804b038401240b980860d5204fc327256d0096012809f1cfa3d9c0928109205602e42dc8ef703ea48ccacd866f070a3d4204fc02502b60354083809f024a0a3a083ce8b0dd206a42a5902b0b7209c40c58e74813f0354084809f0352098c3748107205616e42a582711d7a062e8cc832727f9041e08381d3248a028a083c35f0dd2041c0fa82da820f1ba4036830922fe0d7c3748801100e426c85a938708f60e6204fd1af0fee218c81585b926222be41948f5c804b056c06a809f020e39f46c680250a1e152c0cc87cf1a561e6c4a480172161009608481fb0049041e06a815b070206a4131806d020e11a428782291c863a2c374835f031508a61c082b9178e1ba40c5cc1d18322b9432c842d121a062c81283fe820f056c06a83810696041c4cd8e8a820f042406a81fb057a041c11482b8804b0354762805d1ed215f40d481090f1e0d8c77b81070ff61fcc43e8fab0a964e9435d85d70cde00921b1c0d51d8a2e1c78f85fb06c6059215ec2bd1e0a1e3c5c380a31e5a1fe42fd8fcf211218ba184cb5906f62b6215ec0a304531fec43e937882b703542c483ed02b6027c3d9828f07c60af4114428f9ece3b442bf830882b722740ad422d8aca0b2204fc09f19ca49d4655415ba95e056c08c8615045a03542c487b3082e0a3a144c93b05124562147c22904da077482e415b81aa056c7298ef724ea3a620adc61519fa0fb42c481a901aa1ecc0ad850f042641741f9814d04a24604114415b970e06a4131806d02b60d2c1c1828f22b10e0e58c8acf06f72ab432c414d87d205321bcc5510aba52c21b7d1f11ed10afe15f91ae86cf18245694365803646621b0cb8f06bb152c193867b0d550d5633b954d26210d36053838d023d0c0e18191e0868f200405e432b83464232194c66f070909263e784d30f890676977819c8403092422b820086130c24744424f8956093a18ac1eb27e10bbe35082ef0d550c263638ed0860f1b740ee900e860720240b242fb89da457449290fd22950b9e0cd810285cb0d641c8911a85c7160492d42db87022cba100c20103990b1e74582b9a4ea3b4a02cc05929f106660cc912c827b1d7c09e41bd837a02ba156c58907bd0a9e020861085230e2c3cf4195864e01249c7819501f50a3602490d7201203ea140c5030a2606a49c7427585224e62136cb61045109ae2d89218849f2f940844139827209060099550829b17440a6423f804e50a2114c6db06fa1b7a0adc15b0211077626f84db0dbd056e9f3815b1d1107463ff80ba837307b40dc41c3807648cc15a85b9113106e68f988fd065506ce7f481d0831f013c1f28213031e4e5a0cbc66f0a4905d63a586aa82df08c41a8824082b7079c73040cb881a032a083c03925f5033e4a49294816b05bc7ba408b806e296c291407d89fe107a015c6f524c1000603e800100561c2c01880570a82022c15285770fe61fdc5c18fab0fd623449b6931f21d201cc7e2843105c2056c184823f109501f600090f3005701f4000853d005615dc96f803d0b1e02d421c40b98a9641ba040c7970e56107c22c84b2805700041b3807d0102022c083802b0092000405c858f071e066c06a8bb502ea033c0cb826503c64e8c8fb8ea2832f45549ee417583f60794ace40cf9f5a3b1a040c1070002163c06780d5176a0202083c80d0001040e1f282132731033e045802b01720e3a064c0ff0d1900ae015807daac20002015c07d0002022c2bb858f0a7a00f400680b5005e3a5466e81f703ba07d40f48ec70056099203ec53d0002022c193807c81074ff464c402b8056020a040d089215901f642f94ff0fad017e19f81b880b307c40f78f708057548400bc3270092152c0d49199271e019428383dd032d00060008059016602e400b802b02ea06ca00bc001011608a418f80171002426c37f81c326dd005e02c92ff000302e400b853d00b2000430a80cf0102376c01b84051cae173c13a805f00fa22bc13640818102000400b80b900b214f4045831f0a960324372947b28de41bc33786811cae18fc02093188193000400b80b9019e016429e94df119e3e6c98692fd04620eac1b04081802e02e47408d0100b3005c0008615019e022c05c857700b2391c29e86e71f8a234446788d3115e3eac3f580c9020638dc2e780810a9632640d180512025040e05c80171c8e14f43738280819302e4067826306f502066e4803728264db49bf94970e7a3b6a02cc001002e033c13180b90aee163c29e82f5001a32e465a8107006e0ae437281031d0e016472b85cf049e3994064805f8a7a15dc02f405980ae005c06780b90aee4d0c02c87e71cca3eac67c8f2480bf) (q (ReplayFast.packedGroup 6 0x11b602e804107b6116c33b85b3052e47cc1f988b5115a183c10587dd0fa2488c19d407980f2162400b8d5108da02cc19387b30de24dbc184c309222910de08281d527d101e603c8437021213b4193805d0afe482c05a85f50dca005c2a58c1126de445449d92190be613448a2443780f201141a2832706ae408c400909b1f820cdc14a923f05a501e62bf845b07560fcc307807902120c9c21b878f21364574a7f86ba875717ec11a954e80f30d1422c805d0afe2d141f9820b005e0c9c8dc807904624c3440088af104e47ca0eec05d0afe408ca3681bf10020bf43378fc105a60a5496341bd89ee13e40ee80b3044615c404b85890c060ed4a9b815321da46243568d950f0a06f491683aa89f313dca3b81dd802e02cc2c4860321da09a40ee911489ef005c5fb44f5859a0eea279c389015e06ea278c2970cee010490f44ef871202bc0718391037513ae2e080b886db07ac1b644e987de038c22a44e588a6042418883b2899b19ec86743b5812e15c41da42118b121bc43d9893b099a30da101c211006e0d14a8b88b70fe249fc101939a89bb11246cf4483802e0f72199c717066509d601b821307ca120c13a85b902ee48d226dc2970566493c96344c781ca122a164c4c7059113662ba86c689af012c087815b040a3e1a0eec8f7115500463dd85570aaa15642c2801103ba0dc2164c56d0b0a0b22263c5850c122b9c87684c689a70b341fe44cf859a0f3a266c6db20cd132e224810889930b341de419184160d1458b40b7a0ea155c37b87b3127a02dc1434081851e042202fc22100be0f9419f90210ba62ae4a1981910101131e2b685850136131a0fdc58903f5131e0a986090136172c9e94025885a11dc012842287ef11b46a885810dd2308c1e983f7023617ecaae9205021219bc0ce43f787ee522408443f7a6f238b448d85f51faa0fda262d2f9100113064008fbe897f014c25744bd895e3d4a256c4ad262112ee1b48b32897345f4400919e896f1ed423c4399a6f21e3c9b5430786be1ba488e86b928f20e648ff90812979080e0bb8202835b06b418343c18b1a0f02133cfd504cd0ab60d682ac839309f40e44061802e0182153c5c1054d093e18085f5049d12ce8ae81f91236247c7ea91a725c90fd62c083f4844f1bf414387b7044d12be2c08fbc87eb51fc9884315841a04240ec8314867b0cf405e41d98ae20fd43a3874d2a51002600483f883a30fe4206805303a254b2004c1d9001112ae1188235095512b661488b48957440c23a44a99f822e12138c6e904e1129e1aa811a894b2e141ed424f8dd20d7c02e917f28b6200c3d188bd27c21912000c001049d128e00091d8894300045e341bd800206f224ec0011a5d12660008dbe892f00046354495800231ba084c0010211124e0008caa89230004654448f80023a2a246c0011959122e0008f4a89130004685447f8002339a23ec0011a9d11ee0008d5288f300046eb4477800239b223ac0011cc111c60008dc088db00046aa4467800233a2231c0010ddd117e000865888bb00047b4445b80023d9a22cc0011b1911560008e8888a70004782444380023c0a21cc0011bf110d60008e5288630004687442d80023b9a215c0011ded10a60008e32884f00047b9442380023cf220bc0011e9110360008edc880b000475343ff80023cb21fec0011e2d0fee0008f2a87f3000470343f380023c7a1f7c0011c610f7e0008e1287bb000471243db80023d421ebc0011c390f4e0008f34879f00047ad43bd80023bba1ddc0011ce90ece0008f5c875700046b543a1800235ba1c8c001195d0e3e0008e98871b0004769438b80023aca1c3c0011d790e160008ed087070004672437b8002338a1bcc0011bd10dbe0008e4286c7000476243558b020da42249307017507d600080171e79000e0fa8002822308740229341021e183c977825526e2230a040c3e502220884040400387a200f400181270a3a002c466432988ce4632116c22d0f361f2a175c57105d505b6103816c862317040ca43098cfa0bde116826c8183252426884cf01810bae106918885cf17343a842db970a493c57742d18a0a4922037c58900dd05861758160859750f445a42c98c1208241d94009889208d421588010012467a08ec53b0239002600480070595078e0f1817a858f1d74388871d0cfe1a8a15fc3212a0d0af62b8821923124d4c3a28603012e16241da90ed059106ae0d5911511563e7c1b981731fc50ae618884fe807f0a5c5c2803f23f90a3e0ec823515b6467a146c7b709c1091e125824680ef04140ef83d100ed0a060f981e7023508fe30a869703ee37c2114c38705e1086e19f902084070bf481041fb8c1e109a0d4d1710cde0a5435b83370dca0e9a0cec345008a08741f292bf05a2009c047814882db0f9455c925525de50cc0b6841e83371ba49bc835f124a43f445840ab81562c4a0cac78f02bb19dc40c931082b7133426894d681c3183c54e40d5800239f2012d2451b45005e06a80e10002005c73e80171d8a005c01286f106dd005e06a80010336056c0708195195e0574012801906f206a400b419b81c20654721815d0afe01741a58327004a1b942a586690519065606a800102ba056c1148195004a00f41c08ed3178e1b940cd821b064e15f401e82bf05ee3fba0cdcce90092038401280190696) (ReplayFast.packedGroup 6 0xe2405780cb005602cc96f853b02d204240c391af0ff61fcc3ee853f1f320c841c480af07be04ac13483f8830f0c846a68cfd0b1246e40d18c99036a018c6d9872b23021ee436f8375073e0b220b4c321013a0cfc8b8801d193203da0a9d2b90aae1554077893d222a1f5449d4111842a173c4b040cb8196044405980f304210446065811102a622740158b87002e44840b481090d7e061c083878f006e014c2bf853f1b42408caae920b103e0efc2258801100612742fb86750ce2231c7e088bd122e50340964107820e0fca0c3c45b030e0fea0b4c10907de041c1fc41538196044400b802b170e03541c8849308ea11e42bf853f265a0eec8dc8153021205a4aae845482a733f40cf8213029a319c1f2872b0ae641640a941118196039c065802b170e11d408883bb0cee063c0848195099211520cac391071202bc10a85cf124e0adc1268080831f04441dd839101960e24057802b19fa16240cf80ed0426053425b91810dea524429f8b0e822300ac0658b8708ea0e440cf811108aa063c0838108831f0e2405782130a16063c10d829304a20c72088c04f033e08541f185cf11720ea400d83732a4902b61f7819507ad02ae0fd84d7015a02aa065c0b304ee032c088806d090204440368bd885ef23dc49d856504d90446059811101ca1202088c02b022202cc07e854b0346448405982f71b760a0a17bc04b016608748c69115093e13f4058855506fd0a0e8c691150f4223dc306893a822300ac1be860f021e08140e78445078a081466381a30a960a0c08882f708b10df6307802b021e08140e7844506fa0f166d083dc86fb5224141c4d72229032e13b80b3019601b424080cb006e09dc015811908ee1234248857f0a7e0a0c23a8235252641dc40086750ce222bc20c8520850700ac06a932d0776013c249839119fa043c307837d0ae60eb42e888e112da45048c29115050624ea1bec10f0956082426740cb84ee032c1be834e86ff46c4849893a86fb00ac0598481257200442aa83c506fa0dfa1e2c41104c224ea1bfc1a32572004437983ed0a8a13cc2ef864c86fb00ac0598481257200442ab8c9900ca0df449e434f816603ea164c1a3009e0c8c94d837f271d032e059802b0592183c13b858909de120437992b90a8a0fb42428557002213c40d6834f09e60f141e387190e46328c065856689e7068c0238949271e3ba485841ad808e183c087809b0b122374103925526e20f1c17881ac89e34ae40088557005602cc24085890c1e12143799489193200740328327008e16241be834b0d863fd4a9181ac89df00ac06a847900c213d2275d25f2ab9137629f857f006e0fec11a92fd20ee478c1f5c801100619d40be88af07d5133e029853f164e4c32264c78f089244fa217d55d07f90fae2909051085d05d61d685d102ea053a164d291059211e21e1c55523090c2e1f5952c805700ac29f86f1061621ac2b288c110120f0a242c2551481059e33a867102cd049688a824d0249084695c85550aae0842240d2b90ade03d211ccf9b0fe208e21dac53f248622b47d58aa90bae15fc029886c86a7490c7bb88ac84ef0e2405786f507da06ea134c60f0dea07f449d911504ee177c12d851111f61aa211cd30d1f4249fc8a1939a82df14fc2bf803702fe54b48f187e90fce08e44578f9b1f56148c2908fa1155204b4338835282cf18c4317845f0bf217dc97a407985fa2562015c02b24ea09a4015807908da059c6fd8df50f6a08fc1da4167813a05bc2408167076b1bcc1da8b5e89031bec3da8e1516be07dc1dac555076a445a0b7c09d0166098c85387f301ea1bec0b792de84d301e4015803d08720f742bf805d0f6a0f7c94581e924760fe411891f4805700ac134856f257109a6134802b00f201746e9846d1bb212046e7857f241617eca578dcc890302cc13180f488db161489b4269805601e41c480af01d609a21dac585284205be29d816e84d330f40dd402b80f211e424b802b04d20f7c15e83ef07ba01742bf920b1b4217ec22283f903fe1f6a134c07900560f7402e826900ba10e42bf83ef168a0fe430784972046200440188af117a1bc460891b1127621ac8c691f30bbe096c29d8b530cde2dfa134c097092e12542b883b504d2054c35683f91b2a08d426e9537021100ae03c802b01ce0f7a040c7b30df2162436d8c78805710e404083ef0afe0eac1fc860f00ba24ec118930d100222bc27891f324860f5c337853b0055020602e857f012e125c24a8571076a09a40a986ad07f23654a9b8080816f028c3f98f9b016d0b762eb844680f30b7403c8547235e1fcc379816f8b0a561c2aa855702dd0b7603c82dd013a13da16ec2dd00f10a4633b83d1090a0a4415842dda5be14ec37a832d1a9a13ca03cc07901e20b721c9cb53236d05be02e857f1f363eac986816f1f410b762a390750de6151c0598557002224f4a9d837c837b03bc734407989de13dc0de801700f210ac221842d05ba132217dc4ed0f1e120216ec05d0afe1224218920b204612e42fa8803081a46c449d88bd0bae177c12d853906461a04378946e80f3005c03c82dd03ea0f4c275841685bb01e4236810900ba15fc267831107b613b417d83930dca0bf416e44cf899e116a236c05d0afe11b42678b4509a62cdc17bc58901660b341d087b30de2463488a879b05ed)))) (q (q (ReplayFast.packedGroup 6 0x42c014802b01ce1172088c3410509042e1c480cb005200ac085842900ba13042148fc107ce0fe40ff87db088a4672085c10b0a7e04442c091e110023f041af88e5023e04840ff91330fb504868f0880102420f9c2064121806e1ca417e91e1100222bc291866f213609d49bc8108823f0ef45c3917d07f904462298b870afe0ffc2fd9228821715fc29f8352817f2004457853f248500a60748583000600a401b80f3017e16042a2810b0a7e044472e8b8726ee393c2eb924323822aa2088c0030bf645f406288851176393c43193df033e17bc290410ba3c2201c49690b51002426c1319379060d02fe01485830a8a00ac001857f076a395c5c38e65017e45f445d40bf800600ac1da8e57033e4804554402981e6000c01580ef1ba6000c6ed805d0602000c6ed86e906be160c2fa85fb1b9a092c01440618b02513405f405b81463e549c34003a3e200ac001405982661d0c3e783af134d000e00182af00b6098c02c809d016603d2001c05900c2000c6fe803d00b64a2c0858e0b03e208b2085c05b00b201840018dfd22f21fcc7cd803d0b064a2c98695951c15016e02c80610006042c6fe8e1702222e1c71a8e0b007a016a085c2af0062000c085924b1df5042e0858121023e3d02090cb87023e0cd47b58d9b02423c8a08fc53f069a047a085c24d00c30164015842909320cd4030857f0a7e0d24134406184c601640158061084e000c22985cf085200c494583ff27a615440c340618056016421483350932018499b81f10fe61fdc7cd8fab0fd615fc29f930d15521d04618942528a204b4856818d030a0b8495040618056016421483350932000c229848b170e04841ff405b8bf607940954059805601848f8800308a6068c023805b007a01641d9829701da122c94591af07fe1fec948810f1f86109c0f892bb03850166030802b23e2016c02c80ed0915016601e802b00c247c402e857f0006114c0d183350932016c1c4826325160ffc9488d3d084e042402c933724761fec3f987f9046221f47d58fcf29ae463c32485d7028e14ca030c0f100b747c4015806d00b603bc0fd405b8056042c2bf809d005609dc02d806102961b1c7aa414ba35e1fcc7cd930d046200f4945857f04ee00ac11d81a30b0634f4361406180c20eca02dc67704ee068c023802b02960a4c8d78af91f261fec3f985b900b63f0c15883cd029e043c8db83fe8527052c015803d09b63d020a5c2fd04ee068c02391af15f21fec3fb85b91f86218c5d1853b036a052c0e98291852e070a13bc02b000609dc8f8802b0006136213bd1f11df509a6018805300061fa4400940484771b1c7914121806231943fb87eb0fe63e6c001857f0e8204847b68c30845b1b6471a41fd807207dc92340038afe47c411d800303fa00ac157853f045a0d5c7a0423b83fa000c11d802b23e2385a11dc003053247c401581fd021749d47a040258e022d7a001c00310460092001c10b015e429c3fb8863234e1fcc7d58f9b0ff6226c7e1887d224a00ac0f480390afe01743ec928b1f424c34a2891bf04d208ec1488293053209dc70f80031c6909de96f853b004a17046d7866f0e0241b462d8e010b06183c13b947a853303c4012400386d6000c3f7429385221f6485387f31f3600ac0128321052625646d74293804a03c42044291a14e1fcc7cd810b00560a4497f8f6a852307f40158025023202740598daf249a19bc29d827b8e4a1bf407a86a10636023c3468715236d09de242843b1ef109a63ab827a84a35234392410b83d24382012d275005647c422e92df004a10a40fe848b214e1fcc7d5857f00ba152c19681e902161b3c919410b8a9616e428e85e90bae14e434084651381000e83686771f9617042de85c30d764a24001876d053244ea012c1fd00da014c157802508462f547ab4025805607f401287d90915009615781fd023202740128ffb23c1000e0f4959b0622000c14885bd03021e2408541fda3e207f401587b524ea11720fec583104600ac0fe91f101e649d41da8f6a849b14fc273422d80723e345988801170622bca769178843700ac717421581da005a0fed1f103f9084e07680ca8423218ca4a41fda4ea07f407680ef090507f693a802b085203cc71441fb802e10a202ac0d700aa10a20d6c461091d06561ac86e910fa42d43ee8fa9072e3ecc337877a831f1ba49bc951f22e501be3d986f90a1a08b403781fc828f1e3c8ae86bb08c619c433a851d126218bc2fb85f9113d047e02e857f007a02849d18955023e1fcc39e867106b63eac0a3843327be18fc2d2890b1226432c43f876d11e500ae378802a830f180c0c394210fe646ba0c3c03d0a7e0f7c050928b0fe635b41fc40b7802202da065c0ef002d02de2c287b3214a24f2037c5df0101018e0f882c48057032c04e806302a6018c95c80110aae15541f685450196027401580b3222a24ec49e806f06fe09541d287d52316043c0d68ae3008e145c0a4893f03a6014405b412b8afe40e2031c0cb013a018c09580b302eb005c07c412b80c6032c04e834e80c7032c3da812b0196027401580b325be14ec07b8cfd071202bc02381a3065a06d4163806320de15cc0c381750455061e93790b080c70cb464e8063058e068c1688187119634320c3cc9d00c601940d181b5008e0ab40a781698ba242c2095c0cb0f6a) (q (ReplayFast.packedGroup 6 0x155c098933f021e073c222814b25de0e24057809f005602cc0028149012233f401183e9017d0526025821d068602c42aa92ef021e073c2ab8097029a2e840a485c9090e02fe87786b5021e1cac05f822905d203fc15183b90d3219b20a5c231013e16040b8829506d20cf2098c09f000e0ff425f83f8817b02ec0048109017a027c05c8007043a0d0c07183f907ca057c9fd85b90cde051c090c8af026102f60048109009608741f28091821e027c048800481770024084821d01720d0c071809f0b020f7c0298037017a0da405d8801115e0484a8b853b000902f605c80e307be014c04f84af07a5002604f8581001207cc05e83d30f1e057430f814a817b027c00481f30502043c0e9804b0172160443980e30aaa0f7c99f8053046246f44008803115e1fac98540098172027c2c080090f1e02f4160414b8b5e45da05ec205021e11a407183df00a612bc0a783d2801302f402580b9013e16043c7800900a6052c1b484af017610bc400834121363f0458686bb066e0e8c8a6414b817a012c087878f0295053e1a0887307862c820a5c46901720e240578097013e00ac05988870c1e096c12a9049230a465c38d814a8013027c3c78469009602e41c480af012e00ac0598009021e038c24a88870c1e096c12a9185029708a425d4009813e002405c40bd813e0da410280b90b021e3c00480530176200484d8fc10d760cdc3378295013e16043c782050172025ca42842f06820c8486b83b08013160407180088173027c0a780b90b0202f408380b90296042404f814f0dd202cc1af858102ce04ac0df866f01fa06742694167813e053c05c83f702360f7c2fd83028297052c0a7c09f0166128405c814f021e081430781cf028e11147e08338829f027c05984a10b020fcc095814e800f17ec2c084b902ca001c41794cc8173041c05c8109013e16040a5842b0846059c1d583f282cf047c05c8109020e052c04f842b03f2108c05983dd006605fc25081470b824b9a0aac4a91001052e04f94ad26f102e60a580b9013e160413895712646170429d85fb000a103205cc107016603f40aa809f02ce02e41fe41678296027c3748345008a07720aac14b0bf60c0404f414b8856052c0a7c1070845052e04f85810166098c1d580fd07e6047e04f80b98a96001204fc02b013e0ecc0b383ff0006123c08f814b02aa122c22981ed029e082c2e080b9162e0d0c22e409f8afe00ac001848f0166047c0c380fd0056059c1ff818708ba000c247811f0916408c40080bd08a60d5c2a5809e817b0d5c307934125a208c422284c5017906361ab88b5115a1f747cd90aa830f00ac0b383ff0006123c08f848b030e114c07192ed0851061e0158003091e01349a0810f040a038c11884cf0851059e2bf802b02ce122c02e84b882cf00ac0018107091d052e01583b3008619dc032804b0052122c0b383ff046a052c084821d031a216c1088186831b00ac24583ff046a0ecc33b927908ba038c83b8428830f216c42e884510564b2ca0b416780560ecc14b80430cee0194307815525a2475422283cd29960cea0aac02b07660a5c30780650b720554968844505964c420aac5b900560ecc014848b00ca185422981ed029e082c05c815d0cee481c22e87850dca0d0c2ec8b1c829f00ac27241158dfe10ea030c8b5116621f47e781670d7500160a383690b0206c4032802921363f044578115000a11f423d842d248647cc441828b0cea19c42fb870f112214fc1ef80e300ba108c374919d26f24a6484384c300c10456307913325a1001603283691f82457c00283bd009a10c4244909b0c1e185419b8339052a11140a7810904160d140e781cd0226045412d82d91322498c26689a6829f1e3c0cd915d0d7610ac372866f24c10016032909b06d23f048af807b03da0554084878f03361aec19b866f000a002c14a818703220f340c685c1029d06460f69480831b013416b82d506820c9c1ee418783da3f041b484a50b8251ec0a7832d07ad0616019817f0fea2e420aac065166e082c23481ed06d23f048af88af00f6183c30a8337067200140058295053611140e781cd0026044c08a825b02aa0d144c885c1032105561d092430b8247cc29f812f02aa0f5c8188949160d053e019817f25cd027e4578fc100f607b42e0804123e64b9c3378177013e0f34971812e82970a5c224943f2885051e40092fe825708d48be8346824345f408d410b80a614fc9a1406580ca20040854065800604841dd80650082170401480b3115e1484293853b0cde14fc23c832728f603ea090c0650b82042c40088af2621042e001802b25fe123a032c003086a019401492a880cb00a45fb802b169201942a5832d2a6502fe087820724fa11ca014c02b000600a4083848f021611d45c3843500ba048406580d508f202fc7df4121820e00a4001810b08ea2e1c21a80410922123413180ed08f214fc92188ad047222da085c029020e01740158003091e16041b4917d2411041e08580e7019600a408f80b3020e0fcc5c381ff0fb610ac5ea8445248622d43ee84a10671041e08f810b0052039c0658581020e10ac5ea80c4820f042c01480e701960f740d8812117aa080c08381088243047c085802901ce032c1ee80530b020f6c09083f30bf622144318bd51f9504861ed8b87083610ac080803e823f) (ReplayFast.packedGroup 6 0x16042a5944f05ba17a200fc0bb004a000c21a804100a616e40758527115a3eac1908025000600241c880af00a6160437f81110cf636543c9801e82231bfc00189b726de1a04096847881d70c840018435008219bc37f89b728f64dbc340853b08f2473ca2440bb804a000c02983bb0176033e2dc84ac8177009400183bb0006009402984350cee02ec16d810881770094001806508ee002405d8639041e11d411a80ce817702ec0294065804a000c004805d00a6019408480eb0dca145408a9241048e0d5423a40eb8006009402980ed08f214fc1b4825307760c8401b91d125b22b52032d0df00110096012800880a70024015800300a63a04001802b091e00962b6802480a70024015805308ba4484301858301ca03a477d8e2900ca3d02029c009005603ac890845301ce038c245816f085100260158005000600242138f6b01d63a32004c0050006014c73f8003000a0da40888dd908aa16042a2870100123e32088c005000603c422a40539ec20444029800508b60424089853f00ba00141b4835525fe0fec40088030c1e3f043f583392a5a111496884428227001400184e8822300140898110823f0d54084411381d6001408f4053800a014c08980eb023f03a479f411380a60014088c45b01ce105a01fc105007d014e002800300a601b407284e908b5014e00281110226082c2c0800500a6047c22d834306d2051c2578f8d115e0f3c40187eb0a7e00dc00295172a5a110a08fc20b000a15bc07594630979044e002811307f603ac7904113800a044c08f8111068a0134002805305c6200440187eb025600dc26e807b020a0754094412b80f6014c1a2804d000a15bc07589c508a23be40e98105006604a69948184823f00141e780eb1ea5044e00284bf0223389c07583ee820f2ad417580ff8b721e140ae40cf8056000c94f848e819306bca0380bf880e54c205ec6fd0f9902ee3c294848173107420581af04f902460aa858106d22e147c6885d07f2128c4158436810f05d407d4009900622f402e857f0a7e14d455486810bae00dc4008803115e1fac93f807502ee0022032c53f061500262f582fd0b72065c35240078dfa1aa2002c0071ec20012003c005000e03bc01580030012323c7388c930b06017407881bd06be1ba437e905f0aaa45fca2d88010f46426c32287c526f2095c2ee8e6b1cce0d748674009800e00ac002800301660024032857f00ba02e472b81ed168a399404d80238b82010407785470c2a1bf413d866f012247cc0bb8087011e22cc01195311026455c07f40b9800e00142c1802b000632ec65b80ef0a8e02cc37e8199010613cc3db8d2b00c20a1c47b87cc80cb00240328007008e068c00280ef0a8e00ac05986fd236e09f483085d10b0606645af8555010642c418d807f076e033c3db8d2b0c961f3412d88f681070c9c0414065800e00142c185810012000c0328c871c9e32141af86e900ba45fc180812b28b6200440385f51c921e8c84d892d090a192c12b86cd04b639343408323004501960038005001203bc2a3802b0c2a02cc02085c103da01948f988b310261bf413d9061012205dc043808f025251bca98810101fd01960038009000a03bc2a3802b0c2a02cc337827a80130024003406184b6465202cc32700471bf4a37400780b2000c0158007004600142a28389015e1c04ac390ef022a160c2aa80ad0c2e19bc30a80b300ca395c8f988b510fa027a003c00700460e24057802b000a1854059858100b2027c030891a80b3008c00287010a8a561c8778389015e04542c18555015a3de435486170cce4184079802b0166098414386472a621ec42ee813d080e0be417981c90e5601640d740ad8bbe2084520409f822a1c042a2958721de15542c180f3090a185c3378065012206bc21f84d48123193413591b680cb1c042a2958721de04542c18555090a3de435486170cce4184079810f0192013c8e590b10f8a1f3c6dd850d0276463c99a919480c3045438085452b0e43bc2aa858300a63e6c7d591bd0462191c52085d71ef2111a003c00300460e24057802b000a376c61e85810a8a03cc3808dcf0b06561c2aa80071b9a121408a80611ef2185c354866f0d021aec48d8fab00ba46ac43640618f0a1e3c3e7850d1ba900a64ac88de804702cc01480f4801303c4002c065020e027c0118009000a046c08281e10bf602e42c080410b82059443f83f5102e22b41e9812f022247ca011c09f000e0014004802325da0fe2011c0e3017100260028009013e10b4003840c800b047c01181090f1e027c00480b900c210e41b48005290a00dc0a3853b077a3f0440f804d06820242030c0610046042404f80050a7602ec97986150b8202b205dc09f06d202e40268341028e1e3c84d8fc10d76024619b866f057d0186004842d0046042423e847b0f1e17040fc809f000a018429d92428047002410580b901c60d0c307809103960734009845701621544878809f000a14ec0898389015e008c21c81471f9a00dc45783bd0a460c749a6409184aa096c00480b901c60d0c1c480af013e02442e08431087200140298037028e14ec25788af077a148c026866f278a0ae420f4091801202e40718023013e10e40028037028e14ec5964023813e001429d93048013002408480bb017a025c02580b901c608741a180b10aaa))) (q (q (ReplayFast.packedGroup 6 0x53a42868351066e0ce40058295053611143b782cf09620f341078127025e10140bc81810e72113c405956880cb000c071836f00be36bc1c7405f80061f7443e8005070e0c7c02f8109067e06a4978405f800621f402f83850f1e457435d80030dca00141c3831f185d017e00187dd00ca1014002838700b20c7c071836f08ce0e0c04884150826180c02f8ca702121124015833928960d441188fe30f6e13841b88feb21b1024600187dd00ca1014002838700be000c048822102121f74032840510fa00141c38059063e038c1b7805508ce11fc1bd838301363fa4224802b0676512c005829b053a08cc11b81c50bfa17fc05080b521ee10841f0864127da1c3c337878d0d7502d60018005070e038c1b7805504c604cc059c05d252d028652b826f075e293204dc003021210140248467070604e4a9190f7036600b2048c0030fba01942028005070e016418f80e306de015402f8ca702123fa4224802b1622512c5a0826f075e2cfa02fc003063e119c1c1829505420cec02f84ca80cb000c00283870092119c1c1809b0c120824969810f0341016600180e306de0154233838303d2075c0f781f1071e101408483850c120cfc0b6400580b21f7400240598006038c1b787fb194100160018fc310fa038c1b786770076001403280590211019600180e306de19dc6d7838f00aa07c4acd81a3007602943f98f99008e16e4032953d080a1434148800300aa038c1b781f108ce0e0c080810d036a069c9c1831707461114118828c800b000c071836f00763f0c43e867700b2000c071836f00760e240368fc310fa19dc14b85a9066e0cec35d82b5084a0b7c3b7873b000a0c3a032c00301c60dbc02ec53b25bd016614b866480ab000c076838a80a7000c1bc800d092e014c25b83df044a0152029c0032a860de201fc259232900ae416882b0fba1fe40a0833a804b000c2e0838e80130024012802b00063b1c06c845a8057000c01280d701e20e12012c00307de002471380df1bd5002600480251f5a0364012c00306b21afc1c48381070a00ac02486e90a9203940778e451d6a00f405082e50ff61fdc012887d0fba06548d38ecd1f523ecc1e683e50dfa002c74d8c1b03d2422a015c003007e0e14072802a807f03641e7835922be1f743fd8ca1019a1152015c0030dd23afc7228ca10ff621f4a85402580060e1427680ef1d6900260018deb07de034c6ec86e90012055c70f4009a35e1fec43e93871f521cdc3ee90b5054a0d641728fb326b20e5ca3c829b0ede11bc18680059fba2132001c0051ec2000a002c009004a00ac0028427007e0fbc01b91e1100622f43f58801115e1d04554853f262900fe01280090056001401f84270b021ba41af805d22fe516c40088070f46426c496928d0d024e443f684e305fa1f248598bfe807f0394001c0090056009400280031d1a0d7c2c0803f22fe201c496928d0d02200484d845504ae016473b403f804a001400184550b0600ac74680091bb214fc1274025804a00241c480b31046021a012c025007e014c084800900ba0d7c374858127220aac454891b08de1ae2029c009007e1ba42b88223231243748bf403f801200ac01f8053021251dc16683b280a70024032802b01d200fc890932d00a63bcca3b8f0080cb15c4072803f0056086c11194772a6e462407f8e2080a700fc004802b265a05bc0db8f38807f00ac411803f085201742bf8009071207ec2638053041a0a3c1ff40538056208c01f842900ba15fc890845300120e240fd84c703d613b423886030ae2462431b87850b72014c1d9828f016a0ffc372836080a716fc988403fa24200ac2298041001215fc29f816f09164d4c2dc818d0a41007e2a280068013002400f85712ae6019404883db0012007c029803f07e6033c55a403f80ca02441ed801f00124484215805d007e014a048c01f00124484032842b28ee042404881f503d602ec1f9823500a602cc2509467031502ee00f8009224201942158091008251dc08481f503d6180c02980b3041a2ad417585b90942461497f801b100246640bb92e68123007c004912100ca10ac02e805307ba00cc04883f3156a16e45ea8b2d028d0246004801f28ee04241aa805280cb1bfc00f80090ae2180c1738ad300ba448402985810056038c05d806507be10e40208091009a0d04190928707f23a0c8cf829510020b3c16988af07e219bc08e85228123007c00491210872180c569810900a60f5c08380908177039c00f406580a6019405d84bf07a502ee0048603003e2b4c084805d00a601341a09287094d019600f80090c062b4c084805d2242014c05d804d06824a1c03283550819019600f8009009a4a1c084912100a61604032853f06d2074205dc01f0012180c56981092242014c05d80d500ca0ff429f844c81ab12fc1de40bb803e002489080bb020e0ef205dc009003e2ad42dc803728c901960ef810502fe0b8c032880100f61eb45c8846b086d019611a880505c500962c1857120bd007e00f800301aa160ca018008803f014c0048003004a01740328477003e046425580bb25220cb494784750442047a05dc00308ee16040028479006e14fc83b91bd07d6549a00fc0250006019423b80530b0210d402080bb0642007c37f80eb08f214fc08587e90fce22bc7d585230cde0442075c32100ba) (ReplayFast.packedGroup 6 0x2d49218523027219bc03080468177004c06680370a7e022c2be8073023a00942fd917d0fde22ec45694490dfa0e7204ac013019a15f4039811d0086009407780c100ae03cc05d853f006e025408685fb018a1fbc7168139115a03b497b881a812b00942c18013019a15f4039811d170e4ddc09c85d70b8248c2009c0130049022e2a2802480271514009407390460092032c6670391010e0658131012a009407880c10a7e015c070838900ca010c09d86771f96022c45688b7060a0bfc3f8807302fa04f2070c095004a038407880c081c3009403285450a7e015c33b8fcb011622b417e8fab28921a0400340cb812a03cc012409580ca02ec04a932d0181025606580bb00ca0254a8780cc812b00942a2801d016a1bcc24092b9002206641944013812a04c401290750aae155437b85851b16047400e87b300221b6c1ea80e1018203c43e6850901da07cc00940e1804a41d42aa91b10f660dc40b98557003a02d4036808101e9025601290750dee052a023c2d90e49004e2b7801d026202d405d80f50b3e16742b685550aa203b43c78013045e08ac023810f00c20384a7d823104aa252404a887d26f20334023859f0b3a155c2ac8c3705e2428c0a7409589da20fc45f88ff04f205dc04a8051236e4e9400385b90bae1a04317854d0a71038622281c705f60a1c895892126f21ecc06640138ade04c405d80ed01ea167c2ce856d00262054416883f11fe038422282fb225624849bc80b701990386076813102ca0a1c07087b3021a03342fd82a70732055c09c4165826213b43c7823104f205dc8db93a5033216e4321815d017a01941b29334802715bc07681310176007405a80f50b3e155c2aa855110fa226c9bc82fb019a11148d887b300220dc436d83d502e64124197801300364a520b1cb5b16b21e1435990c904922c640dc89b313ee2cea0afcbd10f9d055e2dc93fe816f167c2ab80b6829f0cbc6b0414b8aaa0a2203dc5e31e4901de00280ab0072053c0a5805f015601dc0f581d502120d9c07f40778296017c03d82a5000a00e4055817f00ee0834304815702120c540ec83d128ea06bc21f8441167213b400b82e70dfe2ad42f390b082af083403d8005007203f41a181558a7e3f3203bc14b00be03fc055807b00ee042433b8041000a00e4a9b85b91606428203bc105000a00e40bf804107b2204c459853f00ae148c5ce82a900ed01ee0438005007202ac0bf804102ae16e40af947702aa042407f836d020a4b343c2853f00ae1d043f4807b112a22bc3e98b91052a449c1e6804d008213b400b834124ca0b5a0afc025000a1f6401c4157810e001401c814f0082001401c815501fe428440988b3230d05560268005250e0d0407e414f8fb200920a5c14b029e02aa0a5c14b00a70014029414f9f5a003421c853f25be55d421a414b9f5a014e97680528017002c02941498a7e3d6417a80aa828f45742fd886082831f3c3c2805a8007000c0b1413d8006099a09dc003190104e60018e368263000c71d412f800637b2095c00308cd04a60018242824f000c763411f8006379208ec0031c8904660018cbe822b000c748411380063a52088c003198504360018e388217000c755410780063a8a080c0031bbd03fe001840481db000c72040eb800637aa071c0031bcd03560018c42819f000c6f040cd8006391a060c0031b9102ee0018e3e816b000c64140b380063a72055c003071d02860018ec88137000c76a409180060e32047c003071502360018ddc810f000c1c34065800638f202fc003070901660018c3e80ab000c6764049800633aa022c003070500e60018378804b000c1b7401d800631fa00bc00306c5002e7d68005800600141b184670706002c1b78045003a005c012838500720cac1a2838f188a0e3437492070cde023201cc003003a152c1c3803906320e3201cc0030cee00141ca8362804b000c00b800b06de025c002836308ce0e0c2b8947703120e1ca87838c802f000c0028363004a0e14233838300160dbc04b857103120e343748109002e0e2c25080390f0a0bac43384048073000c00283630dd2005c1c584ed22a100960018005021200742a58467070600e41c78025009217cc0bb8311070e015402c838c80ab152c9e486f10f6616241844049800600e4012838f000a042430a801d0a9601540bb8059071a3044024405980060d8c37484a1008212ca02ac0030072001400b838b021218541b1801d0a964e942d88049031e0e32024d219279100e60018005002e0e2c08481f30c2a0d8c276800b06de152c0d18dbb031e0e340558282803b000c00e838d08ce0e0c0cc80c122290076001800506c60c9c1c382710b72152c04785f28017001404e8086800b000c002838700161fec02c80e301460dba005c003000a0e1c18f80e306de002c3378f4525bd002e001805f071e038c1b78005070e01644e0887d0d7601940058109070a015485387f9107a1f741318039004e0a5400e823d06761014222846f08023d3c1188279000600141c380e306de01541318177016500e6001805f071e038c1b78005070e01644e0887d0d76019400587850dca00e41d786e5258500e6024831f1a6a0b3c3a590330f9d002e001838500aa038c1b7805f071e429c3fb91a70f0a1b9401c87dd000a0e1c02c8049063e11fc1bd8469067e)) (q (ReplayFast.packedGroup 6 0x15542ab8371236205cc040404181be002a01cc0350026000c01581ed1b9600d40e981db10de373201ac00b01a63d84018c0050071000e0308035000603a40094003800601f4030803501de047c29f800300fa018403b80350062041c0f2924d215a50ec089403180ee01f40308003006a2e1c04581130026170402091f90fee218c0779187023d000e030808b002600c40018b87006a01dc03094af01de02cc3b1812e800700f401a807700c21ba491080ef0dfa000c92681f7217a1e1424d853f01c5000e0d880610006143c02d4031806a0184018806b01de0402035c061006a022c0358153021501ae03080770116004c87987fb10fa01ac9c3403180fe018401a807301d2004c87987f710c600c4887941880ff018403b85fb006a03a400981e5007a02943f9821300fd01ce03b85fb00c2098c0418089020a022c00990f317e2254c3fb84c3234e3f440fe80730c16117a045c0e9006902260308083006a03a400990f30fe600d4074806100ee17ec0a987ef0165020e01a8061010603bc0464083808200d4077807703c217ec03080e9002602943f9807f82a61fbc097407d81e600d6030803502ea0184044803581ce01840008091113a01840008091295e03fc3d9858900ee04240f3955d0f1e112401a86e50f9a138c136925721b501de030807d00fe004c041807680ff01fc03080830f6a005a041c82300f901fe03e882300c2085404e838901f101f6041806100be2d7c030807f024e01f404d87b300be160c04180550092155c092837080ff018403f80898f6a004a03ec06100fe004c00480830dd243cc3fd87f310fa3eac35b866f00fa14fc05390f92891020e03086fd00bd01fe7b0805e80fb151402f407780c2011400082bd012101ce0ac812880d71fdc43187f3006215f48c8918680c7058420f406181ba036c006401581f6005407b404d8dfa002a021c00b0086373406981008087002c080804301be380a021c04d00863822026c04d001604042c38780809b1514005404382f645e43fd90b5007a002c08085870a8a417c37e8043009a19bc35582fd0736138c02dc5a70f9d013600581010b0e417c02186fd04c605ec8bc87fb10fa0e2457c8fa911e21af430e8e0b1c0a1e14311815f02c5010e00586fd02021ba4705803b8aae0132015c02b1c2e0f7c06780df01a6383c6e780431c2a00f437490cb0f0a1bf4030402b8056033c1ef858723bd00ae1ef80cf01a6373c015805b20c900ae6e7802b1c1a551c3fd803b07be033caa480df1c1d00ae0318e1107be033c01580d31b9d00ae08d844903c600f401580a50ff61f74275948322ca3852031cc5718a63112030c56d0c062474ac3405b88da0f7a021c3df0086383c381806125bd010e067806300b6028c3f9878f1c221ba41ef87ef0dfa010a031c1d300c621bc11f406187be14ec96e8e15019e00f406f8e0f0dd246bc86592210fe638443f780438f0a1864310815f16b1009e013829f2282107a00cc01916be006403b802f0a8a15bc2ac8043081e100c20883cb00c201cc00386a106620aec161806b018601f44cd8cb680fb006403b80610086103c201854500e6001c19886a10ab20f2c15d80510cde0bf401e8077005e010c8d78af90ff61fdc2dc887d0fd646dc7d4817700e231ea03bc389015d01ce393840f0d1a018600c856f0aae010c0a98481009b1ecc1e040438032160c20780f10a8e03642d18043016e54c2021c08900fe430201ac449028d00ce0048e34804b025c04c8012802b035c00240019ec200cc000912100bd00067b08025010e00d41908f61006600940438615006a0004084878f01ce023c0f98015040a024c07f4015868221cc2aa8b210212435456892d1064a03fa000cf61004a021c01a83410066011409583e5043a0c84978908d22e219f40d28193053e0a8400a841f0b9213ec39580010efa12d201ac6bf1ec200cc0128087002e00d40cf8043068a040c8468027257e0e0434d899a80873d840848033006a005c9bc891b0d962e1c07f40359ec2007407e40339ec20094043801d007202ac01a80170dd200cc0218109009a03fc03082170292023a030cf61015600cc00e8025010e00d400b86e90086042402680ff03c20d1435f838109422c32026c345009a011409593090416155407e82450402481c16c866f29b201f2021c0390a7e3e9a019cf61006a005c374801d007202ac0198025010e1afc02f857128ee011c10c83810942010c55a82eb0b721e1429f91388087042407f81df089209cc59240359ec200d402f801d007202ac07392ed011d00d67b08060804b3d8402180ab0cee009400b801d007200d4030805f0622528c08488b5068621f47e187dd0d6e0acc8af86e505fa0e9a030c57101ce011e03b808e80873d840128017003a00e40218109068608740aa40439ec2007401c912100be1e3c8bb891f108a05742dc891b0cee00d414b86cb056a485407f40258dd200747b081830071007607280048027009400e80c101e202540988073023a010c09c81ed003a030400980250dfa41840114043803a03040098043004a151c37e8082803b14fc01b80bb021a007445d88af008d007605d810d0c1e00942c184850026033429f808b0086007405a944929de1a042eb86450c8e137c16c8006808f183c0128583090a01cc08e8043003a) (ReplayFast.packedGroup 6 0x1c00580030012003c00e802b0aaa43bc0088013005a0004010801f004654c43338019080e00a467e8016800300742aa802d0012004c015800f000600040068333004e009401a801a8003002401d802b00024cb429f80050afa39e2006c0150019001e003800c80230044006401980323fca016c03f001900ae01e800c803f007c006402980320722013c02b243100968db800c80471c94006402180320b6200ed5730019003e37e800c801315140064005801a015c37e95730a8a00749b6812d0bae1a042f885e9003e1a840a1813f026e0514004800d00420b0c0078004803b003401b88bb118222bc3f8852300f201d200cc0190019006e05f8016802b00ac2a28019002a1c54177400f82ee00dc00d800f00a200c45b7935d280e0bf4337815100e216e409087e8802f01b40d740078046001a009c013015900562f986ab08821a842f4816b1f110046009905f0aaa00fc2a286fd00061ec43e280bd0f2a017401240018002002e006853f03810006005800d1ec2015c29f8037000201d417e874102ee005400b802b005a004445680288023004401385fb001a00bc05787ef003a1bdc62282fd001a15140b491b680230bf400682071a7a05342a286fd2161002e0068f6100ae14fc01b800100ea0bf400a8017004200ac014800b006600b445a88ad0fba3e6401c84eb004d00060068f61002a005c015802d0072009c2fd800d0fce3d8400887ef20be1bf4000801c8073003400880388057208c0064015801a008401d8015001a00440159403005900ae006801500221f64a01802a80773d840064015800600343b192ed1ec20052000c03b000100fe0308000807b01640004039807e0002004c009010900d60048d0880670024132400d800200240064005800a0aea018c067000100be0048c9e805b002473f402b80123cfa013c0091cb90096004851680470364000402181ba000200ec0091d01005e0048e4e802b002473440138b160002008c5870001002e0048e7f04ca07cc73440098022000406f86ff00160e2405783910006004c0d580010006004c1bb8477001211d422a81db07921ecc88582310f9a042411583af0041004e0d680008013000400480030016522c0d680118002035c012400b81a20002004c0df0001001604c80018002001400493ff0b72068c2a2827d0dfa03c407780150026006457c866f04a2066411384f309a24b52000c015000a006400085850de6002c2ab939d000606ec07a400b80024ae400240098056002c00b80550092001403680110011005e00286fd000a00ac2a4801d004e005c2c1800b01e2168c2ac90ef00320044011401d803a00ae0028001000600642a28481017206ea013c015002600142a28003022a0464088800b013a07c4013811322f21fec43e80f5002202cc975827a8023160c82f86fd0a8a00448c68c112a764a941c94027800a03c40124017800a07dc0728012802b3d84002400b90460016018800b00be000c04780050156011c2b887d90025001600280030029001600280010016017c022821e801700140008031002e004c001808f26721fec01380870de21f748af8351001601140958c370d5a30d2013c00500160004022812b1889005e001800501fa0014000800b002e0114095806e802f002c00b80ab004e1554005800500020dfc27e9114804f012c10e8005024602c200bc053011d002e0058003011d002e00580050002011409581ba801700c4002800104c61854022812b002e1bc43d9918d222a304408b932d25da021c055802709ae056c005857305b243541d64027800a00042c482f68017135c1a540098012026a000c001000603d4000802500250006000800b00263d84048400b80160284012c2af000d002e04e8389000603d2003c035000e002c01288231bb1009601a8041000e374c61c8c3d00260094001800b0b0600e401e802f0066376c2a286fd20be46dc2aa802b00c203249538069004e543c6e84027a36e069437e854516fe17a42ee80030cfa19ec01382d9009e1cac01682ed02661ec41208135015202f2019c035000e004c019800a807b00d402080071ba6004c00586e91bb600ce2a28058805f001c01a8013001600bc6ed80590bc248e40638942805f001c01a800b009a16e400980411ba630e461e858304e237440178dcd0c1e12145368f2500f601843d885e105b21aa40328724805f00d400385b90082374c026857d007217ec8be937b12521e1429587c480570974520400780161514001802b0016160c02080350dfa1e042d1803d01ea155401d90ef235e00cc3fd87f30fee24b47d5886300c600bc7148061015a15f492c804304b229b479280070f46175c340805a80c7000c015800b235e1fe441e87fb10fa160c3c08035008203d437e85a3007600cc0f8806315f216e48db817704fe1aea031c0030056002c2c186fd0b4615540568035008203d403080190f0200ec01981f121de19bc33b872506260b6402e81411c41016637b805880c3160c12f87b70c950176203843d2a61001e35080070cde018c293844129d5016e2be853926b61b4202cc03b20e9010602080350026016c09791af0ff621f4001802b00164b7c29d870125ba03ac02c857d24b2027c021405b8016160c01a80410026016c02e93f480b701043d9805901aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47014 : (runProg 6 (evenMask 217) (s47014,get4 s47014 0) p47014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h35 h38 h47 h52 h54 h72 h85 h98 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s47014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z700,(R Z4314 u22 22),Z700,Z700⟩,⟨(R u27 Z1377 27),(R Z5471 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2299 u47 47),Z6765,(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩,⟨⟨(R u72 Z174 72),Z3575,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z805 72),(R Z4580 u124 124),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1524 u22 22),Z6031,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2594,Z6980,Z2594,Z2594⟩⟩,⟨⟨Z406,Z3749,Z406,Z406⟩,⟨Z995,Z5077,Z995,Z995⟩,⟨(R u128 Z1641 128),Z6189,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2904 116),Z7246,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z577,(R Z4096 u112 112),Z577,Z577⟩,⟨(R Z1197 u85 85),Z5235,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1974 37),Z6450,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z716,Z4372,Z716,Z716⟩,⟨Z1394,(R Z5591 u112 112),Z1394,Z1394⟩,⟨Z2339,Z6804,Z2339,Z2339⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3614,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u65 Z866 65),(R Z4656 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1542,Z6057,Z1542,Z1542⟩,⟨(R (R u116 Z2694 116) u124 124),Z7054,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z472,Z3814,Z472,Z472⟩,⟨(R u116 Z1028 116),(R Z5100 u22 22),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6245,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u121 Z2940 121),Z7337,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,Z4142,Z605,Z605⟩,⟨Z1232,(R Z5333 u112 112),Z1232,Z1232⟩,⟨(R u72 Z2056 72),Z6502,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3475,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z748 u47 47),Z4446,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u91 Z1428 91),Z5959,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u111 Z2420 111),Z6890,(R u111 Z2420 111),(R u111 Z2420 111)⟩⟩,⟨⟨(R u72 Z331 72),Z3651,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z920,(R Z4710 u124 124),Z920,Z920⟩,⟨(R u27 Z1564 27),Z6103,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2811,Z7093,Z2811,Z2811⟩⟩,⟨⟨Z499,Z3841,Z499,Z499⟩,⟨Z1133,(R Z5131 u112 112),Z1133,Z1133⟩,⟨(R u35 Z1825 35),Z6301,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u57 Z2956 57),Z7432,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4182,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5371,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u34 Z2135 34),Z6624,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z771,(R Z4504 u124 124),Z771,Z771⟩,⟨(R Z1495 u85 85),Z5985,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2497 57),Z6924,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u72 Z390 72),Z3712,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u27 Z945 27),(R Z4955 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1603,Z6128,Z1603,Z1603⟩,⟨Z2857,Z7186,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z529 27),Z3880,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u21 Z1160 21),(R Z5180 u124 124),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1898 101),Z6356,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7635,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z678,Z4248,Z678,Z678⟩,⟨Z1347,(R Z5441 u22 22),Z1347,Z1347⟩,⟨(R u108 Z2251 108),Z6733,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z704,(R Z4324 u22 22),Z704,Z704⟩,⟨(R u91 Z1381 91),(R (R Z5490 u22 22) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6773,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R u72 Z179 72),Z3589,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z811 72),Z4600,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1528,Z6038,Z1528,Z1528⟩,⟨(R u116 Z2621 116),Z7010,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3762,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1011 u52 52),Z5086,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1645 128),Z6201,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u57 Z2923 57),Z7293,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4112 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1201,(R Z5313 u22 22),Z1201,Z1201⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6462,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u54 Z3167 54)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z720,Z4388,Z720,Z720⟩,⟨(R u27 Z1398 27),(R Z5689 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,Z6827,Z2348,Z2348⟩⟩,⟨⟨(R u72 Z287 72),Z3619,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z887,Z4674,Z887,Z887⟩,⟨Z1546,Z6069,Z1546,Z1546⟩,⟨(R (R u116 Z2698 116) u124 124),Z7062,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z481,Z3820,Z481,Z481⟩,⟨Z1032,Z5106,Z1032,Z1032⟩,⟨(R u35 Z1771 35),Z6250,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u121 Z2944 121),Z7351,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4152,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u72 Z1237 72),Z5341,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u57 Z2074 57),Z6510,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z753,(R Z4460 u124 124),Z753,Z753⟩,⟨(R u21 Z1455 21),Z5963,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u111 Z2431 111) u112 112),Z6901,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨(R u72 Z336 72),Z3666,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z927,(R Z4728 u124 124),Z927,Z927⟩,⟨(R u27 Z1571 27),Z6108,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,Z7116,Z2824,Z2824⟩⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,⟨(R (R Z1144 u85 85) u118 118),Z5144,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u116 Z1863 116),Z6305,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2980 121),Z7462,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z665,Z4200,Z665,Z665⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5415 u124 124),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),Z6713,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z781,Z4520,Z781,Z781⟩,⟨Z1500,Z5997,Z1500,Z1500⟩,⟨(R u121 Z2523 121),Z6934,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 Z394 72),Z3718,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u91 Z964 91),Z4991,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1617,Z6140,Z1617,Z1617⟩,⟨(R u54 Z2863 54),Z7196,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R u91 Z544 91),Z3884,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1164 21),Z5189,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1903 101),Z6369,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z3105,Z7665,Z3105,Z3105⟩⟩,⟨⟨Z682,Z4260,Z682,Z682⟩,⟨Z1352,(R Z5445 u22 22),Z1352,Z1352⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6740,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z708,(R (R Z4344 u22 22) u112 112),Z708,Z708⟩,⟨(R u91 Z1385 91),(R (R Z5503 u22 22) u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z6782,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u72 Z185 72),Z3596,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u72 Z820 72),Z4616,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1534,Z6043,Z1534,Z1534⟩,⟨(R u116 Z2676 116),Z7038,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3784,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1016,(R Z5090 u22 22),Z1016,Z1016⟩,⟨(R u128 Z1650 128),Z6209,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u121 Z2930 121),Z7301,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z593,Z4124,Z593,Z593⟩,⟨Z1219,(R (R Z5320 u22 22) u112 112),Z1219,Z1219⟩,⟨Z2028,Z6470,Z2028,Z2028⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z724,Z4408,Z724,Z724⟩,⟨(R u27 Z1402 27),(R Z5770 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2355 u38 38),Z6857,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z298,Z3635,Z298,Z298⟩,⟨(R Z905 u22 22),(R Z4682 u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1550,Z6078,Z1550,Z1550⟩,⟨(R (R Z2748 u85 85) u118 118),Z7071,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z485,Z3828,Z485,Z485⟩,⟨Z1036,(R Z5112 u124 124),Z1036,Z1036⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6264,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u57 Z2948 57),Z7399,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,(R Z4164 u112 112),Z618,Z618⟩,⟨(R u72 Z1243 72),Z5351,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u121 Z2093 121),Z6526,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R u111 Z3240 111) 128)⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨(R u111 Z760 111),Z4476,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u21 Z1462 21),Z5969,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2450,Z6906,Z2450,Z2450⟩⟩,⟨⟨(R u72 Z382 72),Z3690,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z931,Z4908,Z931,Z931⟩,⟨(R u91 Z1585 91),Z6112,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2832 u53 53),Z7146,(R Z2832 u53 53),(R Z2832 u53 53)⟩⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,⟨Z1148,(R Z5162 u124 124),Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z6318,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2999,Z7504,Z2999,Z2999⟩⟩,⟨⟨Z670,Z4216,Z670,Z670⟩,⟨Z1324,(R Z5421 u22 22),Z1324,Z1324⟩,⟨(R u108 Z2159 108),Z6717,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3317⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3563,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z789,Z4536,Z789,Z789⟩,⟨Z1506,Z6005,Z1506,Z1506⟩,⟨(R u54 (R u34 Z2547 34) 54),Z6944,(R u54 (R u34 Z2547 34) 54),(R u54 (R u34 Z2547 34) 54)⟩⟩,⟨⟨(R u72 Z398 72),Z3724,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u91 Z973 91),Z5062,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1628 u64 64),Z6162,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7209,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4056,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1180,Z5195,Z1180,Z1180⟩,⟨(R u101 Z1940 101),Z6377,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z3117 57),Z7721,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z686,Z4276,Z686,Z686⟩,⟨Z1356,(R Z5452 u22 22),Z1356,Z1356⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6749,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z712,(R Z4356 u22 22),Z712,Z712⟩,⟨(R u91 Z1390 91),Z5538,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,Z6794,Z2332,Z2332⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3602,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u1 Z840 1),(R Z4640 u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1538,Z6053,Z1538,Z1538⟩,⟨(R u116 Z2685 116),Z7045,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,⟨(R u116 Z1022 116),(R (R Z5095 u22 22) u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6233,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2934 121),Z7314,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4132 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5326 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6486,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3469,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z729,Z4428,Z729,Z729⟩,⟨(R u91 Z1422 91),Z5954,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2378 u112 112),Z6885,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3642,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z911,Z4690,Z911,Z911⟩,⟨(R u27 Z1554 27),Z6095,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z7083,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z491,Z3835,Z491,Z491⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5116,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6293,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u57 Z2952 57),Z7409,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z631,Z4172,Z631,Z631⟩,⟨Z1249,Z5361,Z1249,Z1249⟩,⟨Z2117,Z6608,Z2117,Z2117⟩,(R u111 Z3251 111)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3519,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u111 Z765 111),(R Z4488 u112 112),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1477,Z5974,Z1477,Z1477⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6917,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z386 72),Z3697,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z935,Z4917,Z935,Z935⟩,⟨(R u91 Z1592 91),Z6122,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2850,Z7176,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),Z3874,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1152 21),(R Z5174 u112 112),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1893 101),Z6341,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7516,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z674,Z4232,Z674,Z674⟩,⟨Z1331,(R (R Z5436 u22 22) u112 112),Z1331,Z1331⟩,⟨(R u35 Z2185 35),Z6725,(R u35 Z2185 35),(R u35 Z2185 35)⟩,Z3323⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3569,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z798 u8 8),Z4556,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1513,Z6021,Z1513,Z1513⟩,⟨(R u34 Z2561 34),Z6957,(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨(R u72 Z402 72),Z3743,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u91 Z982 91),(R Z5070 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1632 u64 64),Z6185,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u128 Z2894 128),Z7232,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z566,Z4076,Z566,Z566⟩,⟨Z1193,(R Z5211 u22 22),Z1193,Z1193⟩,⟨(R u37 Z1961 37),Z6393,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z690,Z4292,Z690,Z690⟩,⟨(R u27 Z1365 27),(R Z5460 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2284 37),Z6756,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z701,(R Z4316 u22 22),Z701,Z701⟩,⟨(R u91 Z1378 91),(R (R Z5474 u22 22) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6767,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨Z175,Z3577,Z175,Z175⟩,⟨Z806,Z4584,Z806,Z806⟩,⟨(R Z1525 u22 22),Z6032,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u35 Z2606 35),Z6984,(R u35 Z2606 35),(R u35 Z2606 35)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1001,Z5079,Z1001,Z1001⟩,⟨(R u128 Z1642 128),Z6190,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u128 Z2905 128),Z7266,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z579,Z4098,Z579,Z579⟩,⟨(R Z1198 u85 85),Z5264,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6451,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z717,Z4376,Z717,Z717⟩,⟨(R u27 Z1395 27),(R Z5601 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,Z6818,Z2341,Z2341⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3615,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u65 Z872 65),(R (R Z4664 u112 112) u124 124),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1543,Z6058,Z1543,Z1543⟩,⟨(R (R u116 Z2695 116) u124 124),Z7056,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z475,Z3816,Z475,Z475⟩,⟨Z1029,(R Z5101 u22 22),Z1029,Z1029⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6246,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u121 Z2941 121),Z7341,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4144,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u72 Z1233 72),(R Z5337 u124 124),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2058 u112 112),Z6503,(R Z2058 u112 112),(R Z2058 u112 112)⟩,Z3211⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3489,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z749 u47 47),Z4448,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R Z1446 u124 124),Z5960,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u111 Z2427 111),Z6893,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨(R u72 Z332 72),Z3661,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z922,(R Z4712 u124 124),Z922,Z922⟩,⟨(R u27 Z1565 27),Z6104,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2813,Z7107,Z2813,Z2813⟩⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,⟨Z1135,(R Z5135 u124 124),Z1135,Z1135⟩,⟨(R u34 Z1831 34),Z6302,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u121 Z2977 121),Z7436,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4184,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5372,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 Z2137 34),Z6665,(R u34 Z2137 34),(R u34 Z2137 34)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z777,Z4508,Z777,Z777⟩,⟨Z1496,Z5986,Z1496,Z1496⟩,⟨(R u57 Z2503 57),Z6926,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u72 Z391 72),Z3713,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u27 Z947 27),(R Z4960 u22 22),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1606,Z6137,Z1606,Z1606⟩,⟨Z2858,Z7190,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z531 27),Z3881,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1161 21),(R Z5184 u124 124),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1899 101),Z6357,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7637,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z679,Z4252,Z679,Z679⟩,⟨Z1348,(R Z5442 u22 22),Z1348,Z1348⟩,⟨(R u108 Z2253 108),Z6734,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z705,(R Z4328 u22 22),Z705,Z705⟩,⟨(R u91 Z1382 91),(R (R Z5492 u22 22) u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6777,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨(R u72 Z180 72),Z3591,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u72 Z814 72),Z4604,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1529,Z6040,Z1529,Z1529⟩,⟨(R u116 Z2627 116),Z7014,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z429,Z3763,Z429,Z429⟩,⟨(R Z1012 u52 52),Z5087,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1646,Z6202,Z1646,Z1646⟩,⟨(R u57 Z2924 57),Z7295,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4116,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1206,(R Z5314 u22 22),Z1206,Z1206⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6463,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u54 Z3175 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z721,(R Z4396 u112 112),Z721,Z721⟩,⟨(R u27 Z1399 27),(R (R Z5690 u112 112) u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),Z6831,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u72 Z288 72),Z3620,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z892,Z4676,Z892,Z892⟩,⟨Z1547,Z6070,Z1547,Z1547⟩,⟨(R (R u116 Z2699 116) u124 124),Z7066,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z482,Z3823,Z482,Z482⟩,⟨(R u116 Z1033 116),(R Z5108 u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u35 Z1772 35),Z6261,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u121 Z2945 121),Z7371,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4154,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1238,(R Z5345 u112 112),Z1238,Z1238⟩,⟨(R u57 Z2076 57),Z6511,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u111 Z754 111),Z4464,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u21 Z1456 21),Z5964,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R u111 Z2432 111) u112 112),Z6902,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨Z352,Z3668,Z352,Z352⟩,⟨Z928,Z4732,Z928,Z928⟩,⟨(R u27 Z1572 27),Z6109,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2827 u53 53),Z7120,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5158 u112 112),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6306,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2981 121),Z7466,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z666,Z4204,Z666,Z666⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5416 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2150,Z6714,Z2150,Z2150⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3547,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z783,(R Z4528 u112 112),Z783,Z783⟩,⟨Z1501,Z5998,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z6935,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z395 72),Z3719,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z967 91),(R Z5014 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,Z6146,Z1618,Z1618⟩,⟨Z2869,Z7200,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z548 91),Z3885,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1167,(R Z5190 u124 124),Z1167,Z1167⟩,⟨(R u101 Z1904 101),Z6370,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z3106 57),Z7676,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z683,Z4264,Z683,Z683⟩,⟨Z1353,(R (R Z5447 u22 22) u112 112),Z1353,Z1353⟩,⟨(R (R u108 Z2271 108) u112 112),Z6742,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z709,(R Z4346 u22 22),Z709,Z709⟩,⟨(R u91 Z1387 91),(R (R Z5506 u22 22) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z6785,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R u72 Z186 72),Z3598,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z826 u112 112),Z4620,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1535,Z6044,Z1535,Z1535⟩,⟨(R u116 Z2679 116),Z7039,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3786,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1018,(R Z5091 u22 22),Z1018,Z1018⟩,⟨(R u128 Z1651 128),Z6210,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u121 Z2931 121),Z7305,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4126,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5321 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2032 u38 38),Z6471,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z725,(R Z4412 u124 124),Z725,Z725⟩,⟨(R u27 Z1403 27),Z5805,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z6861,Z2374,Z2374⟩⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,⟨(R Z906 u22 22),(R Z4684 u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1551,Z6080,Z1551,Z1551⟩,⟨(R u54 Z2764 54),Z7074,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z486,Z3829,Z486,Z486⟩,⟨(R u21 Z1053 21),Z5113,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6270,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u57 Z2949 57),Z7400,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4166,Z621,Z621⟩,⟨(R u72 Z1244 72),Z5352,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u121 Z2100 121),Z6605,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3514,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z761,Z4480,Z761,Z761⟩,⟨(R u21 Z1467 21),Z5970,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6909,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z3691,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z932,Z4909,Z932,Z932⟩,⟨(R u91 Z1586 91),Z6114,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2839,Z7150,Z2839,Z2839⟩⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨(R u21 Z1149 21),Z5163,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1890 101),Z6319,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7506,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,Z4220,Z671,Z671⟩,⟨Z1326,(R Z5427 u22 22),Z1326,Z1326⟩,⟨Z2162,Z6719,Z2162,Z2162⟩,Z3319⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3564,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z790,Z4540,Z790,Z790⟩,⟨Z1507,Z6006,Z1507,Z1507⟩,⟨(R u34 Z2551 34),Z6947,(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R u72 Z399 72),Z3739,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u91 Z977 91),Z5063,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1629 u64 64),Z6170,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2891 116),Z7213,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4064 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1181,Z5196,Z1181,Z1181⟩,⟨(R (R Z1957 u98 98) u118 118),Z6378,(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,⟨(R u57 Z3118 57),Z7806,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z687,Z4280,Z687,Z687⟩,⟨Z1357,(R Z5453 u22 22),Z1357,Z1357⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6750,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z713,(R (R Z4360 u22 22) u124 124),Z713,Z713⟩,⟨(R u91 Z1391 91),Z5547,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2333,Z6795,Z2333,Z2333⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3603,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4644,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1539,Z6054,Z1539,Z1539⟩,⟨(R u116 Z2686 116),Z7047,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z463,Z3810,Z463,Z463⟩,⟨(R u116 Z1025 116),(R Z5096 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6234,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2935 121),Z7318,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z602,Z4134,Z602,Z602⟩,⟨(R (R Z1227 u8 8) u22 22),Z5327,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6487,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3470,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z732,Z4432,Z732,Z732⟩,⟨(R u91 Z1423 91),Z5955,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2379 u112 112),Z6886,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3644,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z913,Z4692,Z913,Z913⟩,⟨(R u27 Z1558 27),Z6096,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7084,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z5120 u112 112),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨Z1818,Z6294,Z1818,Z1818⟩,⟨(R u57 Z2953 57),Z7423,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z634,Z4176,Z634,Z634⟩,⟨Z1254,Z5362,Z1254,Z1254⟩,⟨(R u34 Z2122 34),Z6621,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u111 Z3257 111)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u111 Z766 111),Z4490,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1483,Z5976,Z1483,Z1483⟩,⟨(R (R Z2461 u44 44) u64 64),Z6918,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z387 72),Z3699,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z936,Z4927,Z936,Z936⟩,⟨(R u91 Z1596 91),Z6123,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2853,Z7177,Z2853,Z2853⟩⟩,⟨⟨(R u27 Z522 27),Z3875,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1154,(R (R Z5175 u112 112) u124 124),Z1154,Z1154⟩,⟨(R u101 Z1894 101),Z6342,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7540,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z675,Z4236,Z675,Z675⟩,⟨Z1332,(R Z5437 u22 22),Z1332,Z1332⟩,⟨(R (R Z2193 u44 44) u47 47),Z6729,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3325⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3570,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z799 u8 8),(R Z4564 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1516,Z6022,Z1516,Z1516⟩,⟨(R u116 Z2571 116),Z6971,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u72 Z403 72),Z3745,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z985,(R Z5073 u22 22),Z985,Z985⟩,⟨Z1634,Z6186,Z1634,Z1634⟩,⟨Z2895,Z7236,Z2895,Z2895⟩⟩,⟨⟨Z567,Z4080,Z567,Z567⟩,⟨Z1194,(R Z5216 u22 22),Z1194,Z1194⟩,⟨(R u37 Z1962 37),Z6394,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z691,Z4300,Z691,Z691⟩,⟨(R u27 Z1368 27),(R Z5462 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),Z6758,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z702,(R Z4320 u22 22),Z702,Z702⟩,⟨(R u91 Z1379 91),(R Z5475 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z6768,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z176,Z3578,Z176,Z176⟩,⟨(R u72 Z808 72),Z4588,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1526 u22 22),Z6034,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u35 Z2613 35),Z6986,(R u35 Z2613 35),(R u35 Z2613 35)⟩⟩,⟨⟨(R u1 Z411 1),Z3758,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1003,(R Z5081 u112 112),Z1003,Z1003⟩,⟨Z1643,Z6191,Z1643,Z1643⟩,⟨(R u57 Z2915 57),Z7270,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z582,Z4100,Z582,Z582⟩,⟨Z1199,(R Z5294 u112 112),Z1199,Z1199⟩,⟨(R u101 Z1987 101),Z6452,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z718,Z4380,Z718,Z718⟩,⟨(R u27 Z1396 27),Z5602,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,Z6821,Z2342,Z2342⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3616,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z883,(R Z4668 u112 112),Z883,Z883⟩,⟨Z1544,Z6059,Z1544,Z1544⟩,⟨(R u116 Z2696 116),Z7057,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,⟨(R u116 Z1030 116),Z5103,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6247,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u121 Z2942 121),Z7345,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4148,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u72 Z1235 72),Z5338,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u57 Z2067 57),Z6504,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z751,Z4452,Z751,Z751⟩,⟨Z1447,Z5961,Z1447,Z1447⟩,⟨(R (R u111 Z2429 111) u112 112),Z6895,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨(R u72 Z333 72),Z3663,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z924,Z4716,Z924,Z924⟩,⟨(R u27 Z1566 27),Z6105,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2815,Z7110,Z2815,Z2815⟩⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,⟨Z1138,Z5138,Z1138,Z1138⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6303,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2978 121),Z7438,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4188,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5400 u112 112) u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2140 u44 44),Z6666,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z778,Z4512,Z778,Z778⟩,⟨(R Z1498 u85 85),Z5987,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2511 u33 33) u53 53),Z6930,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨(R u72 Z392 72),Z3715,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z951 27),Z4975,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1608,Z6138,Z1608,Z1608⟩,⟨Z2859,Z7191,Z2859,Z2859⟩⟩,⟨⟨Z534,Z3882,Z534,Z534⟩,⟨(R u21 Z1162 21),(R Z5187 u124 124),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1901 101),Z6358,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7641,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z680,(R Z4256 u22 22),Z680,Z680⟩,⟨Z1350,(R Z5443 u22 22),Z1350,Z1350⟩,⟨(R u108 Z2258 108),Z6736,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3412,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z706,(R Z4332 u22 22),Z706,Z706⟩,⟨(R u91 Z1383 91),(R (R Z5496 u22 22) u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6779,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨Z182,Z3593,Z182,Z182⟩,⟨Z815,Z4608,Z815,Z815⟩,⟨Z1530,Z6041,Z1530,Z1530⟩,⟨(R Z2646 u99 99),Z7025,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1013 u52 52),(R Z5088 u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1647 128),Z6203,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u57 Z2926 57),Z7296,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4120,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1208,(R Z5315 u22 22),Z1208,Z1208⟩,⟨(R u101 Z2000 101),Z6464,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u54 Z3176 54)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3447,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,Z4398,Z722,Z722⟩,⟨(R u27 Z1400 27),(R Z5734 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),Z6833,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u72 Z289 72),Z3632,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z898,Z4678,Z898,Z898⟩,⟨Z1548,Z6071,Z1548,Z1548⟩,⟨(R u101 Z2738 101),Z7068,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z483,Z3824,Z483,Z483⟩,⟨(R u116 Z1034 116),Z5109,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u35 Z1773 35),Z6262,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2946,Z7375,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z611 108),Z4156,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u72 Z1239 72),(R Z5349 u124 124),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u57 Z2080 57),Z6512,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u111 Z757 111),Z4470,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1457,Z5966,Z1457,Z1457⟩,⟨(R (R u111 Z2433 111) u112 112),Z6903,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨(R u72 Z380 72),Z3670,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z929,Z4904,Z929,Z929⟩,⟨(R u91 Z1580 91),Z6110,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2829 u53 53),Z7122,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨Z508,Z3862,Z508,Z508⟩,⟨(R (R Z1146 u85 85) u118 118),Z5159,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u37 Z1879 37),Z6307,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2982 121),Z7477,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z668,Z4208,Z668,Z668⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,⟨(R u108 Z2155 108),Z6715,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3550,Z141,Z141⟩,⟨Z784,Z4530,Z784,Z784⟩,⟨Z1503,Z5999,Z1503,Z1503⟩,⟨Z2537,Z6938,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z396 72),Z3721,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u91 Z970 91),(R Z5058 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,Z6148,Z1620,Z1620⟩,⟨(R u54 Z2875 54),Z7203,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R u91 Z550 91),Z4050,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1168,(R Z5191 u124 124),Z1168,Z1168⟩,⟨(R u101 Z1933 101),Z6371,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z3111 57),Z7706,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z684,Z4268,Z684,Z684⟩,⟨Z1354,(R Z5448 u22 22),Z1354,Z1354⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6746,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z710,(R Z4348 u22 22),Z710,Z710⟩,⟨(R u91 Z1388 91),(R (R Z5507 u22 22) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z6787,Z2329,Z2329⟩⟩,⟨⟨Z191,Z3599,Z191,Z191⟩,⟨Z830,(R Z4624 u112 112),Z830,Z830⟩,⟨Z1536,Z6046,Z1536,Z1536⟩,⟨(R u116 Z2680 116),Z7041,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3787,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u116 Z1019 116),(R Z5092 u22 22),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1652 128),Z6225,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u121 Z2932 121),Z7308,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z596,Z4128,Z596,Z596⟩,⟨(R Z1223 u22 22),(R (R Z5324 u22 22) u124 124),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6472,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z726,Z4416,Z726,Z726⟩,⟨(R u27 Z1404 27),Z5874,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2376 u112 112),Z6872,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨Z317,Z3639,Z317,Z317⟩,⟨(R Z908 u22 22),Z4686,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1552,Z6093,Z1552,Z1552⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7076,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5114,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6285,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u57 Z2950 57),Z7403,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z625,Z4168,Z625,Z625⟩,⟨(R u72 Z1246 72),(R Z5356 u112 112),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u121 Z2106 121),Z6606,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3515,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u111 Z763 111),Z4484,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1470,Z5971,Z1470,Z1470⟩,⟨(R (R Z2457 u44 44) u47 47),Z6911,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩⟩,⟨⟨(R u72 Z384 72),Z3694,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z933,Z4910,Z933,Z933⟩,⟨(R u91 Z1590 91),Z6116,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2841,Z7161,Z2841,Z2841⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u21 Z1150 21),Z5164,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1891 101),Z6320,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7510,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z672,(R Z4228 u112 112),Z672,Z672⟩,⟨Z1329,(R Z5431 u22 22),Z1329,Z1329⟩,⟨(R Z2168 u98 98),Z6720,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3321⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3566,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z793,(R Z4544 u124 124),Z793,Z793⟩,⟨Z1510,Z6007,Z1510,Z1510⟩,⟨(R u54 (R u34 Z2558 34) 54),Z6951,(R u54 (R u34 Z2558 34) 54),(R u54 (R u34 Z2558 34) 54)⟩⟩,⟨⟨(R u72 Z400 72),Z3741,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u91 Z979 91),(R Z5066 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1630 u64 64),Z6174,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2892 116),Z7227,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,⟨Z1183,(R Z5205 u124 124),Z1183,Z1183⟩,⟨Z1958,Z6379,Z1958,Z1958⟩,(R u57 Z3124 57)⟩,⟨⟨Z688,(R Z4288 u112 112),Z688,Z688⟩,⟨Z1358,(R Z5454 u22 22),Z1358,Z1358⟩,⟨Z2276,Z6752,Z2276,Z2276⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z714,(R Z4364 u22 22),Z714,Z714⟩,⟨(R u91 Z1392 91),(R Z5568 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2335,Z6798,Z2335,Z2335⟩⟩,⟨⟨Z247,Z3604,Z247,Z247⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4650 u112 112),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1540,Z6055,Z1540,Z1540⟩,⟨(R u116 Z2689 116),Z7051,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z469,Z3811,Z469,Z469⟩,⟨Z1026,(R Z5098 u22 22),Z1026,Z1026⟩,⟨(R u34 Z1726 34),Z6235,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u121 Z2936 121),Z7332,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z603,Z4136,Z603,Z603⟩,⟨Z1229,Z5328,Z1229,Z1229⟩,⟨(R u72 Z2050 72),Z6488,(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3472,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z745,Z4436,Z745,Z745⟩,⟨(R u91 Z1425 91),Z5956,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,Z6887,Z2380,Z2380⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3645,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z914,(R Z4700 u124 124),Z914,Z914⟩,⟨(R u27 Z1559 27),Z6101,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z7087,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨Z497,Z3839,Z497,Z497⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5121,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u35 (R u34 Z1819 34) 35),Z6295,(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,⟨(R u57 Z2954 57),Z7426,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z637,(R Z4178 u124 124),Z637,Z637⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5366 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u34 Z2126 34),Z6622,(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3522,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u111 Z768 111),Z4492,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1489,Z5982,Z1489,Z1489⟩,⟨Z2488,Z6920,Z2488,Z2488⟩⟩,⟨⟨(R u72 Z388 72),Z3707,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u27 Z938 27),(R Z4953 u22 22),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1597 91),Z6124,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2855,Z7180,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z524 27),Z3876,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1157,(R Z5176 u112 112),Z1157,Z1157⟩,⟨(R u101 Z1895 101),Z6343,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7544,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z676,Z4240,Z676,Z676⟩,⟨Z1344,(R Z5439 u22 22),Z1344,Z1344⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6731,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3326⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3572,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z801 u8 8),Z4572,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1519,Z6023,Z1519,Z1519⟩,⟨(R u116 Z2582 116),Z6974,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u72 Z404 72),Z3746,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z989,Z5075,Z989,Z989⟩,⟨(R u128 Z1636 128),Z6187,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7240,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z570,Z4084,Z570,Z570⟩,⟨(R Z1195 u85 85),(R Z5218 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6395,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z698,(R Z4304 u124 124),Z698,Z698⟩,⟨(R u27 Z1371 27),(R Z5467 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2294 37),Z6762,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z703,(R Z4322 u22 22),Z703,Z703⟩,⟨(R u91 Z1380 91),(R Z5479 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z6771,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R u72 Z178 72),Z3579,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z809,(R Z4596 u112 112),Z809,Z809⟩,⟨Z1527,Z6036,Z1527,Z1527⟩,⟨(R Z2616 u52 52),Z6990,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3760,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1006,(R Z5085 u124 124),Z1006,Z1006⟩,⟨Z1644,Z6192,Z1644,Z1644⟩,⟨(R u57 Z2916 57),Z7281,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z587 u44 44),Z4108,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1200 u85 85),(R (R Z5295 u112 112) u124 124),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1988 101),Z6461,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u54 Z3166 54)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z719,Z4384,Z719,Z719⟩,⟨(R u27 Z1397 27),(R Z5656 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,Z6823,Z2345,Z2345⟩⟩,⟨⟨(R u72 Z285 72),Z3618,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z885,(R Z4672 u112 112),Z885,Z885⟩,⟨Z1545,Z6060,Z1545,Z1545⟩,⟨(R (R u116 Z2697 116) u124 124),Z7060,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨(R u116 Z1031 116),Z5105,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6248,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2943 121),Z7347,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z608,Z4150,Z608,Z608⟩,⟨Z1236,Z5340,Z1236,Z1236⟩,⟨(R u57 Z2070 57),Z6509,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z752,Z4456,Z752,Z752⟩,⟨(R u21 Z1449 21),Z5962,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u111 Z2430 111) u112 112),Z6899,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨(R u72 Z334 72),Z3665,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z925,(R Z4724 u124 124),Z925,Z925⟩,⟨(R u27 Z1570 27),Z6106,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2816,Z7112,Z2816,Z2816⟩⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z5141 u112 112),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u108 Z1862 108),Z6304,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2979 121),Z7442,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,(R Z4196 u22 22),Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5401 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2144 108),Z6667,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z780,Z4516,Z780,Z780⟩,⟨(R Z1499 u85 85),Z5988,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),Z6932,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z393 72),Z3716,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u27 Z954 27),Z4979,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1609,Z6139,Z1609,Z1609⟩,⟨(R u54 Z2862 54),Z7194,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3883,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1163 21),Z5188,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1902 101),Z6359,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7661,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z681,Z4258,Z681,Z681⟩,⟨Z1351,(R Z5444 u22 22),Z1351,Z1351⟩,⟨(R u108 Z2264 108),Z6737,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z707,(R Z4336 u22 22),Z707,Z707⟩,⟨(R u91 Z1384 91),(R Z5497 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6781,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨(R u72 Z184 72),Z3595,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u72 Z817 72),(R Z4612 u124 124),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1531,Z6042,Z1531,Z1531⟩,⟨(R u116 Z2674 116),Z7037,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1014 u52 52),(R Z5089 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1648 128),Z6204,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u57 Z2929 57),Z7299,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z592,Z4122,Z592,Z592⟩,⟨Z1210,(R Z5316 u22 22),Z1210,Z1210⟩,⟨Z2011,Z6469,Z2011,Z2011⟩,(R u54 Z3178 54)⟩⟩,⟨⟨⟨Z35,Z3449,Z35,Z35⟩,⟨Z723,Z4400,Z723,Z723⟩,⟨(R u27 Z1401 27),(R (R Z5735 u112 112) u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),Z6837,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z293,Z3633,Z293,Z293⟩,⟨(R Z904 u22 22),Z4680,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1549,Z6072,Z1549,Z1549⟩,⟨(R u101 Z2740 101),Z7070,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z484,Z3825,Z484,Z484⟩,⟨(R u116 Z1035 116),Z5111,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u35 Z1784 35),Z6263,(R u35 Z1784 35),(R u35 Z1784 35)⟩,⟨(R u57 Z2947 57),Z7386,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z612,(R Z4162 u112 112),Z612,Z612⟩,⟨(R u72 Z1241 72),Z5350,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2086 u33 33),Z6525,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u111 Z759 111),Z4472,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u21 Z1461 21),Z5968,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u111 Z2434 111),Z6905,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R u72 Z381 72),Z3689,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z930,(R Z4906 u22 22),Z930,Z930⟩,⟨(R u91 Z1584 91),Z6111,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2830 u53 53),Z7126,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨Z509,Z3863,Z509,Z509⟩,⟨(R Z1147 u118 118),Z5161,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z6317,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,⟨(R Z2998 u124 124),Z7501,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z669,Z4212,Z669,Z669⟩,⟨Z1319,(R Z5419 u22 22),Z1319,Z1319⟩,⟨(R u108 Z2156 108),Z6716,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨Z161,Z3551,Z161,Z161⟩,⟨Z787,Z4532,Z787,Z787⟩,⟨Z1504,Z6000,Z1504,Z1504⟩,⟨Z2541,Z6940,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z397 72),Z3722,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u91 Z971 91),Z5061,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1623,Z6161,Z1623,Z1623⟩,⟨(R (R Z2884 u52 52) u64 64),Z7207,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),Z4052,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1173,Z5192,Z1173,Z1173⟩,⟨(R u101 Z1935 101),Z6372,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z3112 57),Z7710,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z685,Z4272,Z685,Z685⟩,⟨Z1355,(R (R Z5451 u22 22) u124 124),Z1355,Z1355⟩,⟨(R (R u108 Z2273 108) u124 124),Z6748,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z711,(R Z4352 u22 22),Z711,Z711⟩,⟨(R u91 Z1389 91),Z5528,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2330,Z6791,Z2330,Z2330⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3601,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4636,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1537,Z6048,Z1537,Z1537⟩,⟨(R u116 Z2683 116),Z7042,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,⟨Z1021,(R Z5093 u22 22),Z1021,Z1021⟩,⟨Z1653,Z6226,Z1653,Z1653⟩,⟨(R u121 Z2933 121),Z7312,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4130 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5325 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6485,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3194⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3467,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z727,Z4424,Z727,Z727⟩,⟨(R u91 Z1421 91),Z5953,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u112 112),Z6884,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3641,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z909 u22 22),Z4688,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1553,Z6094,Z1553,Z1553⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z7080,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z489,Z3833,Z489,Z489⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5115,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6286,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u57 Z2951 57),Z7405,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z628,Z4170,Z628,Z628⟩,⟨(R u72 Z1247 72),(R Z5360 u124 124),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2112,Z6607,Z2112,Z2112⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3517,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z764,(R Z4486 u112 112),Z764,Z764⟩,⟨Z1476,Z5972,Z1476,Z1476⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6915,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z385 72),Z3696,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z934,Z4911,Z934,Z934⟩,⟨(R u91 Z1591 91),Z6121,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2845,Z7173,Z2845,Z2845⟩⟩,⟨⟨(R u27 Z515 27),Z3873,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1151 21),(R Z5169 u124 124),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1892 101),Z6326,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7514,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z673,Z4230,Z673,Z673⟩,⟨Z1330,(R Z5432 u22 22),Z1330,Z1330⟩,⟨Z2170,Z6723,Z2170,Z2170⟩,Z3322⟩⟩,⟨⟨⟨Z165,Z3568,Z165,Z165⟩,⟨Z796,Z4548,Z796,Z796⟩,⟨Z1512,Z6008,Z1512,Z1512⟩,⟨(R u54 (R u34 Z2560 34) 54),Z6953,(R u54 (R u34 Z2560 34) 54),(R u54 (R u34 Z2560 34) 54)⟩⟩,⟨⟨(R u72 Z401 72),Z3742,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 Z980 91),Z5069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1631 u64 64),Z6178,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u128 Z2893 128),Z7230,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,⟨Z1184,(R Z5210 u22 22),Z1184,Z1184⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6380,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z689,Z4290,Z689,Z689⟩,⟨(R u27 Z1363 27),(R (R Z5457 u22 22) u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2281 37),Z6753,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z715,(R Z4368 u22 22),Z715,Z715⟩,⟨(R u91 Z1393 91),Z5587,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,Z6800,Z2336,Z2336⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3613,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u65 Z859 65),(R Z4652 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,Z6056,Z1541,Z1541⟩,⟨(R u116 Z2692 116),Z7053,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,⟨Z1027,(R (R Z5099 u22 22) u124 124),Z1027,Z1027⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z6238,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u121 Z2939 121),Z7335,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4140,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u72 Z1230 72),Z5329,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u72 Z2053 72),Z6501,(R u72 Z2053 72),(R u72 Z2053 72)⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3473,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z747 u47 47),(R Z4444 u112 112),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1426 91),Z5958,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u112 112),Z6889,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3649,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z918,Z4704,Z918,Z918⟩,⟨(R u27 Z1560 27),Z6102,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2806,Z7089,Z2806,Z2806⟩⟩,⟨⟨Z498,Z3840,Z498,Z498⟩,⟨Z1132,Z5127,Z1132,Z1132⟩,⟨(R u35 (R u34 Z1822 34) 35),Z6296,(R u35 (R u34 Z1822 34) 35),(R u35 (R u34 Z1822 34) 35)⟩,⟨(R u57 Z2955 57),Z7428,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4180 u124 124),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5370 u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u34 Z2134 34),Z6623,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3524,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u111 Z770 111),Z4500,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R Z1494 u85 85),Z5984,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2490 57),Z6921,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z389 72),Z3708,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u27 Z941 27),(R Z4954 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z6126,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2856,Z7182,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z528 27),Z3879,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1158,(R Z5177 u112 112),Z1158,Z1158⟩,⟨(R u101 Z1897 101),Z6354,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7555,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z677,(R Z4244 u124 124),Z677,Z677⟩,⟨Z1345,(R (R Z5440 u22 22) u124 124),Z1345,Z1345⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6732,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3327⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3574,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z803 u8 8),Z4576,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1521 u22 22),Z6030,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2592 u98 98) u118 118),Z6976,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨(R u72 Z405 72),Z3747,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z992,Z5076,Z992,Z992⟩,⟨Z1640,Z6188,Z1640,Z1640⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7242,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,⟨(R Z1196 u85 85),Z5233,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6449,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z699,Z4308,Z699,Z699⟩,⟨(R u27 Z1372 27),(R Z5469 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2296 37),Z6764,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47014 ok47014)
