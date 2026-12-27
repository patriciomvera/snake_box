import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s19700 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 130849266335795) (lf 155655) (lf 155655)) (lf 62126769446959) (lf 9371954918371161194654) (lf 9482770506746634698944)) (node (node (lf 12080840850) (lf 1152996279988125704) (lf 12080840850) (lf 12080840850)) (lf 138001394393243) (lf 8255283307) (lf 1080959577745129518)) (node (node (lf 14832345243) (lf 846764696245076000) (lf 14832345243) (lf 14832345243)) (lf 141300197695665) (lf 7583965233) (lf 9150666016837537234984)) (node (node (lf 6711312424) (lf 1071978764487606342) (lf 6711312424) (lf 6711312424)) (lf 14430134419) (lf 70926889361469) (lf 990890333439754248))) (node (node (node (lf 4764852231) (lf 639585918575034376) (lf 4764852231) (lf 4764852231)) (lf 434227) (lf 15101321437) (lf 3440955)) (node (node (lf 31338296188937) (lf 8781370833098833657870) (lf 31338296188937) (lf 31338296188937)) (lf 103916399665309) (lf 61579966890084) (lf 1080990364070707302)) (node (node (lf 52228882882575) (lf 8781713116566119088160) (lf 52228882882575) (lf 52228882882575)) (lf 56630687899719) (lf 2056419) (lf 1144050656337707128)) (node (node (lf 401449) (lf 9445732885811436437596) (lf 401449) (lf 401449)) (lf 136354475868312) (lf 9445872513900345000124) (lf 98416626024474))) (node (node (node (lf 900812294652559497) (lf 9445426594857286320136) (lf 900812294652559497) (lf 900812294652559497)) (lf 1515687) (lf 893029) (lf 3449251)) (node (node (lf 101715631349897) (lf 1152999578522927118) (lf 101715631349897) (lf 101715631349897)) (lf 8523358271) (lf 62129856929839) (lf 1035922482765021212)) (node (node (lf 7010483411371519295630) (lf 8707854091473201627184) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1695949) (lf 16712114357) (lf 8855473093253559795784)) (node (lf 128655344107682) (lf 9224371956933029675162) (lf 9445881521099733975230) (lf 98418102501424))) (node (node (node (lf 97317584773257) (lf 9445525674049088651272) (lf 97317584773257) (lf 97317584773257)) (lf 8120705081) (lf 8121016361) (lf 837755302262030364)) (node (node (lf 981886983818403986) (lf 84667764621338) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221944865) (lf 70926084202605) (lf 8265006128515753967656)) (node (node (lf 106113677910161) (lf 9445723861019995635772) (lf 106113677910161) (lf 106113677910161)) (lf 7449731143) (lf 8523849851) (lf 806222407751811080)) (node (lf 11879702671) (lf 9298167940976811278492) (lf 70926889590849) (lf 129754385449030)))) (node (node (node (node (lf 548883) (lf 140746078945331) (lf 548883) (lf 548883)) (lf 61576946524200) (lf 1843297) (lf 3383707)) (node (node (lf 1677910023) (lf 9445723832432693313544) (lf 1677910023) (lf 1677910023)) (lf 1548349) (lf 1941739) (lf 1008908580776837178)) (node (node (lf 121508719763613) (lf 999887084515278880) (lf 121508719763613) (lf 121508719763613)) (lf 9445602264933595545760) (lf 141303419363505) (lf 1080969475228827712)) (node (node (lf 6912598055) (lf 1153052355081388102) (lf 6912598055) (lf 6912598055)) (lf 12618104419007622332438) (lf 139105067180221) (lf 1071955126732570632))) (node (node (node (lf 10134610055) (lf 8707502788712033533960) (lf 10134610055) (lf 10134610055)) (lf 1532083) (lf 15101321377) (lf 3440961)) (node (node (lf 10805780631) (lf 8191147080333092323342) (lf 10805780631) (lf 10805780631)) (lf 106115557138589) (lf 139104127639781) (lf 1135043455203901560)) (node (node (lf 105014166282395) (lf 96762392526896) (lf 105014166282395) (lf 105014166282395)) (lf 3763523140191886262278) (lf 1859763) (lf 9150593972437638709312)) (node (lf 3825541129) (lf 8255152219) (lf 2089087) (lf 135800021450778))) (node (node (node (lf 42884040613894) (lf 8117288043145546956808) (lf 42884040613894) (lf 42884040613894)) (lf 1466519) (lf 134156258156770) (lf 3539325)) (node (node (lf 1269787) (lf 1071934784022380558) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 69826438324271) (lf 8265006121918684200988)) (node (node (lf 8191210140627843072142) (lf 103359462293564) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1925327) (lf 991351) (lf 9150666047623862812768)) (node (lf 15906349229) (lf 53332555767837) (lf 70927023841401) (lf 1071955129416925232))) (node (node (node (lf 96767761850504) (lf 8707709954294892953608) (lf 96767761850504) (lf 96767761850504)) (lf 16711622837) (lf 7584129065) (lf 864777999537930270)) (node (node (lf 33537319477275) (lf 1071941381092065306) (lf 33537319477275) (lf 33537319477275)) (lf 70922862469153) (lf 7584211025) (lf 8855337967672552390696)) (node (node (lf 8265006124671624773776) (lf 9445795918614033694780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7449731087) (lf 17114833147) (lf 806232303356608520)) (node (lf 105015240155279) (lf 53332690001951) (lf 70926621089889) (lf 140754065293382)))) (node (node (node (node (lf 1335431) (lf 1071977669606621276) (lf 1335431) (lf 1335431)) (lf 106114751766673) (lf 70925010329681) (lf 3440927)) (node (node (lf 10671562903) (lf 9445795890026731372552) (lf 10671562903) (lf 10671562903)) (lf 68723839311925) (lf 1925347) (lf 1135012668878323776)) (node (node (lf 18144022454287) (lf 990879885126402080) (lf 18144022454287) (lf 18144022454287)) (lf 581699) (lf 140753663541424) (lf 1135030262943416416)) (node (node (lf 15503532199) (lf 1153042459476590672) (lf 15503532199) (lf 15503532199)) (lf 15101255881) (lf 141304224653501) (lf 135799216062478))) (node (node (node (lf 21991843241990) (lf 6493947543058389352456) (lf 21991843241990) (lf 21991843241990)) (lf 11363716799950966136882) (lf 141302345474209) (lf 3424599)) (node (node (lf 10805780631) (lf 846754800640425998) (lf 10805780631) (lf 10805780631)) (lf 103915996946589) (lf 139104127590573) (lf 7084306414808068325404)) (node (node (lf 105014166282383) (lf 1071953475719970864) (lf 105014166282383) (lf 105014166282383)) (lf 44535120453641) (lf 8121131061) (lf 9298239982621621616704)) (node (lf 101166882300070) (lf 14832853203) (lf 115457138711704186634616894) (lf 98417028677664))) (node (node (node (lf 783713206245908614) (lf 9445453616455050592264) (lf 783713206245908614) (lf 783713206245908614)) (lf 1368215) (lf 135255434215590) (lf 3441023)) (node (node (lf 405355854179819538) (lf 9445723835731228196878) (lf 405355854179819538) (lf 405355854179819538)) (lf 12819325087) (lf 9372026984762366017742) (lf 1026915284315570216)) (node (node (lf 53328528793625) (lf 1071960072789737532) (lf 53328528793625) (lf 53328528793625)) (lf 1941709) (lf 2089207) (lf 9372063005305799114848)) (node (lf 26941189316623) (lf 558499136593936412) (lf 70927023808625) (lf 103362079621180))) (node (node (node (lf 10109185075051814371347) (lf 999873890375745544) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12416524441) (lf 8121098313) (lf 1008898685172187176)) (node (node (lf 4093911069) (lf 1071941381092147226) (lf 4093911069) (lf 4093911069)) (lf 106115691421857) (lf 8657969261) (lf 1134999473396285480)) (node (node (lf 319523) (lf 129749620490310) (lf 319523) (lf 319523)) (lf 130856783569038) (lf 17114816747) (lf 74771488727048)) (node (lf 16040452263) (lf 4649011904371877330974) (lf 4759827492747350900800) (lf 122052099571763)))) (node (node (node (node (lf 1006706695) (lf 5682236760618164142088) (lf 1006706695) (lf 1006706695)) (lf 8855301943827497320616) (lf 53332555735073) (lf 3424565)) (node (node (lf 14429708439) (lf 720654010402734094) (lf 14429708439) (lf 14429708439)) (lf 558479892791328796) (lf 68727060930667) (lf 1080987065535823968)) (node (node (lf 52229017165839) (lf 1153009474127659040) (lf 52229017165839) (lf 52229017165839)) (lf 1671368) (lf 2007251) (lf 1144040760733057126)) (node (node (lf 15503515783) (lf 1071986461069115472) (lf 15503515783) (lf 15503515783)) (lf 123159665246360) (lf 139104664395965) (lf 1112510063769780238))) (node (node (node (lf 110511187370119) (lf 8117261021547782684680) (lf 110511187370119) (lf 110511187370119)) (lf 466967) (lf 15504007331) (lf 3539297)) (node (node (lf 1319065) (lf 990869989521670158) (lf 1319065) (lf 1319065)) (lf 9298023808194401632412) (lf 9298240007368015970476) (lf 8855193845887406506012)) (node (node (lf 122606218076303) (lf 1062946276331094064) (lf 122606218076303) (lf 122606218076303)) (lf 745551) (lf 7852564565) (lf 9372081002112122585152)) (node (lf 101166882300040) (lf 16846151899) (lf 140204578824415) (lf 1071955128343183392))) (node (node (node (lf 927837191354310790) (lf 8117360100739585015816) (lf 927837191354310790) (lf 927837191354310790)) (lf 4362543157) (lf 8121098343) (lf 711654512695427100)) (node (node (lf 120409073901723) (lf 720660608143589402) (lf 120409073901723) (lf 120409073901723)) (lf 17114325151) (lf 9372026984762097385646) (lf 8855247895680004816936)) (node (node (lf 432363708182921240) (lf 1062952873400860732) (lf 432363708182921240) (lf 432363708182921240)) (lf 6376005711) (lf 13872528070710259515448) (lf 9298276037806919712880)) (node (lf 11142328850567662002214) (lf 139103053652125) (lf 70927023743041) (lf 120958292295750))) (node (node (node (lf 14161240211) (lf 990866690986868744) (lf 14161240211) (lf 14161240211)) (lf 12819341499) (lf 540493534781538344) (lf 105564660170816)) (node (node (lf 10805813403) (lf 792721500716531744) (lf 10805813403) (lf 10805813403)) (lf 106115557105825) (lf 70926084186161) (lf 8855464068462118993960)) (node (node (lf 3489988642) (lf 1062970465587003462) (lf 3489988642) (lf 3489988642)) (lf 52781994590280) (lf 2072701) (lf 74772159815688)) (node (lf 131403384938639) (lf 140202699612319) (lf 141304358904001) (lf 129749620490291))))) (node (node (node (node (node (lf 286727) (lf 130853897093200) (lf 286727) (lf 286727)) (lf 504438345926295592) (lf 9371954918371161129118) (lf 9482770504547611443392)) (node (node (lf 12080873618) (lf 8191345235418162102280) (lf 12080873618) (lf 12080873618)) (lf 12819325083) (lf 16040960235) (lf 864790094165835828)) (node (node (lf 121508719730843) (lf 9445579730438756728864) (lf 121508719730843) (lf 121508719730843)) (lf 141300197630113) (lf 70926083956785) (lf 9298239969427482083368)) (node (node (lf 3154452519) (lf 1153043558988234822) (lf 3154452519) (lf 3154452519)) (lf 119861130453138) (lf 68727329366109) (lf 999897532694511624))) (node (node (node (lf 9597689991) (lf 639585919246123016) (lf 9597689991) (lf 9597689991)) (lf 483379) (lf 141302345490653) (lf 3522875)) (node (node (lf 1261025489527685128) (lf 792711604440793102) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100906021045) (lf 68177238007914) (lf 1117024658647875696)) (node (node (lf 86441664369572614550765582) (lf 846773491667009584) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 3763523143490488295490) (lf 2056403) (lf 8855301945472603127860)) (node (node (lf 335881) (lf 8781713149551467921500) (lf 335881) (lf 335881)) (lf 1794139) (lf 9445872513899808129212) (lf 84667764465690))) (node (node (node (lf 1171471) (lf 6493974564656153624584) (lf 1171471) (lf 1171471)) (lf 1515671) (lf 7852630117) (lf 3375485)) (node (node (lf 10805780617) (lf 990869989521752078) (lf 10805780617) (lf 10805780617)) (lf 4228341807) (lf 62129856897071) (lf 1080958479038808092)) (node (node (lf 8191075032088930599054) (lf 8707863098672456384560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1794253) (lf 16980549861) (lf 9150620998433449492552)) (node (lf 128655344124066) (lf 1810525) (lf 9445881518900173848766) (lf 990890336124108848))) (node (node (node (lf 87970662170760) (lf 846751501434454024) (lf 87970662170760) (lf 87970662170760)) (lf 3825541145) (lf 6912811049) (lf 864776900026302492)) (node (node (lf 981886983952621714) (lf 990876586591436826) (lf 981886983952621714) (lf 981886983952621714)) (lf 70922862567473) (lf 62129856946257) (lf 8855301938875533361192)) (node (node (lf 88521223381137) (lf 8707863105269526151228) (lf 88521223381137) (lf 88521223381137)) (lf 5302181903) (lf 8389615675) (lf 1112467182413004808)) (node (lf 16040468655) (lf 1135028616763637916) (lf 70926889525345) (lf 130853897093190)))) (node (node (node (node (lf 548899) (lf 140746079264848) (lf 548899) (lf 548899)) (lf 132503030849705) (lf 53332690051153) (lf 3522835)) (node (node (lf 2080563219) (lf 8707863076682223829000) (lf 2080563219) (lf 2080563219)) (lf 35738222026805) (lf 16040943843) (lf 1008911879311720512)) (node (node (lf 14832607389) (lf 1062937480237989920) (lf 14832607389) (lf 14832607389)) (lf 9445602264933595480224) (lf 141303419347121) (lf 131952938975316)) (node (node (lf 11342766243) (lf 999920069864292432) (lf 11342766243) (lf 11342766243)) (lf 14967038163) (lf 141304224719069) (lf 1112519958971924488))) (node (node (node (lf 11208351879) (lf 8781289765007005958152) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 141302345490593) (lf 3522881)) (node (node (lf 10268893321) (lf 8707655914397899292686) (lf 10268893321) (lf 10268893321)) (lf 139101174472885) (lf 139104396091621) (lf 1144050654458658936)) (node (node (lf 122606352326811) (lf 990888681219342384) (lf 122606352326811) (lf 122606352326811)) (lf 3763523143490421145606) (lf 1728691) (lf 9298167925027583557696)) (node (lf 97318121824393) (lf 6241869851) (lf 70927023726687) (lf 990890334647713818))) (node (node (node (lf 42884040736783) (lf 8191075019440519381000) (lf 42884040736783) (lf 42884040736783)) (lf 1564839) (lf 1892455) (lf 3359103)) (node (node (lf 32437673615379) (lf 1152999578523009038) (lf 32437673615379) (lf 32437673615379)) (lf 12953575611) (lf 4132570630350539702318) (lf 9298023790048298139676)) (node (node (lf 8191210140077751713934) (lf 990895278289109052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1925339) (lf 1040503) (lf 9298240000213807661152)) (node (lf 130304812916909) (lf 68725987057693) (lf 70927023841393) (lf 1153019922709741616))) (node (node (node (lf 1204243) (lf 9445579717244617195528) (lf 1204243) (lf 1204243)) (lf 12953526441) (lf 8121000009) (lf 1144001176435408926)) (node (node (lf 51129505521691) (lf 990876586591518746) (lf 51129505521691) (lf 51129505521691)) (lf 96718788228421268288241712) (lf 7584210993) (lf 9150485872852442087464)) (node (node (lf 8265006124671624741008) (lf 9445804925813288452156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16040845519) (lf 16980599019) (lf 1112477078017802248)) (node (lf 131404458762415) (lf 69825498701855) (lf 70926621089857) (lf 120952453726259)))) (node (node (node (node (lf 1335443) (lf 1062971569863491678) (lf 1335443) (lf 1335443)) (lf 132503030833297) (lf 53332689952801) (lf 3440943)) (node (node (lf 10671546515) (lf 9445804897225986129928) (lf 10671546515) (lf 10671546515)) (lf 288263915149099036) (lf 2056427) (lf 1144019868133081152)) (node (node (lf 52229017165851) (lf 999887084515360800) (lf 52229017165851) (lf 52229017165851)) (lf 680003) (lf 140753663525040) (lf 1144037462198173792)) (node (node (lf 11745419427) (lf 1062971565098647632) (lf 11745419427) (lf 11745419427)) (lf 16711868617) (lf 141304224522429) (lf 98415820800014))) (node (node (node (lf 39584029286406) (lf 6936669400828223897608) (lf 39584029286406) (lf 39584029286406)) (lf 12685090997) (lf 17248821409) (lf 3375457)) (node (node (lf 10268893321) (lf 8707709957593427836942) (lf 10268893321) (lf 10268893321)) (lf 139100905971869) (lf 9298240007368016167116) (lf 756690504942682140)) (node (node (lf 122606352326799) (lf 1153018270220599344) (lf 122606352326799) (lf 122606352326799)) (lf 4899528713) (lf 8389566565) (lf 9372026958916594040896)) (node (lf 96768366002312) (lf 16846135515) (lf 141304358887647) (lf 98417028759584))) (node (node (node (lf 927828394321764486) (lf 6936768480020026228744) (lf 927828394321764486) (lf 927828394321764486)) (lf 2023591) (lf 135255904018598) (lf 94568469520412)) (node (node (lf 405355854314037266) (lf 8781713106670514438158) (lf 405355854314037266) (lf 405355854314037266)) (lf 17114325179) (lf 9372026984762366017710) (lf 1035922483570327592)) (node (node (lf 53330676293663) (lf 1153024867290366012) (lf 53330676293663) (lf 53330676293663)) (lf 15906611405) (lf 2023655) (lf 9372081019704308629600)) (node (lf 34637904994319) (lf 558497487125119004) (lf 70927023808609) (lf 135802303152188))) (node (node (node (lf 1237139) (lf 1062924286098456584) (lf 1237139) (lf 1237139)) (lf 16711622825) (lf 8121098281) (lf 1080956279210246184)) (node (node (lf 6241394717) (lf 1153006175592775706) (lf 6241394717) (lf 6241394717)) (lf 106115691323553) (lf 7584194641) (lf 8855446054063609479208)) (node (node (lf 1368227) (lf 130849266335814) (lf 1368227) (lf 1368227)) (lf 53331750412361) (lf 17114816731) (lf 98415418064904)) (node (lf 12819226767) (lf 140202833862875) (lf 141304359002305) (lf 122057803939920)))) (node (node (node (node (lf 4764803079) (lf 5903597689503081414664) (lf 4764803079) (lf 4764803079)) (lf 8855234388183685070992) (lf 70925010313249) (lf 3359031)) (node (node (lf 14429642887) (lf 720654011073822734) (lf 14429642887) (lf 14429642887)) (lf 558481542260097052) (lf 68726792478821) (lf 1117015862554853472)) (node (node (lf 17044242358287) (lf 8191345248612301635616) (lf 17044242358287) (lf 17044242358287)) (lf 15302492360) (lf 2007219) (lf 1117024660526923888)) (node (node (lf 1384489) (lf 1153051255569743952) (lf 1384489) (lf 1384489)) (lf 136354475983000) (lf 139104127525053) (lf 1062947927880466446))) (node (node (node (lf 900803498022609030) (lf 8191047997842755108872) (lf 900803498022609030) (lf 900803498022609030)) (lf 93696104730989123072213014) (lf 1876069) (lf 3391859)) (node (node (lf 12416393353) (lf 999877188910628878) (lf 12416393353) (lf 12416393353)) (lf 9298023808193998979228) (lf 9298240007367613317292) (lf 9150341751067296202780)) (node (node (lf 122608365592731) (lf 1071953475720052784) (lf 122608365592731) (lf 122608365592731)) (lf 876623) (lf 7852433461) (lf 1080973869248577608)) (node (lf 102266259734690) (lf 14967070875) (lf 140203773386943) (lf 846775148047990832))) (node (node (node (lf 88520417992841) (lf 8191147077034557440008) (lf 88520417992841) (lf 88520417992841)) (lf 3825639449) (lf 7584145481) (lf 756690508969213980)) (node (node (lf 837756402579759250) (lf 8707583863400931000346) (lf 837756402579759250) (lf 837756402579759250)) (lf 1581121) (lf 9372022478413690945710) (lf 9297969753449839362088)) (node (node (lf 432380750814494748) (lf 1071960072789819452) (lf 432380750814494748) (lf 432380750814494748)) (lf 7449747535) (lf 16712114361) (lf 9372063014101892137072)) (node (lf 11142328850567594819598) (lf 1135030266232520908) (lf 70927023611969) (lf 135804450734150))) (node (node (node (lf 10537345171) (lf 999873890375827464) (lf 10537345171) (lf 10537345171)) (lf 105016045559963) (lf 1925227) (lf 123156846215264)) (node (node (lf 103914654638235) (lf 8117360113933724549152) (lf 103914654638235) (lf 103914654638235)) (lf 141300197728433) (lf 62129722499121) (lf 9150611973642008690728)) (node (node (lf 6711214114) (lf 1071977664975962182) (lf 6711214114) (lf 6711214114)) (lf 61578087612488) (lf 68727732019293) (lf 98415418146824)) (node (lf 131404458745999) (lf 140202699579551) (lf 141304224751809) (lf 129754385449040))))) (node (node (node (node (node (lf 548871) (lf 130849870561360) (lf 548871) (lf 548871)) (lf 61575939866664) (lf 9371954918370892693662) (lf 9482761497348356702400)) (node (node (lf 12080873624) (lf 8707854069482969071624) (lf 12080873624) (lf 12080873624)) (lf 16845856923) (lf 15906726115) (lf 1008905282241953844)) (node (node (lf 12684894365) (lf 87966299504672) (lf 12684894365) (lf 12684894365)) (lf 7121298999747529801888) (lf 141303419363565) (lf 9372026945722454507560)) (node (node (lf 6912548903) (lf 1071986461069115462) (lf 6912548903) (lf 6912548903)) (lf 186924762046546) (lf 68726792364093) (lf 1062947927477813256))) (node (node (node (lf 10134560903) (lf 8117206978352254140424) (lf 10134560903) (lf 10134560903)) (lf 417811) (lf 123710025212065) (lf 3375425)) (node (node (lf 1261038684137005078) (lf 792711605111881742) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 103916399599773) (lf 68177036656740) (lf 1135039057157390448)) (node (node (lf 88521357615255) (lf 846773492338098224) (lf 88521357615255) (lf 88521357615255)) (lf 3173191301036161646598) (lf 2056371) (lf 8855301948771138011194)) (node (node (lf 3825606697) (lf 9445795936206219739228) (lf 3825606697) (lf 3825606697)) (lf 6376104027) (lf 9335178535360133824700) (lf 98416626106394))) (node (node (node (lf 25290780827654) (lf 720650711867850760) (lf 25290780827654) (lf 25290780827654)) (lf 1564851) (lf 15906676963) (lf 3416479)) (node (node (lf 12416458905) (lf 999877188910710798) (lf 12416458905) (lf 12416458905)) (lf 8523341883) (lf 69826438324327) (lf 1135001674567352348)) (node (node (lf 8191210140627843104918) (lf 8781713125362212110384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1925325) (lf 16980549813) (lf 9150666034429723279432)) (node (lf 12685025453) (lf 68725987057755) (lf 9408965512754617893054) (lf 999897535378866224))) (node (node (node (lf 96766755192968) (lf 846751502105542664) (lf 96766755192968) (lf 96766755192968)) (lf 12953526453) (lf 8121098341) (lf 1008892088102420508)) (node (node (lf 1286173) (lf 999883785980395546) (lf 1286173) (lf 1286173)) (lf 70922862567457) (lf 62129856946225) (lf 8412616109902717845544)) (node (node (lf 8264866511433774596240) (lf 9445732868219250393148) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7449862223) (lf 8523833403) (lf 806229004821676040)) (node (lf 97318524477583) (lf 1135030266232406172) (lf 70926889525313) (lf 135805658841158)))) (node (node (node (node (lf 36286165565446) (lf 140754065293392) (lf 36286165565446) (lf 36286165565446)) (lf 97318390276241) (lf 70925010329693) (lf 3375385)) (node (node (lf 5838659603) (lf 8781650052977196253192) (lf 5838659603) (lf 5838659603)) (lf 68723839311931) (lf 16846282987) (lf 1080969473349779520)) (node (node (lf 990895282853224602) (lf 1071944679626948640) (lf 990895282853224602) (lf 990895282853224602)) (lf 9445602264933327044768) (lf 132507124990128) (lf 1080987067414872160)) (node (node (lf 11745435815) (lf 1062970465587003472) (lf 11745435815) (lf 11745435815)) (lf 14967038103) (lf 141304224719037) (lf 806232303759261710))) (node (node (node (lf 1122313) (lf 9445372551661757775880) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 17248821469) (lf 3547567)) (node (node (lf 1253527) (lf 8781442890692871716878) (lf 1253527) (lf 1253527)) (lf 106115557073053) (lf 132507057823917) (lf 774704908015468568)) (node (node (lf 88521357582479) (lf 999895880608301104) (lf 88521357582479) (lf 88521357582479)) (lf 1646665) (lf 9224480056518695862450) (lf 9371954901322555981888)) (node (lf 101716705222793) (lf 6376087579) (lf 115457138711704186634747998) (lf 1062947928685772826))) (node (node (node (lf 351306061715726342) (lf 8707583853505326350344) (lf 351306061715726342) (lf 351306061715726342)) (lf 1564823) (lf 7449927751) (lf 3383707)) (node (node (lf 405340461017030674) (lf 8707854072781503954958) (lf 405340461017030674) (lf 405340461017030674)) (lf 12953575583) (lf 4649083970763082022958) (lf 900805693018800156)) (node (node (lf 1318945) (lf 999902477678067772) (lf 1318945) (lf 1318945)) (lf 128657491869900) (lf 974935) (lf 9372026976508780085344)) (node (lf 129754989985965) (lf 68725718556701) (lf 70927023841377) (lf 103359462211635))) (node (node (node (lf 1812127763) (lf 74772159971336) (lf 1812127763) (lf 1812127763)) (lf 12953526425) (lf 8120999977) (lf 94569275457576)) (node (node (lf 4093878299) (lf 999883785980477466) (lf 4093878299) (lf 4093878299)) (lf 96718788228421268288241696) (lf 70926084202545) (lf 1008898681950863400)) (node (node (lf 8265006124671490523280) (lf 120952453726278) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14966972559) (lf 16980599003) (lf 806241099449761800)) (node (lf 131403519221903) (lf 69825364451359) (lf 70926620958785) (lf 120958292295760)))) (node (node (node (node (lf 10872832134) (lf 1071986465699643500) (lf 10872832134) (lf 10872832134)) (lf 106114751733905) (lf 70925010329633) (lf 3375413)) (node (node (lf 14429642899) (lf 693632412638461966) (lf 14429642899) (lf 14429642899)) (lf 4575080794195117899804) (lf 1941613) (lf 109960827142216)) (node (node (lf 18144022421519) (lf 1062937480238071840) (lf 18144022421519) (lf 18144022421519)) (lf 811075) (lf 111830139851395718072385586) (lf 1080989266438127716)) (node (node (lf 15503515811) (lf 1071978764487606352) (lf 15503515811) (lf 15503515811)) (lf 14430052505) (lf 139104664527069) (lf 135799216144398))) (node (node (node (lf 39585103028230) (lf 693629114103578632) (lf 39585103028230) (lf 39585103028230)) (lf 16443220149) (lf 1153045214564941984) (lf 3408225)) (node (node (lf 10805780617) (lf 9445579720543152078862) (lf 10805780617) (lf 10805780617)) (lf 139100905906333) (lf 9298240007368016167084) (lf 8264898035527627112476)) (node (node (lf 122608365609119) (lf 990888681219424304) (lf 122608365609119) (lf 122608365609119)) (lf 5436416009) (lf 8389566549) (lf 9298276011418640646208)) (node (lf 101166412513416) (lf 14832853147) (lf 141304358887615) (lf 135800424103968))) (node (node (node (lf 927837190414786694) (lf 792708305905909768) (lf 927837190414786694) (lf 927837190414786694)) (lf 2023575) (lf 7584145509) (lf 1080950779504255006)) (node (node (lf 120409073885339) (lf 9445804900524521013262) (lf 120409073885339) (lf 120409073885339)) (lf 12819226783) (lf 8855513644349823500462) (lf 1080958479844114472)) (node (node (lf 53330676293657) (lf 990895278289190972) (lf 53330676293657) (lf 53330676293657)) (lf 1695823) (lf 2023639) (lf 9150666049822886068324)) (node (lf 61026184060943) (lf 139103053766813) (lf 70927023808577) (lf 12013142086))) (node (node (node (lf 1269907) (lf 1071931485487415304) (lf 1269907) (lf 1269907)) (lf 1531963) (lf 7583899689) (lf 98967590404148)) (node (node (lf 51131384602653) (lf 8781713113267584204826) (lf 51131384602653) (lf 51131384602653)) (lf 141300197744817) (lf 7584194609) (lf 9298167911833444024360)) (node (node (lf 1859747) (lf 140746078945350) (lf 1859747) (lf 1859747)) (lf 62128917192783) (lf 17114816699) (lf 74774777217032)) (node (lf 16040583343) (lf 140202833862863) (lf 141304358969585) (lf 122053777408080)))) (node (node (node (node (lf 1543626759) (lf 6493893499862860808200) (lf 1543626759) (lf 1543626759)) (lf 8855301943827497320592) (lf 70925010214945) (lf 3424567)) (node (node (lf 7895918115861830975622) (lf 8117288046444081840142) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187757) (lf 68727060930661) (lf 1135030261064368224)) (node (node (lf 34636696870927) (lf 9445723845626832846880) (lf 34636696870927) (lf 34636696870927)) (lf 1867976) (lf 2056439) (lf 1135039059036438640)) (node (node (lf 26940786663433) (lf 1153052355081388112) (lf 26940786663433) (lf 26940786663433)) (lf 136353804779672) (lf 9445872513900345131228) (lf 1071955127135223822))) (node (node (node (lf 900812294115631238) (lf 8707556831907562078216) (lf 900812294115631238) (lf 900812294115631238)) (lf 1515699) (lf 7315693667) (lf 3539315)) (node (node (lf 1253513) (lf 1062927584633339918) (lf 1253513) (lf 1253513)) (lf 4362592315) (lf 1957999) (lf 9297915703657241051164)) (node (node (lf 122606218043535) (lf 1153018270220681264) (lf 122606218043535) (lf 122606218043535)) (lf 876635) (lf 16980582645) (lf 8855464086054305038408)) (node (lf 128654538801314) (lf 14698569883) (lf 9445881521099734106334) (lf 98418102419504))) (node (node (node (lf 97316511015049) (lf 8707655911099364409352) (lf 97316511015049) (lf 97316511015049)) (lf 8120639541) (lf 7584145449) (lf 94568470151196)) (node (node (lf 981871590655615122) (lf 792718202181648410) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356260913) (lf 1974385) (lf 8855274917277769089064)) (node (node (lf 432380750814478360) (lf 1153024867290447932) (lf 432380750814478360) (lf 432380750814478360)) (lf 5436465167) (lf 17249018041) (lf 9372081028500401651824)) (node (lf 11879702695) (lf 1008927827197264028) (lf 70926889590897) (lf 122057803939910))) (node (node (node (lf 98966516727954) (lf 1062924286098538504) (lf 98966516727954) (lf 98966516727954)) (lf 12685107355) (lf 7449976939) (lf 131952939237488)) (node (node (lf 121506840682651) (lf 8707655924293503942688) (lf 121506840682651) (lf 121506840682651)) (lf 141300197728417) (lf 8657969233) (lf 8855473075661373751336)) (node (node (lf 54979071377442) (lf 1153042459476590662) (lf 54979071377442) (lf 54979071377442)) (lf 61579094270030) (lf 70926889492573) (lf 74774777298952)) (node (lf 8781505959783715618958) (lf 9371954918371161194702) (lf 141304224686273) (lf 129750358917200))))) (node (node (node (node (node (lf 286739) (lf 135805658841168) (lf 286739) (lf 286739)) (lf 61576946524206) (lf 9371950412022486253726) (lf 3547567)) (node (node (lf 2080579607) (lf 8781641045777941495816) (lf 2080579607) (lf 2080579607)) (lf 9224227824150620029082) (lf 16846266603) (lf 864793392700719162)) (node (node (lf 14832378013) (lf 990879885126320160) (lf 14832378013) (lf 14832378013)) (lf 9445602264933595545776) (lf 132507192107185) (lf 1008911881190768704)) (node (node (lf 3154436131) (lf 1153051255569743942) (lf 3154436131) (lf 3154436131)) (lf 1761367) (lf 114852675792889672658288700) (lf 1112518859460280328))) (node (node (node (lf 11208302727) (lf 8190993954647226564616) (lf 11208302727) (lf 11208302727)) (lf 1482931) (lf 17248821471) (lf 3408193)) (node (node (lf 1261038684137005064) (lf 8117360104038119899150) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 139100906021021) (lf 68177238007908) (lf 1144046256412147824)) (node (node (lf 88521357615247) (lf 9445579739234849751088) (lf 88521357615247) (lf 88521357615247)) (lf 3763487111394867298310) (lf 1859795) (lf 8855446067257749012544)) (node (node (lf 3288670217) (lf 8781713150650979549278) (lf 3288670217) (lf 3288670217)) (lf 6241869907) (lf 9445872510601273245884) (lf 84670381948954))) (node (node (node (lf 42882966872070) (lf 720650712538939400) (lf 42882966872070) (lf 42882966872070)) (lf 1466535) (lf 16443613413) (lf 3441021)) (node (node (lf 12416393353) (lf 1062927584633421838) (lf 12416393353) (lf 12416393353)) (lf 4228243487) (lf 61030076833839) (lf 1144008873822109724)) (node (node (lf 8191210140627843104910) (lf 9445795912016963928112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1794255) (lf 16443547829) (lf 8855464099248444571744)) (node (lf 15906250925) (lf 68725987057749) (lf 2105473) (lf 1062947930162167856))) (node (node (node (lf 96767761850510) (lf 8191201120230085984264) (lf 96767761850510) (lf 96767761850510)) (lf 12416622761) (lf 7584129097) (lf 1134992877669023772)) (node (node (lf 2214830107) (lf 1062934181703106586) (lf 2214830107) (lf 2214830107)) (lf 35737953509409) (lf 8657969263) (lf 8486403086197690269736)) (node (node (lf 8265006124671624773784) (lf 8781713131959281877052) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6375989263) (lf 8255266875) (lf 1112473779482869768)) (node (lf 131403519221927) (lf 1826911) (lf 70926889394241) (lf 140749501890630)))) (node (node (node (node (lf 1204359) (lf 999920075568562268) (lf 1204359) (lf 1204359)) (lf 132503030833321) (lf 53332690051105) (lf 3522841)) (node (node (lf 5838725143) (lf 8781713103371979554824) (lf 5838725143) (lf 5838725143)) (lf 68723570860085) (lf 1958123) (lf 1116998270368809024)) (node (node (lf 1302559) (lf 1153009474127577120) (lf 1302559) (lf 1302559)) (lf 9445602263833815416992) (lf 1153054011731837104) (lf 1117015864433901664)) (node (node (lf 11342766215) (lf 1071977664975962192) (lf 11342766215) (lf 11342766215)) (lf 1108007568553951382) (lf 141304224653533) (lf 98415820718094))) (node (node (node (lf 40134926082057) (lf 5903651732698609958920) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 15101304993) (lf 3424597)) (node (node (lf 88520954929289) (lf 846754799969337358) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472861) (lf 139104396091565) (lf 6420223628153316507676)) (node (node (lf 122606352326807) (lf 1062946276331012144) (lf 122606352326807) (lf 122606352326807)) (lf 5436416071) (lf 8389599349) (lf 9150666030031676768320)) (node (lf 828759099802173576) (lf 14967087323) (lf 115457138711704186634747966) (lf 806241101060374560))) (node (node (node (lf 87420906365063) (lf 8781370829800298774536) (lf 87420906365063) (lf 87420906365063)) (lf 2023615) (lf 135255904018658) (lf 3408255)) (node (node (lf 405355854314045467) (lf 8781641049076476379150) (lf 405355854314045467) (lf 405355854314045467)) (lf 17114341567) (lf 140203907735727) (lf 8855193846986918133790)) (node (node (lf 35736342749209) (lf 1062952873400778812) (lf 35736342749209) (lf 35736342749209)) (lf 1810637) (lf 2040055) (lf 9298276029010826690656)) (node (lf 1433647) (lf 432396697558745116) (lf 70927023841345) (lf 103366106153020))) (node (node (node (lf 5570256915) (lf 990866690986786824) (lf 5570256915) (lf 5570256915)) (lf 16711688377) (lf 6778593321) (lf 864783497096069160)) (node (node (lf 6241361947) (lf 1062934181703188506) (lf 6241361947) (lf 6241361947)) (lf 96718788228421268288176160) (lf 62129856716849) (lf 1080956277062533160)) (node (node (lf 1335331) (lf 122052099571782) (lf 1335331) (lf 1335331)) (lf 16040714383) (lf 16980598971) (lf 1112485874110955528)) (node (lf 11745419407) (lf 3542202753600629358622) (lf 70926084087873) (lf 120954265763920)))) (node (node (node (node (lf 1105927) (lf 1112519965682810988) (lf 1105927) (lf 1105927)) (lf 132504104607913) (lf 70925010313297) (lf 3391797)) (node (node (lf 10671546503) (lf 693632413309550606) (lf 10671546503) (lf 10671546503)) (lf 558481542260146204) (lf 62129722712165) (lf 1080973871396290632)) (node (node (lf 34636831121423) (lf 1071944679627030560) (lf 34636831121423) (lf 34636831121423)) (lf 15302492360) (lf 2056437) (lf 1080990365949755494)) (node (node (lf 15503581351) (lf 1153043558988234832) (lf 15503581351) (lf 15503581351)) (lf 16711868569) (lf 139104664527037) (lf 990890333842407438))) (node (node (node (lf 39585103151113) (lf 693629114774667272) (lf 39585103151113) (lf 39585103151113)) (lf 1098981675520925874) (lf 15504023779) (lf 3440993)) (node (node (lf 12416458905) (lf 78070694854670) (lf 12416458905) (lf 12416458905)) (lf 7084401006900703232156) (lf 8855504637150434525356) (lf 8412471988117571960860)) (node (node (lf 122606218076311) (lf 999895880608383024) (lf 122606218076311) (lf 122606218076311)) (lf 1646729) (lf 8389566517) (lf 9372062987713613070400)) (node (lf 828759099802173576) (lf 14967070931) (lf 141304358756543) (lf 1062947929088426016))) (node (node (node (lf 927837191354318991) (lf 792708306576998408) (lf 927837191354318991) (lf 927837191354318991)) (lf 9076653869361316282518) (lf 6913040425) (lf 1080969471201927232)) (node (node (lf 102815008776339) (lf 720660607472500762) (lf 102815008776339) (lf 102815008776339)) (lf 17114325167) (lf 9372026984762365821102) (lf 6862999535715749363752)) (node (node (lf 288248520107065368) (lf 999902477678149692) (lf 288248520107065368) (lf 288248520107065368)) (lf 5436465223) (lf 2039929) (lf 9150666050922397696102)) (node (lf 61027123585039) (lf 139103322218653) (lf 70927023743073) (lf 16576544838))) (node (node (node (lf 1728659) (lf 1152996279988043784) (lf 1728659) (lf 1728659)) (lf 11585104751533025091634) (lf 8120770601) (lf 102266125287482)) (node (node (lf 6241624093) (lf 792721500045443104) (lf 6241624093) (lf 6241624093)) (lf 106115557171361) (lf 70926084186193) (lf 9371954888128416448552)) (node (node (lf 6778429475) (lf 999920069864292422) (lf 6778429475) (lf 6778429475)) (lf 504455940260085832) (lf 16846119099) (lf 135798813409288)) (node (lf 16040452239) (lf 140202833862815) (lf 141304358904033) (lf 135804584968272)))) (node (node (node (node (lf 2617368583) (lf 6936615357632695353352) (lf 2617368583) (lf 2617368583)) (lf 8855301943827497287824) (lf 12987084341976450596896) (lf 3522871)) (node (node (lf 1253401) (lf 8707583856803861233678) (lf 1253401) (lf 1253401)) (lf 103916399665325) (lf 558507933760831588) (lf 1144037460319125600)) (node (node (lf 52228882915343) (lf 9445732852826087604256) (lf 52228882915343) (lf 52228882915343)) (lf 1867980) (lf 2023651) (lf 1144046258291196016)) (node (node (lf 3288670217) (lf 8707863122861712195676) (lf 3288670217) (lf 3288670217)) (lf 1117015867253129368) (lf 9445872513900345131196) (lf 806241100657721370))) (node (node (node (lf 900812294652502150) (lf 8781343808202534502408) (lf 900812294652502150) (lf 900812294652502150)) (lf 1564857) (lf 7315693667) (lf 3424633)) (node (node (lf 1515673) (lf 1071934784022298638) (lf 1515673) (lf 1515673)) (lf 4362592287) (lf 69826572574827) (lf 1008900885000749084)) (node (node (lf 122608365592719) (lf 8191345257408394657840) (lf 122608365592719) (lf 122608365592719)) (lf 58280156708930) (lf 16712114405) (lf 9150611991234194735176)) (node (lf 128655344124076) (lf 16846119067) (lf 9445881521099734106302) (lf 135801497763888))) (node (node (node (lf 97317584773263) (lf 8781442887394336833544) (lf 97317584773263) (lf 97317584773263)) (lf 4362543145) (lf 8121016393) (lf 810733704497758236)) (node (node (lf 981886983952629915) (lf 846761397710192666) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222010417) (lf 7584211053) (lf 9297996775047603634216)) (node (node (lf 88521357631633) (lf 8707854098070271393852) (lf 88521357631633) (lf 88521357631633)) (lf 6375989319) (lf 1153058410315284664) (lf 9372081032898448162936)) (node (lf 12819243183) (lf 1135030266232520860) (lf 70926889590881) (lf 135804584968262))) (node (node (node (lf 10470228114) (lf 1071931485487497224) (lf 10470228114) (lf 10470228114)) (lf 16845873339) (lf 7315742819) (lf 138550009004156)) (node (node (lf 12684861595) (lf 846764695573987360) (lf 12684861595) (lf 12684861595)) (lf 106115288670369) (lf 8657969201) (lf 9150620980841263448104)) (node (node (lf 6711312418) (lf 1062971565098647622) (lf 6711312418) (lf 6711312418)) (lf 61579094270024) (lf 70926889492541) (lf 135798813491208)) (node (lf 1450033) (lf 8265145767599913156766) (lf 9482770506747171569856) (lf 135805524607056))))))
set_option maxRecDepth 524288 in
private def p19700 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c36d4a59881a0f4252bc1a710e10dce1b98a1912e129560088a2294a70cec4c28a0f12f529461a581c2949f0eec0714a4d827228b250eca1d027203c407688d6943b039407880f701da241c51688d686e70cec1ae8373094622f250dc22f013e01f21b9c37306b2286c0998a1c9497004402a4a1b8676286c251894e94370d6450e83730272286c1708373021e03c419d8a4b0946239a525c339053603340ab822f00d6292604f8080948f033c0fb8a4584ea28f624781cd037d28de24784d6944f0ebc1aa8a4286e70d741ad835906aa289c1b988bf117a22ec46088af146622e419d8a0e86e70dcc50c894e86e70d6c513835906aa0cec51e8a2b06e621cc51b8a21941e21ba1b9c35b06b2289c523835b06aa291450c897914420dcc0fb8059002e276a523c355148a291c5198a1c948f28644c34a459432261251eca271479290e247834c9483109c2014a3f875e100a51ec1ff06aa28d41708207039e28ee02b80591473008c0344a3790e221d443b8a33875e16cc5194a3586b20d6c1aa833b121e242448686950b66241c1d78a338846100a518c33506fd28be0d38208945b01d42d34a2b8046016c0294a299456008c5148058944f28645134a2b83fe01a402b8a29839e081c17182e911fd289e1ad835d130a22f44a782e3129e0d5410381cf00b2003c0088a2701ca03dc07689790b4e239a513c297144b09d4511c48f0385037603a83bb01b9288619c8a1f81ee0f4250ec33b094625fa50dc33b0946242a50cc33b0945285e2aa8551080d28462aa855107f9282609f82d700b11f66066800100691cee02f837583da0152154c1331411058e0b1835106ae0d641ba835b067610241a1834105521cec20b8419130e26243f489830fce243c099840307fe283c2dd838d12a61f640158257018a0bdc08281668fb30d04029805900be016c0e78933141621da39dc2a902c60d441ab835906ea0dcc1ad833b08120d0c1a0834f12ee25e44bd87db0fb225f420e89070266100c1ff85bb071a1b344a584a30bce1cec00b8023005621bc12b80c505ee05ac02f892b13b7067c01a473b8682014c02c805f039e081c49546cd8afe128a154c16306ae0d74460834f082e22e20b1c35106ae0dd41ae833b14220d3c0b182a90d9a22f450788b88d9b0d3c0b182a906ae0dd41ad833b067210241a183410d9a25e44bd85b308060ff408781330272241c08688e301e2128421d831d072a0334035807e8d9b0d5c1ba835b067610241a1834108321a5409984030b66283c4c24695941e242a154c35706b60d7420483430682252c4a888af083216cc50b88fe82c70d5c1ba837306b60d7419d83391432106420483430682058c1e580ef055216cc201869513b6226234ac1330272235a154c4a31309058e204834306820aa44868985117e0bf4099840307fe128c2508579078e10ec34a805f02c60e4c286860482c71cec36685f502c60e8234ac16b072a0c72154c40906860d042d98403055222f4099890a85530d0c1a084090b660ff420184a3094215e41e3843b0552226417e85ff0c020e4c284869514020192154c10f026604e446b80cd00d60c741c983950bfe01fc154808094330d3c1ab837306b60d7419c840906860d044bc897b117216cc201810f026604e448388e301ce0334035800700022864040822f088205fa50cc09f017a00cc43741b982160f7a091c50909ad022e06780d1011606e40914a178266100a50ac5b30805284e0d0820494230d441ab835906ea0cec4d7897e941f16142514a0d845a08ac00a4a0b834e0812504c1f700b1281e0fb8054940b0d3c18c49c986a62722096c12d0262095a202c41906fd100620283470801280e1a4834b07fd186e2a882d30c3517062a885c094030cdc18e49ff848608fc0a5464d884a0f8230bc6170441192e326864a8abf153c139855e8c930eb408f80cc8c5718ac316864893fb02f401d46198c8218624fdc0ef105d27e605c807e93ef153c2af49f58a0613e4276899893e7030c01d49ed8a9e27b231fc0c302cd18462a7827313d908c616b84d4828f150c0a3421784d60b3c10b8306837308ec0dc86108443088411846298aa215a42de46278aa6189a30ac615046112ae314824d8c8218fa0a3c4ab0b3d050e0a1824d028d27c62a285a08c0f181c31549ef8a9e1504134855e8c4f10dc22846178c4e191430b461b8aea1702304c6090c3608ea4dac0a5047626d430649ed8a7a157a11bc227046d27ae05e803e84ef0b0c2b18223844609da4f4c42f13cf02e4083816c8b4f0ed406e45a38b4e145c2d149e58a861694312c52108910c3e11d89b50c490c2e187823f0615278e396874d0bd61d424f0c23f049606d24efc72f0eb2173c3ad49dd820e0f724edc0e501de22544ecc12b13af01d406e430186020bd412b41b784d606dc125830693ab184c0dcc6410c3906ce0d982410371274e19989ba93a3078c26a49cf888227360d1817a9397068c01a49c989120d324e3c483069927160ba852c93870edc296427b84f604a406d49c183aa01224dfc3bb069926f60cd817a9377006c01a49b983c20152138c271036126de27284a08c2b08ec30a89b58c9a186a4d9c021009126c60578256935f1104250407b80f600524d6c5530322095a4d5c2d30aea0a1a4d4c36f00b10bae12c828b05d5) (ReplayFast.packedGroup 6 0x11042534a6d869e299619b831894c3047c023461385fe06a6012802704ad023e5028a5f011e0cdc432408f865a00841888325064e26cc0238035058e023c3e687d1089a06240d481d984761874320861303b1297e196837a94af03f42d34a53865e0dea526c33106f5291e0d189d28b3f150c2cf4a45891e078c0de4a418b0a0f420fcc02b03f2015251dc3b10a5926ae4d58982945329941af83611329275607880ed11b1187e11d862d0c3d12462488a6091ff095c01581ef00b1202e11489aa9013003c02947ef8ae617020f9c1f304ad1fae2da81fb09ad0a1e11482d1050d1c260fb89a88d9b06840bd464f8a42123422884da899f106c1e841db84520a1a0cec1f7091e06f2045c4930a5900be017808b03b60d5c1aa836311620d7c4ab8133145610f4432408b83b600bc1b1835f06ae022c46288c7033a04ac44b80ed06ae0d8c1af88c506c223240958897021e0cec251857f119616cc3ca83550672033c13a828d040e073c267419d805e0d8c1ab808b118e0d84464835f033a23122d6c0b502c9122e061816a833b0cec0ce8a0f118506761aa833b14662022045c1db005e0d7c1ab808b033a043c099812711da03b40ff8339148d0c1e0e681f705bb123c0df426d82d205941368306833b0d540ed8a2b005e0d5c045835f0676067443d887d05ba283c43c42dd86aa28ac19d8a330d9a22020cec43d005d022e1b0835f06ae0cec4cc89950266283c4c7808b01ca03b4384408b86760d5c1b0899906aa0d7c4ca8133145621fc50c8a0f131e28bc1af836106ae2654212801b100220140a6836306720b6c16f828d05ba122c045819d0062027c0838166891723c407e8708887b069c4e941db805e0d5c1b181db116224041af8957087a039407380f311be29344aa443d805e0d5c0ed895906c2256c3e6835f12ae0d8c45887d103fe0cec19c84a3094214cc47f810f0272237c06680cf00de158c2458955021a15f44ae85b3039a1b1c2d6864f0c8a10f431d448b867624042518579075e122c4ae82e902b61024514463b8c761452245c34f0915133e24784db038605d40b9845087af003c07142c383ee123c53941db87ae00bc1af83570676076c4c58a0f1325076e1eb802f06c60d5c19d81db1186283c46341db805e0d5c1b183d7099e0b841b081ff06aa0b0c017835707ae0d8c26783610676202c0878139141e1fbc3f581db11d5202e017835706c20f5c40588ff83fe0d540fb8a3a90170cec507898e899f0cec48a8a0f12210f5e01783d7099d1c2651688f087af10241b1835703fe202c211830b0e12231c44d8067119603c417086630afe0f5c34847098812202c211835703fe0d5438489d490170d8c1af835703fe0d5446289130e1303c4170820702b6073c0878a3a899f00bc47f836306ae0cec38484cf118e202636688ca8e130d7c1ab833b132e1b344c944cf86c20d8c1ab81ff06aa0ebc4ea82e1099e0b0e3fc87fd040e073c1618a3a899f0d841b183570676133c08781390d9a202c40481db11e5133e17081ff06c20d5c1aa833b1476100c366830b133a133c38449d586762454366891891ff00bc1b0836306be0d5c1aa83730ff2264c3fe88c71332245451982c3821e04e447781db81d20b8419c820704120334067815703060b0c0368263047627540ed4373867626ba06ec13901b900be017894906b60d644a6837306ba22bc4a8835511fe04cc5158863034e282c19a8035039e005c4d448ff9296253c19d88ff083228d6250837f08760cb418e4373805e25241ac894d08420dca384c1cd0e110dce017894906b225341d783730af228a61a783da9443027c0b546318c8218c250ec493092214b24c1c1f7146d1a562d98a408c9b0ebc326448b875e29c20b1c48d091614b2017c37306aa260c34a835d06b60d64017816314a628740998a2b14420d540fb8059002e0cd44ed4a1d8676297a34ac9710b0a25b2017c373130607fc1aa833906ba0d6c529869505c203c410381cf02c600bc52b8a3b021e04e450e841911c629140674163917a161445c402f9306058c34a802f021e287234ac33b0d2a241a50ec2e102b500be4c1816306fe0d545148a3505c205741038209039e00bc02c80231441260e1b98a1d069e29b44c189710afe25d4218857914e9260e2bc835912fe15fc4c1843114eb041c1f24a738386004402c4a6d8af20ebc212810707c128761aa834f143a295c4b8890512de0b841b388b7040e08240e78a6d00aa008c537c1a710d9295e1aa835d06b2242445d897f05c2081c10481cf14da01540118a5694db0cec250843b03fe01a4513c337063528761a783730af20ebc50e89710afe29c44ba4a1d869e07fc1ae8a27117a29b40348a1c94db242c1ae88bd06e615e40118a6e944f0d741d7834f06e615e42bf8a73143a29c44604a1d86ba28741d783730af20d5451382e1040e073c536805694e70dcc1a7857903fe019c034802314de289a538c42307b529be170835d143a0ebc1aa8207039e0164536c10f02b629ae20483da944f0d6c513890c94d300440e14a1d943a03c444c4a67840e056c0e7810f00b12996531897306ca25ba531c35b06b2260206fc3bb01bd29860ba81c2942b10ac50a45bb8b76100a52fc97f141e25da510c33b144221ca52ec5b309ad296e1a789dc8dbf0ebc52146db8dbe)) (q (ReplayFast.packedGroup 6 0x1d44fc401d92b2023c4aa801d081205a425181d7867a0f420b4c01d12b2023c3098954803b075c492895902d2023c4aa814d0f9a1f4412f84a709460cf423f848107a20f4c29c82bf0b8e00740e78a3d04ea0bbc05a830f11be126e07c8216861f171c0a687cd0fa20344067811f00de182c31a841e857f25640eb84a70876023c2d18a01008601940e6867e84bf075c492895902d2023c4aa814d0f9a1f442bc857d0af6160c4ae801d07da073c0e881d3091e28f412f847f09360afc07c807505de0bce05a807e857f09d43e687d111be202c06880cf00de01b408f85150c3e255c53f855909b60ee422581db059606942ff855708f1097e04789550f9a1f4419f82f311be03e40e68652803f0eec2ac401d809601241028207003e007415f825f061e0bb2177c925008621940328019145e069c16d8a210061075e0b4808f12aa256417785b501ca03bc46f89d7068e1104253857d03ae11ec4ac81e30af215f424d83cb12ba0c0c28486050e8e1354541c53f086e1122529c00702f528a62bc857d12ba0c0c28486558b6618022dac95505de078c19e86550c0e16d42538657887628022dac0610f9e1f4c2bc857d12ba0c0c284860102d6087c2da80af815e2932303c60710c91956204861307a1181e523894885df07fc0a687cd0fa2128425185330afa15ec4ae83030a120fb419f83150626195432b8515057e181c17743ed87460e942ac895682d3023c4aa895912b605a4087847d07da237c077818487db04ac5404185875628a4066416992b2256c04789550f9a1f440b4892503aa11f41f684a3040a081c52984cb0092012c2be857b030a0afc12f854b003a08ec328416992b2256c047895502d211f4251857d12ba10ac540c957074a2a0a52dc3ab01a228a6004833e9367113419346138afa075e219895c82d3023c4aa895903ae256c23e84a1094615f44ae830302d2059c030809f10ca0064245c03108de00ca0ebc95b12b211f404789550942128c299857d0af6257418181d7060f018424541d781ca25543e687d110ca006402481d705e603e446f42f387560cfc18a80090626034428a862304450b061798612811f0b04047830714f119361d7842514b50b06160808f12b2193449284f909ca25744ad862d13651936160808f12b2193c458836906ce28a44ad42c1811e19341608a79916229ce09989b392ae0d7c4a449ab869e0c7a160c959011e0d9c4ab833b020e0b02326c08f060e1916458864f005e2492183c645011d0b062518579069e1932047c42f011d03264d98958811f032404784dd020e25643e784df12b60b04458836f024e29cc4d5830694e70b0445887cf0fa629e2160c10f14d202dc160806114e529a643285ad8032011a05bc4f5124902a605480b704ad0326217808f12b213d40478959124a26cc06488b107bf017c0f6836f00ad0b061818a1481932564083808f150226cc49280c900c216b2064c8650032011c08f8a28811f0b0406488b1024e023c0ff8107085e2564534847d12b607dc51e82870aee15bc1ef4a69894615e41f2c34f07c90b0621780c91162023c08389590582169e4ad836f099b28ac43283e1887a2522160c3c3029a11f425184a10af214cc16081cf14d2169c1da800f07c20d0402c42c1840e081426682c104be173c2b082ed0c5718ac2c34a6991be073c5348957075a2a0e19f8311129129a61d7836d0806193402c880b068a29a2064c0c904db043c02380211291032621780c8842f01d403f40c984da023c0838a8312b2023c10b895707da256c0ff8107039e28f4540827501920eb4023800101a509b6047804303fe041c432806502d20b6c5174217820e023c21283af04da085c541c20705b618fa10bc425075e2564083808f1506256c1b5840307fe09b40ff81cf091e28f440585a7001e085a541c3af084a29fc20185a914a509b602181ff00ca05a416d820714fe0754201895b059e16cc1364a81945a237a1f6c47d03aa294c024804b07da001419f421792920e1c01085f9064a0cac0e7832d089618fc061803f042e135253fc36b12b6252453ec1d50bf1192608f864914c700040234a5388fa075426640c9821e032408f880b12ae10941d7836b080529360d581ad04ad28ce010832508b60caa514c9570c5a2856278895c9367137c4ad4983803201223f5c36f0585193e1aa805f00ae07b44ad8361129119161b189488c831474327463d86ae294a2ddc357149916c61b787ea8ab30dac50a454d86d616ea2a4c5490ab10e262a683888a97152c2d845af8a9616ba195c31106550c8e188832286530c44194432786220c9a192c31106490bae15e82ea8c5f18bc514463b86de260a317c35714c518b61b58a3280e318b403846238c5a188a307c62d0c1d08ee320823a8c3b1904317460b8c8a18ea28ac63d0a2908ee30e823a80e3182c03845f986c626ca10bc5f9042d16f62a885bc8b8b15442e245bf8aa216fa2e1c5510b8511462a98450889f154c22744538aa6114a1c7c555071d07e61b781f8811f023c4a44a7b885e279a51dc3b31475279e1a783dc811f249404789e7116129e602f842f13d202e417f8165025a00ac0f2805514ef0d041a383dc94eb079412b49e794ea10c4181805f13cd29d6083834f085e0f741f2831f0766167a1bac36f06e929ce061816c94e3) (q (ReplayFast.packedGroup 6 0x48a566c4e509452b2e08783fe959303bc1d580cc958f00841934ac5869603640e14271807600f40c68270958700841924ac18912070255fc43305fa05b205dc0bb157b08cc03e4abb8026070255cc01b064912ee03a827d01c112d625a8345097518e60c681b08c1f183c31c456d802a28340c982568ad715ac2b6834c826307ec098805689570d3c1a642ed8596076a130c5e104c2152425582ec956f13ec2dd4ab5890612e22b4c5690b8129661d28a5895670ebc1b5834c95630dac5214aaf89e618f2556c50706de1352555c441155305ec0018034954f13cc220837b154b0cec2504aa386b613a41bd4aa1888205ea1bbc40b06ed2a5e2168a96953f0f741d1833e916322c44eb4a9d80be04cc0b543ed86d60fb24ecc0f913b1121625d84b70ad61212029c36d0266014a316c10f0c592a6e20c837895330e0c0504a978b1e0f6a22ac32708ba11540bd4a9386ae2a4c31e4a9586da0ffa549c01b064e11744dd4a8d82660f7a2c1c1330b0529fe1b38119009529d6007803e942b0eec0a449bf8906135a4dbc547046d256e2478a148adf15bc0ed4957801e02024a4c3b9076e0282480c02106c6011a46fc9ef073515d62ba82d30b7d22c616880e090cb11741934607877e0ef4050c445088e14b200ec607003a240405080e501ce2a3446f425f88420f6a050c607014222c4011825f00ea00540b7895684bf00744db860712920284458802311be21940868337017a00fc18e80850336097a4abc337017a00fc18e819b124b10ec0bd4865803a24044328925069e28144d5832d087606840bd8003000e184c3e6895b0dbe255a0bcc22f02f126de1a08a650c0d256623e89b690cb0284458860700462192063c0c7152525561d789c883e7014c4aa805483df07bc0f9413f827a04fc12b495585aa29d21e7c40f079d219602e89b88fa7040403a80e08fa301ac003808302ff08bc0bf47cf834600da3e6c1130aaf0eb406643fd805200ac12b426d890e0d32050c0a1092e26fa0ecc351063102860508948831302ec0d440a192b202840108363003a240453f8955150e237c2fc80471522043c4ab83bb07fa01d407180bd039e1f3c3e98a6506820d1418e8081087606241c383250656112c226845b12b6136c25385b304d906262a383ff073a101c213855f04d20b4c08bc1a9007d045605f80ad04ad0286196802106c6007448087cd0fa20cdc4328557008e0c9c019843d022a045c0c4844d0142076210bc101042d2a4e055825695230d9c547c119008d2a3603a8a8b817a01fa544c38b070529fe53f8a04950f00841b18a858222011a0c3c483030d29fe53f8948950300640194a7f865a0d3c0108363003a240402383270222046422688df12ae256c53cc48f030d29ce1d580ef01a107760ee81bc94d315bc1434a2b82660db45154a0786de281a530c267046d1cee1b7873a86470d842268322890f121c242c4850a5928a60e38a449443142c2c784b894370c9c0e7844b09a928560fb81c2939b0d441a649c5877e0a1407049c186ce260a4dfc3fd129126ce0e384b693630d9c5304747839e194e24481c70379193e001817a8c8b049c02c44a986a211142238a3b07c612a41a64635877a14b230fc12705dd0f8613981b0803b007424b83e08bff163c25943e190ca00742ff81c707c2249230ac05502be01622e2c2d30aea1712309c3611365182e0d9866c8bff21944a485ff087a24922ffc949003a12242ff816f037a07841fe88b08bff00741a888650bfe0c7a302c0530052095a2ffc43b139916d62418507096d169e1b4808e8b070db42014577875603421e7c3a5079d030606089b08aaf260c432453b81aa0ef41df89c5038114e61a88447063d125e1a88a6487fb008443281a3066600d21f6c5b307f90f4e2bb828685e7003c01d426d8afa257212fc22f087606020c3c36b137d06162be84f9094503261968a04816f030c020408f8032270200ec959011e255400e80c9016e29e40c3836506d2255c09988b0816f256400e80c9030a256c047895504be02dc458425f830a061e4ad833b06ce255c27a892504be14e20c2c4e506d2249432788b081930324087808f12aa09b40c288b0819300744ac80c9030e02de1ef80b6830f22c40648959011e255400e83ed092e061c07280ef11be01d41e982f310c90f4e00c81a30062286c0c041878932125c23d833d07a20f4c0c388650a76255c1b5847b09ba13c427a895d124a16cc0f184d68a771024206895d018602dc181806102d5061e26e87cd0fa200b400c898314d2073c163855709ae13c44ae85b312ae04840d1818102f600c412d853b030e18522abc01906d6255c4a483e906660c9229cc44109491336233846900690fb64a48959011e2554064801d06220cfc1f68a1485df03e44eb42bf88520ffa064c0c9003b007445882bf14e60afc00e8644857f0074458808f12aa0afc08781858266049c4ab88df074a023c4aa80ef12b20614067847d04ea256c0fb8a2306de28f4008873a857f25640478955003a22c41778925057e169a23fc4db0802112c1c3832a857f22c4177892508fa22c415f84cc85df0f7c02f82ef12b50c3e0f0805685df11f40f08057057f0db4540401d92b20dcc00e425f8afa28a4215895c803b09b400e41698756033a00ec08f12aa007407280ef11be) (ReplayFast.packedGroup 6 0x33a131c36f0aa2154c0fb826281a7004c03580d296df08b4113808096db16cc213860296c7008c38440ab81fe038204ec0ab00e60272049c09316c528962d9863a90130db409c880901c5034e51280d296d70ed41f143ef82260eb41f74ae194a62b82112c3bb04492da613e82b896cf09f40a24b6585da05125b1c2d101ae05125b0c2e904111f4e1da87d296bf106c5aec2e502b52d6e07880f712212d66112810c96af0eac07783d087af04e41eb89a896ab21dc2088870880f15442aa8133080d07ce01581f296a70d6c1ab887496a30d5c1ac8870812f017c0f689ad0262120c1b7850709ae025c10e8525060617024d9c48913650fee1ad835712190fde1fb83fb073504f6014813d071a01cc056809c923f102c20b891e879f03cc1e74b4f86a612cc1a583da95ff0d0457f4b4d8a160db40f6848314b92d2e1ac8b49875a0cfa595c35f165626ea5a3c35b06ae25ea5a2c3ab074a23b25a1c3ad1683044c0674b3f891207840df4b3d845a08a407049a1882610744d04b3b8866059a59cc10f0b520fc259bc3bf0c692c5e1ad8b0a824b12240924b1388262bca4d6c36d0266015a302c36d00b1089603a80e2825b04b4302409783da0dbc241822506ea135c10d821d00ae025c16c826b135902662aa809904ad2b1e2c88568955b09ac0da40af80c202ba29dc34b0a7518862808b0288b710ac310445988b611620a5c43102952a4e1998a92844b07b45564071844a01c2481c1c9120515961b18ac6858b0b142b246ff88621bfa098c36f02612a261db8a88803f04ac00f4a0986da2822155c2ab16252bfe1a484b89587122425c456d89920fc2092c27d1576036a060c07501820be407c84bb04fa07141a58b1503820adc0df8125002208cc2b64abd83c62ba253dc0b5093508c611884d0945b02a455e49f3875e25ae21283dc92d303cc57f4965882e0df24b0c35d1669257608383e492a70404516427b8766028212fc3af04bd040e1da810307c5030607d827a815f030401d80af007903060138025018229340204927838a09e40ef81ba9207122413c81be90d721ac4ae48b583aa081202dc02300b627ca435c86b065e254a435c927120629ec4358969116a016c011805312ca2ccc4b0496988da13741ae837909d213cc4b589690906254c01085f915862b1c02381cf08960fa426a836b12c925865368960924f2cdc4b0841914f621ac54d837f06ba0d6c49388b5162e25aa59bca7b14da21aa59ac4f306f52cce1ac8b3188160de2591c35916452cbe00c8a90965b0e941e84b2b88ae2b72594c35b09c60dea593c311074a0d7c19f4a7b948e254a4ecc3bb13b103f61da80fd14f52c9624481bc87a7016406cc0d907a52c8e2098378964304641b3840f074a0fba58fc35d15352c761b3804696370cbc3094b1988fa137c2504b17804601741ba44d98c82076a269c4d90692134a58ac07501b5088629b822096270994298c545046d0976298825c8ac30b5c2e1454b8ac2152a297c35d0b59098629782608acb15942a54acb86662b2a166c2cd06112c3e280837a811302245874b1186c6286a587c087161e0ce402346218b6e04d4201461d8c3a1882587c06d010e033225dc0ff09751b9e1b386e6961b058c5594b0b88320df2584c2e315f9098e24784da816f018405b41839306060c00c80470066021c1638262960f07840284b0586c22b72227c437089d2c0e1ae8b01866a0dea57fc3ab0222033a57ec581052d2bee00080cc8d2b0dac34a4af981fe037215dc10505fa0aea57bc0730156020257ac40b15e70d641be4af185fa0be42884aef8b0a2bb623e84a295d70d6c271837c86ff14041bf4ae984fa06fa565c36315952b9e1ad837a95cb120c1a98ab30fde0d3250dc02114360122571c2e104112b861d580eb01992b7e07a840f074a2902565c0211586011c1c38aca95bb006c1934a978af2127a2a4c445088e28ec1ed438381e60f4203cc079070508e61a98a96814f140450540a584b60292051c0a70472028a12ec25d0a9115062a08269046d26d61d78a7a84c7098c4da4adb81da11c256bc0bd07412b5600980808eab13f41bf474386b613be277837a8e7f084418546eb86ba0de2373c11f0b5911761a7831688b3117437584590dcd052e05c814a83e307c40fa82568dff042439e464983421be2238c3670c9111ae2828ab48297041c0a542c38aaa153c1cd4095812a00520a5c3b3076a0d1c0a581f70dfe1cf416183d308e211aa39ec59307c91bfe1a583470aa6154426d44718b160f92022c01900890bb616a82d11445052e1d783b505da0d2c1f2858f0b26162c1e984710296092412a8a3b08d605d40f18ad488e7192c3194471849e0b54235446d86ba0dea233c46708d91176239845d0e85116e22d847108ea1bfa37dc35706f51b961a583470bfb154c2a884d08be7006401a42ed85da0f92235ca23092208ac51d42ed82ce0ed41d982fd05da0c0c1a583470b1e162c2fd85f30bfa134456b839a88cf11ac372847508ce1bea372c46b0e0211bc3aa446b88e211dc23586f888db1b9439f873d08da1d1239fc46908e61cfa372c6e90dd611943724ad98a0218f256bc55307620ebc1a5838f049228ec0ba8ad5839a0702161c16705da0b0a569c47d06b60cfa568c4fb06f9126624c833e959f10ec18e41238b66)))) (q (q (ReplayFast.packedGroup 6 0x1e340dc83a70f6e258419787b0874f08ac11481c715810a2e0dc828b00ba1da450680170f620e261988388851706e41d3833505150e9e1458a0d002e0e26113822d0102027c019430d883a1d52036c2fb0b66109c3004009875a044c2098359097e2e3c073800900de01b45a48b4307de0fc42b3815b16462c4c15e85d90b5e0cc4328863107110c160f6836f0906141c26a428b80ba08ac114877300021e240f68a2283731ef40dc8331051506e63de81b9051709643b641b985161f140dc87af0a4a091411e8249045200b418287c30fa61e7c0a28113085a0c343e585c100d216ec33485d90cd50c1614587c506b22a6c3d7428b8f5e0a2c3e182590eda1ef41ab833115350bae1dd8808851710840dc4259817a2dba0dcc7af048a08f41d38259060a0c341458419082606e43e1428b848a08f418287af05160ab433d428b8cca03cc07387c307521e7a12cc7af074e0a2c3dd83d507b21f0c20c80f30cca096434e82b50cf50966113868504b208a4344851b047a10fc22182ea887f14dc30b43d98f5e0e9c14583d50f7608a411383c307b21a24342843f0ac614dc262862b05d5131628d823d0887171c2f089f70d3510fe34e85930b361f2c3e384f70a261a621ecc7bb083a104c3e581b98f8a164c1d781b887ab1eec11482270d0e1a0c345841d0832104c3e587c30f8a164c34885630a6e161c3238643049a192c12e82c50d1e1a4c2d985f50f9213a4346428b8f5e0e9c114822701e210fc14586870d061a2c147841d0832104c34887cb0f861f142c783d907aa1f1c5d38ab10f910a2e3d783a7088610643e184130f8a0ebc17287cb051208a411c828b039a19da145c3a70512089c14581cd0ce9110e11482270d120a2c342443f8452089c330865f0516198a1d4c3b516790e9e0338b4b00d10a0619a89ca815701d414080aa86c3137c191c47d135d05de1a7825f152e117206ec991081e265a046c441174901c6000805d148e2b9c4234001948e0004197832d00ba076443e831d09be10ec23e84a080032b9c52384bd00ba023443c80f300e221f41a8831f089e017443c844d0c260c8c000838701ba00740e586c101fe2cfc5dd883681bb01743bd877f06c20a240e38b3f13421b0426280130a7501c60798070811b01743bd877f13560d3c21d8b1910fa0f8c2228447179a007451d887b01e208e444082e50b56105427387cd16d617c2038c05d0ef21df41b0831108fa2dec59383a3074e0ea41d5887b106e0db403a80dd027203fc071801d04ea16140f084a505320164221843f02ee005c28a800d064a0234038453b888e14ec1428a98979b0db45e64bd183c226b25e7c15500610f8e1a8810b0b3626ac254834707c52f361d7842114220ebc1a98b7504be16541364bcb8272016254ac3bb02722a525e4c42d0b1e2d3a54bc43b152d09ee216850b0b1e08e45a783b104f5292e24489cc92ab09d459f434986da25520ddc27d15d206ec1a48a4a8d8f09d407144c584ea211c43c80f3106e04344058a5b0d8213143634bc780ea02aa075c3ab01d6133a5b5c8370af22daa5dec57f17792c1622683331609016e19b805a97830c445bd4b4b8046283259fc1c7167d12fe1d6811306ca2e3c0048b4b07e212fc589405d804601744fec33713f91f365e087cc978b0cdc0574bc3883a0df25e0c0010c252b9e2748ae694430d241a08a2095cf0cbc57349a183c2194a3a2c41913411d0620d898a8def07140de46e98dee03cc073883888c311643a2874108c21ba24eec35313b92efe082859b17292ef6172829681c3285407042b1856202025ddc2750aed165e0778470890b072c25a8597090925ae1d7810712d527ee07b89fa82db041417c816c93f7160452c47918f1e1e44296407d81f201f2048c09100fd0a8e15180828def27ec42446e18de61bdc2ec86e0831300f40c48040976f23ac56f88ec83cf079c5db4bb989ba087a4ebc0ff13ad274624789d0976f07ac12b44c38bf2130c2b249ad838a26b25dac1e314452ece21383ec950316cc51b46eb86ba2a042d681510dd528de0f18a36953b291400889a8935b12ec1a58ae885ff08a411581c2825b03dc07688ea80a7017c4d681e9085204cc5c2805300560db4054812d05fe2a725d8c05f03c226b2270c57d09c108660f181c504312ebe0e28a44975b004401d4bab8a8616725d4c10717292bb611982568a6302e40838531172913862708aec8a9f153c2a88602825704ac07d827d01bd207e07b881e974f11f427184a2974b11f427184a0974710ec2524ba1966e038a5cfc10f039e01125cec0f3099f15f42674b6b82022daa045c1c30922022a5cdc80b0fd52cb62078b2c87af0eec1eb4b9982161cf25cbc2fd01f6059a5bbc07316ed2e5621783e4972702e4217810707ca059c1558084970302e45c040938126070a5c8c3b501c52e3e07387cc893312641e84b8786b62e1a5c6c10907c92e2e114822b1445033600380cc97130db40998058970f11f426544d9901613625c2c5550aa210025c1c585094d2e06083807e947b202c51e42a986da0aa21bbc35906ed295e0938a56873f153c1cf45318a6202125bfc2e312312df608980e902ad2dee23e8361067d0b3e16785c2961b162c5864b7982260eb41f84b7780ea05125bac07715112dce1c583ec9097102c4254b71821e) (ReplayFast.packedGroup 6 0x112608c8658884b0e9420583d0847b08f41f5433181ce044432c423d87e214ac123823d036a06e4294851b10061dec0d183a70ef2112426f84410df10a2e31c86650e71080e1b68425026628fa0dcc203074e1de40dc847d09ba26ba0dcc1b9049314ac40142038406091c11e81b084070fac0d083eb0a5606e428684dd06620924145801d039e12bc1018229044e1b6c1148227051a0a4436b41b989ba11dc0dc8a1288ef13741f887c10c7a1ef21f5c52b0f810b1e1ac841106f9021e16380870c1109b6223826c807b009c01e425387d6094c1e583c70d650fae37886f507921af21e6cbc7015618d2129c3cd0d6907ce12981f285930fac164854a88cb0d4418f42c58c960b12230c6b70d76119435c43cd8dda0f3437a440386820d0c201445f80e2211222cc9d500390386070846108b2117c23b86fc81c3118422c875708c61c0206dc0e101b51b162c286c483cb16140eb418f80560794028418b831e062a0c1c1830be51f0e061833700811eee3dd8351064a007455789228f77299400e88531526248a3dcc57d14b11ede0108b1a82bb03cc0ae47b38c36134a312c1e305b9062e0c58014835715c42de409986de271a01dc0c3016e06b40d5803b026a04bc04c839f149900ee0618061170a05ac160803a837f12240df45278a2e18921e0c5270a420f023d8c9e1043d06be125823f035d09b64a4826c8f5f043c48047ad834617ca3cfc93d0f5a0d443cf89468f5b24f45328861152624ca3d5c48306d627323d0c41909e628c23cfcaaf12651e7624783f48f37039c238479789e62bd234ec5a30d391e460b183f483f707ec4d4478f844e099c12b478d8bb21d4a045c28501150f7631c89df07ba1cca3c4cb8900d118e62d4863880030534000478583ee2a72092c1c902491e0e20c891e8f0301d4458409d804a0272335c48f0cd5101e1b684068efb012c3d947798a561fea23fc36b08fd0c96192801c8edb15c41a6476986b20cd454d4547866a2cca261c50115e90c964a784c3064a1da21cec3bb02721a52192c33714da02f45008325021a01fc042800f0a8e298401f4325940202f419b835700ea02042a38541046e0e74133838713d6005c19783248987253c3b6895f065e2a4c434805b116600841ab84c3008e0c941bc837b1666259c087838708121374360836b1406286a3b6c94f14da1da654988688ec302e424d475f804216cc1b584d108960c9a002c367067e001454846eb89c62e1a091c36b024504ee09d828304491b063758963092e1b02375c01d09e618f44a646c190ce1b0400d894c8d83007414088668d270cd45534689866a2582343c3c515d51a162748b028ce30dbc33846838a4e112233dc2e910d519de23e8acc8ceb13fc5b04671940e123c0fb8011069a015c06c8a228cd7071455e4669866e00ea332c3dd13be198e1ee86628c7319944ef83dd0c7119962e885d90b961cd2331c5e50ebd0f762f585d507b918e62e885c90e610f762f0875c8417082c31c43bf876a04041ee40ab877e02aa151c2a3020519864db84b2855727a408385f105562e5232fcbc9088e111451d82388cab0dac26d84d50b66144a06fcb5901bd130e261846c884711f42728a0e87db108c1d783ed07162c341ed46518272100a321c36b150118c62158654830b061419e8b9c8873065421c845083af075c25242a3821601d415187d28c5718ac31887290bb21d42318c5d70bde1cda315c5eb0bd2174439643f5869e2aca1f9c3f507e60d3230bc3530b1e11aa309c019163917c608380b9010901f6113822d016a01f22ddc35d130516be04f80848b270dac52e45678b362e3229dc48306a62aca295c04b01722dba24cc04b071302d45b742ff895a19ca124c48905fd06e60e78b8a8097283424c81b900962d2c3c2801707121f820dcc1b909f6012c29d8567065a09241ab8ab706fa1da420c8b130f021e0c1d7817706da11ec25542498a56012c0dc81ff0a7601a411e8247035e13ec3d882490ee62c4c10487dd05d20db43f3842700aa19c400b8bce8acf012c0dc84fb16521bec26287e28a772d2c025452b837213ec0e78a12898b08ac114895a809706e424c804b0f3613ec3c6878f156e13143b0404b8096073c24c81b9045608a40ea852b09f6288c17f87b908f60d141a5835d09462c2c1be857914d62042295c22b0452288c40a404b893206e429587b70f361404025452b837213ec509404b86ba012c103815306f914961b789a91472015a24cc1b9045608a424481c307ab073c1d4c50114250cc60e4828b845608a45604249833e1dca0dcc1b905160ea412483310a5214ac28d852509321e443cd84c509c60f52262c357161629b43cb449986621e6c24c835b07a912663b08443866a2cd21eac3f10f390cc6198835d022212fc023433188860c44010849907aa0cc437543d58eca0f543c24499888600841ae804708860084188810f023213141ea8a6d0f560cbc58f43d586ba08a4116824501ca011c548810f0a76038c1ea83a308321264585453b845208b45c8444386ba08a411684bf008e2a440878442898b08a411687ad149e204a25fc0171419110e3d08a4f0fb910fe52880e287e308ac1148bb484930e9c0dc4245848a0924114822d01b6285459e43ef865a07621ecc10f04490f56114822d0f56293c40743a98516)) (q (ReplayFast.packedGroup 6 0x15ae24185fe88f3123c55942dd85ba1e7c17287ba87f7165412f43cb817a01d407f807e81c70f2c0714373871a0272191c36b0dca28420e9c36b0ad6074a16ec2e10cf509860fb81bc83a70dac2fe89c30699012e0e9804b07f629b442241d3809609841fd884503a6017444c890705ba242c27989af094211ec20b840b121e24240f1812284c3012c48684e900960c8c16e890a83a7012c1fd884514da012c30c890d06e6226447b835d05ba242c24789070a020ea40d0844115a2073c0e9840b1212129c10482910caa098422584788c33012c47b8373113211ae0ea83a888bf1684237895886e7012c1fd88450e36012c16e890b11ee14041b9845f00960b7448588f707520684220837715a2073c0bd890f081614940038909021e0e7456483f088bf012c16e890b11ee1404191890c85bb0fec02584971089086e37c8122809711ac025821b00ba0b7422f832f086e13742364437866e29941a08a0113a210dc30c86c913d5117e557889e85bb125c025421b80ba29b424b821b065e1edc553892084370b7444f404b88be0fec197846b154e2134283804b00c6071c0f18653043a086c0b98aac80970fec1978aa7109a11ac22f850709061dac1ab804b03da1bec1bc84fd10a2197c091884b1091117e1fd845f08d50b7645082dd11391a1e19b80bd05e601fa23fc10f039e11fa13fc53904fd11ae55783fb15b2210c24b88fc85bb11f427184a30d0e2f0213fc1c908d6120c1b7809903ee240c16e8b2504fe05d421c852d09b60edc35e475f8906008c1b7809903ee1c2406c8a230872135426d850505b20fe435e47478f06247222fc45f0e8e213a3abc19b03011d5621c84da8c87142432147478f6e206a005c00b02f51ce624786b28327070416a8192852311040d082908e43028418f471b94da241a1bac37500222ebc338471789fa2c0a389c30508722682306cb750141021e043860c8e1f16cc26846f986961a5203cc3b100f11bd632f879e8ddb141432f44ef85c608221fdca4707f6241c1a781a3066a00d400186ed02f50fee0d1833509de0fec553890b0a0e0d4435d889903da0dbc04c89bf006a005c02c8b3307f2242235dc3350f590ef61a885b50a3607b41b78305013212fc2b5862701420944120824b077a1aea378c0f7148113be116890c87f70cd41fd4291894e0604148820887f723dc0cf802d07f601a401a80170032281c44c43fb91ee0fec277890c8ddb10ec18f445f80ba117c42746e980c6197236dc07500291b260c8862681d30b9407486c88c3715d453c861a8daf15d429d861a8333099c4db4195832a066400a46bd8fde1db42e0437f866a0dfa29fc53f0639119e233862701c10f161e28ad28d7705141fe458783860a7c0de42218442161a190c3211641158e08285408417082c26d42bd85a2070a146c929089a24ea111c563057a0a34111422b8a1208aa35ac33715ad198e2ec86628593173416444d98a7a1362359c3630ebd19961998b2a8cc71374331430981ea2d7a166c11f07e10b2e07f810106120b341658b588ca31d1c2fc464b84ea2d0a136c35104d9183e1a283188147183c05142b983c60ae2323c95713d518ce27e879e89a3065c31384d088eb18cc32387130ba21c3a231c47508c61c5a323c5d70bd21c82319c71b0e3e174c386463181020ac42a04619833211420f5c1eb024517ee1b781f707f9168627288b483eb07d424781c3037a09e40e6458987760db432844d98bf609ba110c6470c32088225cc337007d0ff61fe80588797004c511419789a2065c26b439f887200521bbc4fb0afa105c1e542c5858a18ca15dc555073d0ae62478a230dee13620dac837036a0fc437480f110661d9c3b28a0507c6168441e41b58c6220e407b8833057607240728631107203dc41982bb036a11943b38765057216241bb80a0857311941a88319065a0ae41bbc07713f10ae622383510ece1d94050848706ee12e41b78af104fe0ae21bbc3510ece111c3b28487097213741368377107518d60998166836b06d440c82bb07de11b20dac2bb0c6220e407b8833036a13f442041b58b2214042748831036a20fa250c35d06f90f2e50c8ad0857720f415d84f314e10aee318883901ee20cc1e5857d108215e422084f309422c6419d883f15a220c40dac1c505fa142410c82bb046629140b981b48c6318c4304883c8c630d4c5d4896b0b1e20ec42082c789fa0b1a304ca050b430cb4553456f8e921d2c2f087268a970bf4318452989e229c228dc50715690526121823f02910ac6158807e85470d3c151446b8b22072423544bf92921eaa257c3350f9d126602f8a57024e003c0284477866e00ee214803a887f04041da89530f020522141c1c7144227220fec28303be10fa0c9c19303f90f161e2867682ff05fc04043f187e220bc46c8477066e076455388da88ef236419788d682830e340a043f191ae2a4c46c43eb94461bdc40543d9882e1d521d3c36b0a0a2972137c26f13ed0ace0c5803e81370acc4f8409581360252157c2a70add08f60d58629097108b619a8aa284570c0c3184229855e168203ec47d06d20cfa03dc3eb047a00e624c805d00721fb403d87a507560e9c1f8877910062f043ea407b8f2608a403e877d0faa11dc48083d90fe500e61158227045a28145b78083007201ea23bc4bf1521) (q (ReplayFast.packedGroup 6 0xf64196831a874f1e2402a40d9892e025c06c83a710de188445c43a7812e125c26985910c4222ec1d4833507b2073c1d388c08b23102c1bf44d390421d9443b83d5898621c41ea83a681b3125c26980970b220cd40d180d90be6228a06cc0970a56141c35d80d91175164604b852b10e2215428380d889a7025c26983ef16651536438801f10ed152e33588628a87006454744d390de1aec45c42e98832140c17444b78a8625da254c1cf0e711186280863286e70d641ae88ba825f04bc1b943df8a0a16442a5418b831606c21e9c1f70c76281c4058a54830f0d4c1da8098812f061c0ff807b03a6025a177c41516b90b661b7848303ee136c26a85050dae2b9416c87ea859b046416642278876134a0c3c18714da025a0c3c2ef030e01a404b8129044e06cc182866d0ef61dfc376888109fe19cc25689aa844f025c0cf801b140a0cb401a4187812e04d621783530be2041c05c8227058629dc254831e81ab04d42a6409781aa04a404b807b092e061c1ef850701b2008409483ef096e26c4523883685df04a41e9418788c2061c283848307de0bba0c3c351030e00841b1812907de12dc5478a47108d12de3d6887a88c304a41efc857060a076e1f785f281b30d4418f848306d617f426885b90c19025e24b80970252076a04bc0d901aa01ec0e3809681b304a406a80d907a7291c42b41db948e208a06cc0d50252076c45240d5825203541a88a6501b10d360de84b702de249206ac0d503fe0084021848302520d3400e80f7087a17e40e7849700ca06cc182865b09de22041d3887b152226c442380f9106d0d360e481a10bf2073c0de816f02f610ec23241db96960f7a06ac129092e181c24b83d30252035406cc43d10f103561a8809909060dbc2fe812903fe0c140d9843d0ef618ec0fb857309aa10e413081c303920b4c0ed801d01b2186c1a680d501ee17ec2ae846085d303cc1748a6687bf0d441ef43d38252125c1e98607887a208a1e9c35107a612b418f43d38c0e0d4404c836f090609840fb81bf00220f4a303c129037209fc21e877e869b181c1a644ef89fe13ba2a9c1a10ce50ef600e82dd16fe23e2182c1a30342215a04bc305012e154c1de42318496189c1184641885a1cf231ec0ef0369185e1c0838e8b830d3c53c456b89f60dea1a3c0bd01090bbe5888901068e0bba2a1c3bb0f55146e2dc864085cf0694173820889a70d4c282856a88ab195c5c1445186a21be21efc26304fe1d7a1e0c48903922ba213fc35104fd0d5e1a88a26865f10e41d580d30029074e1a984830a0e078c0e389b3164a146c30b8543087205d40e941fd86a60efc37d41fb83e2161a094ca930251074e0f1862503a61eca094c357065e2a9c57381fb0b820f04094804b164618f454d84dd09fa0f7c0fe833703b2267c4d2860f0d650f7e1978aa708aa268a094c1290b820f040fd865f03fa11541978aa706ae123c0f18b311116048c44884fd12c907f61978aa708aa2212094c3c10b820cbc5538ae702521154447412995ce0f0401085c1065e2a9c2958337007607643de8011001e269c40b89b10f0223d409481fc878317040fd832f154e2b9c1ab83c100962a6c1ef8451104a22141bd837909fa104c4448b4d1105114602e833703b223321efc67b119d0f062e081fb065e2a9c2958ae70ca21b9422884d30de907e602f8053060a0f7c0fc83c10131134e283835103c6071c10e89b30ca6189428d8763097e10e42bc882709a610941698ac7103d1bd61978aa7105204c602f813088a32094442805f00a60dbc18283df03f2120c4e683c188a2049c1e046e5865e2b9c55381fb0b82194432fc337016e01840618bad0f6d194629586511056221c0298b331119194602e833703b2234a22ac021065e0d5c1bd845502de19422e0c1fb06ae0cbc5878aa70a562b9c32f804b0b821b9442c876f10ba217c1a88b330df2216a372cae7066e07641ab832f161e2a9c4a0863d07b22ccc38d465f9536250424b88588b8307ec1ab832f161e2a9c573873b0c7a137427e879f0b82216442f881d1666289442d45c186a2016c19b88a7115a0c6c59984830dca22a20fdc32f154e2b9c37a81fb00421704197852b06ae0dec22a84dd09fa05bc514878a8b8329b4447848f07ea222c591804b01fa26c441e432781a627e20fdc6f5065e2b9c1ab8787069e0cbc295835706f6137427e87c10f1614ec0f68483060a0dbc04c85fd137e112c1d9865f064e170400b82d903f51e2e536878b0cbe224a3e0ca6d0ec6197c4164787869e29b45538829111e2a9c3c3852b06f60de427e889107da222c209804b00be1bfc33846f5865e2a9c31e8a6d0a56137428084fd0ede1bd442e47bd80c219a606186688e7722ac02d885c82630f7c39d813103f20dbc0938011057108760e3821c8f6f291410784368f4b017c155478183fe01ec5e24779882e13dc250421d80be2cfc4d081e10022087402a805105f22bfc0938a688edb2e6c31d40b1818a02c447f476b89ee2f0a3b3c10500fd0bbe08782ee874f120c1d347658a06105c2504593891e164a23fc021009211fc480473984ea06fa38dc79f09ba13cc4a1873912891c3e20c804a8df725ac298cb9313fe14c237cc4bf063d1b961b5870e8dbf0db45e546bd87762eca33dc05d110d18661b78a428bff0dbc2cac34f0dbd) (ReplayFast.packedGroup 6 0x279422081cd0e2906ae4ca898b126e264c27a81ab0d8216140dbc1cd0e3906ae4c9898b02c324dc22081a109ea05ec509800702de073c511827504fa29cc47640ed858e171c04b80ed07be05840d585ab036e18a453681b3060a1c120dbc0970b8e0f7c1a6835107ba16f42b983da8357058404b85c701da0f7c1638803100e24ec0d58415122e29b443f85670a0e069c0d9801d0c521c1417185d30dc6136438041ab812e24ec2e383df09de166c00e82e30e4e29b443f81b7034e1bca0b0c0970b8e03b41ef82c702c216ac1a68379081a072c314871f012e171c31483df06a212c40e48357003a21e417181a7035606dc38241cb8b8e0de404b83df09a60d442e380970392007417181ab059e1d7424485df096613043ad4161812e171c07683df058e263c1f98161012e0fcc1a8870d09620c7a0b0c0970b8e0f7c49d874b03b609841fd858110fe00740d381b3055a094a076c0970b8e120c31482c702c203b42d581cb082a07f427384b714da1a9c106884703461c120fec2c70906058404b85c70c5203b42d5859b09ce1a9c02f81fc8397025c273834c81db166c00e80970396105448b80fd11e203b4238821d1191072e2cd801d012e072c48b82e5042a12c44d5421588ea136438341cb847a1364177821108e9058604b85c7090618a416381cb0b56139c1a686a7081a026410f887903461c1410a861102c1072e04b85c7090618a4163898f07e60e940e58097131e15e41378383122d09be11e84d908e908f604b85c702c20bfc30880610dc2068c43f41db896a111c1a885c7047a076c130826f051d076e25a844706a2171c11e851b03b609bc27643dd8b8e1d742f385df0e660f743ad44838a0a16ac1a885c7012e120c27385048a370d442e3823d096a076c3a984470bba09bc3a84505812e0b1c40381ff00f61414283c3510a922d3a282c2c7012e263c1f983a509a6072e0e5846100390fee2e3834d04c216a41fd828e89df171c3a5834d04c217241ee87488907071c24144ed8b9617443a743dd84de111c5a7434d8b8e0f72130c5c704c20d32269c3511585076e0ed878d0e551306223826e897f0684571428b8096244a0d5c5c709da1ccc2e185c503560a2a25bc353012e120a242c6a70ac21a02045cba10026022a1eec74d059e18a4130c3dd04c10a2e314823f0cc20a2a241c23d0e3d087e030821f0d4d11862c08a1e84ff17142b081be843f01842e382cf0b7a18a42b0851704fe157c10f4451867e13044c143fb876209ba1fcc06503660c1433943df88c20f7a0b0c62b02c20fe42f685db0eb50fe60b0862b0e66174c39743f3931e10344ca43df89ce13fc49d43dd8b8616f411f851713ed0f662138b72848f0e2c12342ef87b20bbc35185d30d4d0f6634f869b0ba21a62165c36b0a350afe07c82ca8117148c045424786da0afa0edc5e503b507ce12381f287670d4c1fd43b1866e14fa045c51d01150ea604b86548567009c15941f384a207ca1c0c0f70d890dce1b9896f06ce22da1bdc39915ee185c04042bf82660afa16cc04b12090a2e171828a812b0e0404a838e813302641bd83a90e82244a147c74905b21d2a13fc28f04fe17942f586a884ff1a3c2ee869081bb178c13f40998132037448c43a9882a1034488437b883a1e0c208891a86f30de42068417126d0de649f841112690d363a6874b0b9e1c9a17fc68b0d32176434f42ef8bd2175c35542d98b921d32147c6a50d461784346428b8e4a1c8c147873084ff17a42f7873484c315bc130874f0bd61caa130c5e50bc6177439441db8b96178c396412d825a00720c3c5b30856180a0b0c62b13c61d242ea872681b318e414583dd0cc6177439b40998e8a1d1a04bc0d9092e025c43687d70faa068c17781b3125205844b68099116e019433686ed0be625d419684ff05fe117204cc353012e068c241818701320ecc16c81f70872098451181c9050e00743b6850509de25d20b0c09701b2125c43682ef0366068c0b081db116d058604b87d70faa09fc1b7809710da24a41a881a3003a03dc27789750a0a058400b83ef13b50bbe06c8497012e21b41a885070346120c0e381e3069908060828a2c82c319c40fb870900d2185435781610402282c35c81cf0c29080610086b0844f160418482e5021e1b1c14b41d3823203c417740d9892e025c0e9877701b214ac1bc88550a0214ec5a8837d0dda2d520e9c33501b20dec1ac81d3044d0dee06c809706f20dec29d88bb0c4224b21bdc3530a56025c04c853b07660ec43ef872086f303640e9c52b03a5089e0d1837b1552089c230433993b206d218dc303167503a607783ab0fb10286050846481b30c6c04b80d9092e21bc074892b0fb614ac1a883390df225da19cc35903f30cd458740e989060dbc28381ed09ae1f6c2958351139a07e44bb84b7151a2d3425f83f3076e0fe4471804b12fa16d42428057083a252c086821101d107e61a8852b06f2104c0fc804a86370f6424b80d90e260c6c1b78097066a068c2288419082e012c1ef83a9161e00d40e78339002e19145c489a911ca043c07787d887bf24b43cf813307be007c282876c88a30dfc29580970f7e114449643d9892e0364389854706350de61ac833506f10c6e04b831b10a90f560fb836f09ae2ce4292431b8eee14ac2808af507aa21c41a88877097e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4497842b09e6074206ac11d0146072c08e829d01aa028a0c4c0b5066e1ad434382f30ac6020206ac7bb02520354498812f89e62bba08ec0a3053a047409781050311069617b82f104ad062621486b513de0d1a097c129031204bc09481a48313062421584fb03a1081e5318ac883a302d4082833700fe183c53a82590e161b0c1e4870c825f076c4bc411d81460a74094812f023a028c094829d034b193406a82e312f50476051829d023a0626094812f9456035445e846b130904760518129053a087c27d8a2b01aa22bc017895108be15aa051c4970145046e27582068147028c08d8a6d1269046e051812f053a28ac08d8269023a13944ac85a10876066c0c4411d94da230a08dca6d131d028e097829d1456028c3cf899d12ea29f446540a3825e0a74051893b127224a41888a2b114a276446e83ab00f9028e0518105003a04bc14e8a2b04e628ac1f3814d1002266440289731192276416788f1023a046c1d586f10bf2107c0e88637047613d416f81a50411028e051829d085228ac17e863f021e0bbc494890111490bbe097829d08520bf431f810f14560b3c17188c7120225c2171c65712b10b3e4b989011191028e14e842901860f9c0a680a3003909ce2118269918e29f44b840a3805a03dc0e680a283e30d8c23f419186960f640b140a38d7e1ab4051841e825f0a7406ac12f08520c8c1b580c3091e0cdc53286b506860e2406a826904ae07c408b819109a909a613482730c8d08d611a8084858f04a44bd429d892e006e013801b051f24e40e5c129125d058626684a480370a740b0828f0036009c3cf82c70252072c0ed892a839704a442a804b00d20d642a18af51146138c0e58930858f0a3c0b08027025229b43cb892a853b0b1c0b0828f004e0a72163c01b004e1e7c148c105016a10cc19b807f012a0e62147c28f02c2009c3cf801b0522076c47c8929058e229454383cb11b90b1e0118337126a23e41e589eb140223740cd843b02260ab65298ac8851f009c14782919252215c1998290851f009c00d879f02c224a421980c300b6229401089b111ba1ebc5cb401b804e1e7c0b0801b051e0a7609483590886215200dca6d00350a3e00d828f11f229b4034892910ae2cbc452834f053a237421683be853b0eb43388bc112750a3e5368857051e24a2148c857060a2aaa147c7bb01fa237456d8b05114a0a3c49d401b80360a743dd829111f613cc589401b803604a43dd82911255006e3dd89350b0a0ab402d8857003624a215ac4df15dd006e1af801b0cca274c1998865094d0ab63dd89350b0a0e943788409114a0d9c156885700ca07340d1860a85630ccc55c42ad866e030c500839908760e1c2538a3312510a763dd893515be23e2148c3a508161bc2147c1f7147a18ea129c4f50521085619a8b2281f310cc07c8164804f094c5368161004e085409484c312f1094e10a8161004e0d6409481f910e5088629b8220842b08541478026842b094c013816109f60d641be80c300b629b4094840b035722e40d5897b091e0852129c02704a60a3e0b083590096104c5684253804e094c094816106b207e443b4253804e05840d984fb04a61bfc0e681a10da909c608289f884a713ec1ac812915ea2c04437402782c2009c138825312e224540d0865706be05ec001800702de2a3c5c788c711de008c36d4271804e0584129897100b6030c46380211362126c477425392e210f443e423d839a182a013c4f504a60c140d980270daa073411e86ff04e108f6129823d04e322045238974847b094c0d983050daa07340138433047a0a3c138896c851f10f443c82718dde0f241e386b9056a1c0a137c44112b109660e682b1020a004c042826704b1098628c868284b306c40c6858684a7009c0b08a7b066e030c02d8a6d04a610cc35a839906f602542b1807e84a72644465859711e508f60d983050de506262208648804f13d40138069036619cc537802700d219f40b08189087a22042168b990399062627a8069047a06241fc423d90da08360d381b30ce506261af843d108e21e4106840f074a11ec23e83d510fd024e0b781fc804f0cdc0b08a0106320d041a2809300ce08f411885fd007a13541388067001e009c0128259017a06243c78080807b189c364803c847b10ec536833709ea113c34b86a1047a256448b897306422322049c16100460cdc18c83450682094c0fb852509aa10e4049839e84a7280427a8023066e0c641a1843b13d6066c4ac891702f62b8c003801d09762e3c478423d86c2263a106cb2710d9072e2478a0703ee16c400880290a4a2d9c5114095802602520b0c161039604a449641cb82c208340b081cb043b04a43498870839705840e5821d0419087e27d8454843b04a402d80c3066e183c45d821586ba13ec2508a1303fa10240e7800302de06f40e18047039a0a94087829d02cd072e0b081cb041b04a44bf41cb82c213ec0e580690366154a0e5c16114da072a0fec1a11541076e2168b98839713ec025812912ee1c3c585833b146906ae272847d03aa0da44ac85a108ae132a0b0c99302c20d844ca414b8296290a0b0c993126e05841a784f5132e068422081ab14da0fe20d5c36f03ee290c1d1814b076a244c29288ed021e039c066c0cd02f505860b08361132505860d58995131624dc4c984f502c2) (ReplayFast.packedGroup 6 0x7e0048129036e04ac05384fb1616012c10a84090816105c43888770b66007c2b58835065a05dc4108207021e04ba0bbc009014e06dc09484fb1616012c10a840b10e215ac196812b082e21dc2d98409026604be2018318825704ac0048129014e06dc27d82cf104216844ac846f08d904ae095835b04b104ae1168009025206dc0ff80a7092a0964140812b025e0864438412f81ca04bc4da886e825f03bc19c412b801204a405381b70ad62e94196843b025621c4205845d10dd04ae0538009174a13ec23e84a30a6615ac19681b702521dd43b8817710de04bc1e2857b10c60c5418985150c4604ac41a8a5b04ee087a140c22d001204a405381b709f62114387841310de04d44384259836e0b3a116c1b716a6085210fc009014e13ec10284570dd508760db87770ee6104c20e887107da21da10cc411019107e613e8a22836f1a4c0534135869e0db41d7825f095615e423d84a2814f029c09a8129014e025c43a800907de1d0a053c1b7001204a42808621045a2c04053837f050212bc5178259130a0d640e78155002e25fc4d48133009506de04b8009025207fc0db8501066a188412c81f91416276c1aa862f039e005c1d34215842a0df2106c1ff041908562808008836f00241ad81f8804f07fc26e8503004d06360c683fc82130bb415c40c98a1a006a004c009056e002410c8009036d01b608489f2801301b400480c9042a025c3048134842b01b400480c916a60b3c2748a5f140904d60948872819304a44374009819204d4094809700da04c4025869312f217fc4bf800901d2239a09ac1290192025c0368135042a012c10e8129012e1a2419a830d1646261c4bf862d0a5d085609a81291172012c1ae8129012e25e42dd85ad165e1dac0e7810f12ee086c4be4135826a085404b8129043b1a4c45e421586ba03f41a78129012e16b434488e7023e11e44bf4135825222e41ae8129012e110c4bc40e9869e0ed430c40c980da01ec06480e902521e940258135045a1f9413d8335061a262209ac129045a1a4c4c240e9968e04a410f897a819301b406482ef026a03a409488bd025222fc1ad83af05060b8c58040e9826a04a4074413582520ebc344822d130a0a0c38b8988819301b41778129026a0324074c361117d032610e80e90096032459140e9825203f407486e711d103a607e81290dce03a209ac129026a08b445f413585de0bc409a8215009504d60948685026a2612178c1290d0a2602177c12911721a144bd42e389d213f446a42df8862163c4ae41bb869e0efa036c06d03760ade0948854837701b40dd82198252025c349892e837701b40dbc129045a24c2046c4dd09ee006a036c06d02520adc046813100961c3c07981bb10c6152c41a82df16a2025c4398643043206dc43b42df8376152c41a886301e60df410cc09710e613dc43b82fb09ba07b40e282190b261e140cd8871021e0ab424e84248377025c43984f30371023615b8875037620d417182b7011a03bc02f83ab00a32cfc028827516e106ee16f81bb05c50b7e43a886305be04bc43942df85be0b8e387887516a6074216fc05f024e014215bc2b705be04a441082e3082e102c178887685c720d41ae809710e6165c438837d09ee190c43b42df82520adc16f84170e1e102c2a642df856e025c43982df09ee21dc171804b05de0bc6321887085df21cc56f854a85c7025c43982df09ee21dc00f8871074a1bc42a542df812e21cc0dc854a856f0b3c15b8129011b023443942cf825221d215bc3ef15450a76279827386ba2c2a0d5c0fb05f2071413e8273056e15142ce8493035501b6116806c852305d40de427381f62da2074c685112901b6036827301d2012c094807b05221e844c2429182521f943b4898106da04a43b4898108ca2dd4136406d84e61a4c074804b0e1e04a404b876912fe0a4447383ab00da0c942308643130d01b604b81290ed225fc14888e716ae15e40948097066a0c34202898709ba01b2148c0f3025207b41b7809702720eec02c800f073a261c57c8227064903a609880e88377017c0f081c5037501460f089a100220142074c3350252017c0d1829d11d203a40878290853b017c09382918502005c58342738d7604a4349825884d304a412cc8bf012e22f2002c3a5000908ee2e281bf838e06fa10fc4e91601082e20c81d189d20df20e5c4f302bf11045528b0a81bf0eec06f40b5959e129a02dc1cb092e057c02d811d085614342d9836b0169072e0af805b0522047205ac0b5066e1ad43b3860f14ea28042ae8a83041506e6507833d0de106265678b8282bf016c08e815f086606220afc05b023a0cdc0618433057606e453286b506820d0c50085f50aba072c22d8403022e057c0cc834683970cdc35a854106f506ae55d89c4823b144c04b8510814711045c1405b892e06ac1478a6d014604740d5805b025222f43b28978823b028c27f8a6d0356263405181cb0b8e0c942c0811c835729b40d541b78afa28641be41ab80b6028c0db81ab0252228c3bc892a836f29b405184f1036e028a0d5c1d101460ddc0948a6d00b6030c0d541d1814613e453681b7836e072e19b80c3020a0d1c500807f045e10ec3ab8a74836f171c00e857f023b168c0db40d5825222e2051c49701460a7408e864d01aa04a449540d581460a7408e879f01aa)) (q (ReplayFast.packedGroup 6 0x11c412c442594020cdc05e8075079602040cc89eb002e2a42049c09705fe19ac13e82b70126288a211c66b087a0ada20fc32d0f59054600c816106760cf42d686f102a2068c018441d804226c220cc0f11779077e267833d03bd105e09584110629085e10b80ad087d065e1c68196858b0b1419043bd86160ef433c441387fa0bfa208c12f02be061409b43dd85b2072c0c2817686030c4c19881b682832ecc0a0869484cf190c2d140bb817a03fc11a80ba8317099c0c541e78afa05da0cbc5b30a120dac26b819703ce0c042ae8b6c825b04b41ee433189ba13e400d422b8afe161417441878456142418181870a7a169424683b902462e7c2ac42d580b604aa122c05b059d077e2be84f1093d05862c28161141d038e13e80e281b713441188568817701d407f80bb048a09f406d8b150a3e05d424882d503bd06d619881b5089220ea205c0e704b11016480821c879b0d1418f43c18e22084439542ad88820ab212ac66b0039093e56781e4832712240e4827d0782064c09241df83521b6a06dc07501fe09f412283cd04aa093c06d412d822204b2047c08f056d024603a89ad01fe09f40ef80db01222c521fec313150e09da1fcc36106290ede523821c848f043c13a80de809b2bec026420d805a0832076c3e701d907760b981dc84830edc12341f3848207ca113c0f5044d0fce0778a5a87db169c1f643ef8b5612121f6c4e10f3d033e18883690756159419f84c71305013602684a9019d0b36087895305990f76166828a825b04641344009801204b2182c00906090ef600483bc87b300245a2428d80120a321eac00908b10f260048bb6878f00245ad43c580121e9a1d8c0090f450e9e004877a871300243fe4383801226621bfc0090efd0df600487a886f700243ff401d801200721bcc0090fe50dde00487f486bb00243f8435b80121f521acc009122d0d5e00487f886ab0024406434d8012201a19cc0090fed0cd600487b4864b00243ca43218012107a18ac00910f90c4e0048970861b00244c943078012266a17fc00912290bf6004893a85e3002449a42ef80122632174c00913210b8e004898a859f002443d42c780122652160c00910fd0af6004898e857700244ce42b9801224da15bc00911f10a7600489188507002448842818012225a13bc00911dd09ce00488f084d300244764259801223aa116c00911e5087e0048836843b002447042198012237210ac00912e5083e004896e83a3002443641cb801225b20dbc009125106b600487d682ef00244ba415f801221e209bc009110104be00488468257002442b41298012232206cc0091135035600488c4816f002446140af80121e4a051c009116d02760048822811b0024463404b8012232a01dc0091149009e004805b11f100961c6813701390026051803b012e012c0578027004a04a4046800900b61c3c579897e815f0094094808d0076025c497404b801200ec04b80af004a04a404688bd004624bc02d80a300960dac17489870b660cdc213839d11ce280418c843b080606840878ae0814704a4051808d801202dc011802500b6012c046821509f604a401d81b7135e06840fe833d15c607dc5b1816f1296043c00a895b01a609f447140b78012009402d804b011a085409480af14da22e2046c0250252002402d804b015e00ec04b88a3016e057c26e808d09ee28943cf40b7804a04a405b800881870a941a340af815e009401d8097025224bc2808009004a016c02580af025200ec04b8a6d04e625e2057c0af036e0d7406184fb094207f40d080030412054c02340c3825200940e5892a816f29b449540af8012009402d804a804b002402e8025007602bc25e8268815f00ec1ae80af016e1c3c1be84dd086e002205bc0090076025c0128129015e05dc1ae803906fa13f4097898681470024051803a815f04a4004803b004a028e04b8a6d12f1009605780250146072c02540a3814600ea057c0af0012017453680d4815f04a4279803b004a2ebc0b9801102de082c0e28009007210e4057804b08822a9c0bd84a1065a066c231841d007e14243f480c6815f00ec01280a3975e00443de8008804b04a4012800900ba13cc05780a3115d02be2798025001200e41ae8b0b0432012a012c025009604a401d800900ba13cc53688b90942104c20e89770c8625f2012c21d0012018401d803900ba025c19b8a6d018619a405b8799175a00940d680af0582079c0958a45144610cc10782d311a2168c0e880d8843b002401c84f304331284204812a8417071413c862483a30ec42af41b794da002201dc00914da00ec16381b70252074401dc009092e04a410580090076017402d804b1262261410ac4fb02bd082e1ad80090076017402d820b009500ee094803b12f600241b0849712f107461b08978807700ec0dbc497001104be219812b80c2030c19b866905762eb430780af0582077c15e8306807704ac025800900b604a409789850252002401c84f3154e2bd4196803b130104be095804b0012016c1b08129025e05de0048039081611dc4bf412f86b60742095c12b025222fc14e8984825713a458b40a78f7a016a00fc5c70035002600f833b0012029c27d89ae803f04ac0048129014e06dc00f886f042a04bc3ce8b550dfe094c431412f842a06dc094801f10de0d3c095821d1089) (q (ReplayFast.packedGroup 6 0xc3401e86e7062900f602d8061012a0414343400d8066025c001814d008600f402384290072021c00e80b9014a00bc2c280b5001a0194182823c801b007400c8009012e061c0f1800d0a5205da006c48f062224040f8880b144605bc56a800d045e032c14c40b58882129c27884f5026e190c16a40a7865a0622052c3c50762087c10e808986c60ccc0c140878006011c2148b750172041413882c316de021411a801300e608cc0b181fa805f00bc01cc05b007211da023c03d0066000c0a68047003a002404a80a706ee0d74167826905c6006422081a302c200c40c082ad02f60cec04480a504b605c40438982814f000c023801d00662b6c1b38095003a05341e283b1043e00644c18431024211040d18031030205ec052825b02e2021a04ac0b900b6018419b87c314020bcc0cc8080808f000c138800f014e011c1678a47041d011e023811f06ce000c138800f014e00f4103802f805e057a023c00304e2003c0538077002602e40828085046a2dbc019826906fa087c1b381631306073c2c34045838a189201ec79d007900fe08e80da807b00cc0018043085e17c405c8107170214c4320809511bd00ce3b08002805f291c0e54003805e0b640178033056e000c01e402f812e02d418980b5005e000c08b80c7008e00fc24785b306d6074410e811112d2011413a81cf0eaa288a023c0b5008d031e05a8033036d02d60178003006602d4543843d043d02d65438218805f02d404b8313016a045c1dd80030066025c1b580c7036e00fc2d98695021e07442d68045039e123c2c984db09ba10e40fc802e807f0f0c00180330086019c01f8410818f02d4023c151022d00f621e812e800700cc0218067012e045c19b8a6d000600f416c81cb036e0c4c10e83dd0222109c564806b017a1ad415983e1008100f619b81170066010c033848f0bf2073c500803d0751000e53681170066025c1dd80b5036e0c4c1ee8695021e13d40fe8441154a000c02340b580420d8c08b83bb0066010c0338097008e043c34a85f9039e038c0e683bc807f13d408e820c8067048c01983f1022e050c14180ef012e0bfc021803f036a018c04b82ff0c86071414e86250afa1ba4153867e807f048c01983f1022e050c14183ab01de025c17f83350c860a742be83d1081200fc08683470a821ad201fc33703fe01ec1058baf02de00440b9831d018e10ec4de803e8067048c16c8123022e050409780190086018c2e082830776025c17f83630cd6007407b85851202260c127810f039e2d6403a827505320a5c11782db0102027c0198031065a066c5dc80b48283048c08b81ff00f61704141809705fe0cd419b8a65068a065c14e857d09e202d2091c117012e010c0a7812302820f0c086819103ae0c4c0dac3c3021a0f54031801d012e16140da41d7843a0444564806b1515064608b814f0282025c54381d704ed05060a0815186d616540e5414182820dac5438259043e10841d78aca828329b40e58a8704b1048e0a7809707fa045c0a781510282075c09181110439048e0a881ff00f608740f584270b66142417d83230c0216340c88123039e01140e841eb81d605da0ebca871202043c2fc81cf043608b42be8b9d067a13c42514141822e053c0a8804303ae08745328343068a03ac0bb81eb0281075e08b814f02a224040878a8701e617e40e7821b03ae08b20a8c1511202072c21083af0216279a0a8c1ff00f60dac087811106fa09641a78421075e097c1ff859907161e420a7c097029e0c4c08b866b003a085c07983c3048e045c0a885550d7a0d520a8c217022e19ac00e8585046207fc03d8151032e11ec5d183cc82a3054409b424f80c6025c0da414f822e08c4335801d042e03cc1e183bb012e0d8c0a783150b5a043c06f869504ea0c1c1728afc829f008408b82310cd6007410b80f307860eec2c28901021e037c34a8275177a0a5c09b8153029e122c0f24231822e19ac00e821701e60f0c04b81ff00f608c418981ad14ca0d140cb8177048f2ef4123830884630cdc08b866b003a085c07983c3012e07fc03d823106f629941a28197060e0b942c08901021e01d405e80df010209d41178294846303cc1e185851202043c06f8275052e054c12741d7883615f432b81d6842f045c33585c1042e043c48081ca842f007404b82ef0776037c34a82e904ea10620dac2670ccd065e0cb86bc82871e7408bc11702860a2c1f8841d05b1045e0a182d90286010c04b82ff066a1df410b8283022e04bc14583670b5a0e940da801d0de20fa415841b588460b6208bc075017a01fc07281168287050c0da814304620b3c04b830d0086085c17180f306e6043c14f815100390a7e03a80ff162a020c14f86e886e7050c11882cf008616b448083728463050c1bc8097061a0ce40218a6d05c603cc08b81b584d22a1c1074117940210ec5328345068229b419b80bd00ea0f2c040801d0332079402084090132019c35a85090aba08c408b4143812e010c08c840500c610940a184430816039459781b488170d9c32c84370815110e08c8367165e081c10f443782160074218c36715b616b410f44258086085c21280f3165e057a212c07502320d9c2058b2f074a103c18a86f1003a03fc03f809f02b1102e2d6815e880b29b4212840501e6102a202ca6d023210c42cb84048863) (ReplayFast.packedGroup 6 0x168c365866704220e02039c14d051204342c28361021e01f40a98b5700e501f60f08297053609d411787eb01060124007860480e70f241398643045901be3218a4702ed019e0228065948e085200cc40f165a0f3c29a801907062b7c00e8bd104e62e3c5a1811300de056c1c2861d044500665968019003a1614029ca470625006613181e117a20714022878504ea043c5a1801904ed00de01081d908ca0cb421d800d00a626840b781a302fa00dc117809f15a9014e52381b680930d841634019891e07fc03d840f15be056400e809f038a1bdc022820b03ba2b5415080188087025c02340218042057c00182cf06fe02741d380430092074402987610172017c03b821f003a27ec09b8b27060610cc098816b0582043c23e816912aa0c52029c003013a07841d2812f008e103c04b83150de200744d680450c96087a021c04300a60124001812b012e0c5404e81b3060a11040fe86d10d6e05bc0e682a512b5014e00180490256010c04b831506620b3c1d2809d08762e0c00e81fd000e05bc4ad827504fa034410f404981e618f43b0812e80870b3c1608365074a07441888043062a11f419f404383a20b04095846503660c1422784eb089a1bf425686d28043000c04e837f074e057c1b680210582010c5ba8049062a01361368464809304ac0e884e508fa012410f83ab17810126001809d02720eec4eb8a0f0039010e029804680830db402b8055021e04fc007815904662922010c00302be0084020821f0c7a02741b6848f03ee010c21385b309b610e44ad827502d215dc087806b08060654313831e8087000c04e81f702be0084020863d012e04ac20b813702662e243f5800f04ea09c4584801c8083000c04b809d07760e7430f84168043000c04b8315013a057c54681ed025e03cc010839d07ae1b7c09b827500222ef45d7801c8043000c0af809d151a04bc04b8315043e190c07581368037006c178800302be017405b401b84de057c24b82ee803301fc042807315d9001650e82910a59000e00d800306d2001400c80430082057c1d78353084227740e883bf025e0084542821e8087000c1b480050032010c0208067043e0124032812b03aa081c0878111025e10a405c816b05b6046a024c0050082019c10f83ab0c7a006c0018369038e0134033807d0082001410f808b101609d400c810f022204bc2148401070e0744010800306d20fcc02484c70655022e00d8005037e073c2fc81d080fb006c00280410392019c10f83ab0c7a000c1b4807d025e0444026407d8036001402081c900ce087c1d5863d00060da400c8043085202e4082804d021e05940b382f900c9019e020800500ce043c48081d080cf001400c8225050a0014020801b00322dd41bf83a70141010600d841f03b1009658281b68037006c0018361000a0c5200dc00300362c14189401b86c2000e0018215000a000c52382c0800b010c0018005017a085419b8a6d03b200f415e8a0107060d640798a87087609cc03a80bb010200742a081e508121ad2002c33703b200f4012801b14da00840028a910505001600d83a5000a2f0417f401b803629b419b81d906c20bba00dc03d0035009624b80628037125c05e801b03fe01ec020801106c20dec1868413004a04ec52684b880c70d84189404180fa010c020801d01760d842094041803607fc03d836105fe0dec1fe80750db60eec09d822703520c1c2ae84270d69006e021805b00ce02f44fe8337001e01040c580808033006c05683b7015a1b9c00c806300fb0d841864063803609a400c8369015a16b403182e303b20cb4067820e80c7043c5c9812c803702b400c83690036007407f827d00c62c5200dc01b00fa0b8c056801906d2010c2d6810f1306169c0e782b906720de425e808b056a0c32045c0750ca614e40ba808a80fb02b400c836912a6018e08785ac803702b400d80fd059a184a00dc761003602b45978282803702b400c8369097a010c1d28b2f003600742d6810f1382169c4fd81cf011e1d84031829d015601f4048823b05fd02ae18882d881230da403e833f08a20bfc264850b0d4d023e03282b70f3e02e407c401b815a2cbc00c83690122023c00c80ad0086019425e80fb01722afc0c983ed003502460568019097a010c060810f012202d42d5840d015603ec09281aa8157018c21a80ab0b7a1a7a048c043012203ec05c831a8183184c05640b5965e0a741aa80c0815b0b3c00c8043016a04bc063801d0196074c002813702be10b44a9843f02020f940a480ad010a162c11b40c7859e02d40978043018e04ac048879b043d032e05a812f003a0b3c08c8430816b031c09583a706fe0b3c3b0821f00ee2b6c00e4077817209c40e28105046a004c03b8073010a287449382330169031e00c8a7d03a10066063800300321b9c163401984e600643b082c715220d62063c003058102d60ee8256800b0da400240a58766121a002c40f074a0464002856d14fd006e001850f00360a3c18681d513ea0fba045c08b166e14b45258a8906e1022e28b8521050a022a04ac05b058102261c1808780e20c4a030c05d062a0d84160404780ba0b0403881d080030a2c1638001041d00e627a83828067291c16c400d833e193c4ed40038006053404b800d07120d5c0198039062a022418940338066025c00682770006)))) (q (q (ReplayFast.packedGroup 6 0xe40f181c30346006a012c64d005d002601283c301262ec45158021001201341b68063077215c44e680a100db08540db80910cee0c4a031c0250786024c0048bb1048228ac010804d0aea154404e836d0b7e282416b801103860d14182831f068a09b40318318804b00242a8836d004a0ebc2558571069e0ebc1b684ab013a0134120825f014a0c7c036859e804b28ac0108bb105e210f40e54009809a2ec408e809304062ec451580210012009417e40098126080c004821514560212004cbb114560c14099842908020e3404d80e5012a028c1258009072a0e5c233400981ca080c099842908020e342c48b85013a18d40d280088147026c0518133085210041c68b85013a02aa051c0e5040610a42c480c50c6a0bdc0044095826610a45c28bb1013a28ac1b681af012a031413586348137080c09984290b060ee42c48bb1145601340a683e709d606cc36786f30d721c14051870301361b640568321058a18dc36e824d055e097411f89ed0e0102b62e985db0e021b8c29e822881471734164847306410136026809d94560e9c049809c812b063412b404d81462ec4099842b170a024c515836d060a01341a18351069e116c010806301620e82031c32d1376018a026cbb11456028c120813308562e14049836d009a0c14056832d00c626ec1fc8094815b14340d98317089e0382051c0a3071a04cc2158b8506da0e4c2ae80ab08b60d0c18c40ab86da23fa051c13308562e141b680a3080216dc09e839b0aba23fa031c0630429028e099842b080216dc1b68b8501610286582843d05f902761248b0506b5024e1548029005600440078a8d02660db4049834306a2101c262819d03ea073410088fe81270db4521834b055200ac546831f0c4e07dc1d4409183ce0c4a047c137008600f414e408d85d615d42c4408b83ee281c02b801100520bb4562814480ef02e401e802102da002403b830302d6043c1b08273034611040664077857605dc23e8311067d012e1b080648007012c0018076810f083c20782d8801b0c6418f832d08760032042c43d0041020e21e802280fb091403e82ce808b0db41b58059007601145828038803f007c097407f812e016203ec05d008901860228039148e00ea027c0450071010e00a80390086007c00e8021062a042c4d582a303b610ec10f813701ce13c409a82cf02261f442ab404380420d4c00f801d0b36040c10f814d008601a407381c902161972023c36f03c207cc4dc808300ad010e04b8039029a011a00fc14d002a00e400f8043003e01f400a803900c201fc17281370a120dbc144814d010a123c1e9876d13a2190c2d8804f16ee0e7a042c01501d200e203fc07d002a03c403f821f0fa6254c0808275021e0a4c0ab822f0b5d020e008810880ff01f400a83150072007c030836f03da110424783f509560b3c1d18113171e2df40698007013e05fa00fc01502560b8400f82530629007e00a812b012e0b04182801e80fb00540104073891e0faa001c0030649016e001828080b3000c094404b800602ba01dc003014500e6001809c804f000c0464023800600ea00fc4eb0411006e0b7817915a900560398a6d00360054500833708760c640ec83410686149c00f804500ba143402d80c90b8e012c04c843517560fea00fc0450046017400f86df039e009c50984eb0071007e00f827306c209da00fc04500ba016c00f835916320bfa00fc04500ba009c0d0804500ba009c33a801e804f0a3c1b082fc803f01145a58023010601f4087842700b2285c0f7855d0d69005619b804516c6043c0fb80970036017402d8015004e0bfc0d082ad09ea0fc40c480930039005604b831d04c2149c21d804516c6043c011801b091e07dc1b780f3002a0f9c2078159013e12e400f86c909b50056022802316c6043c24781f700ba005415c807f065e0ea200ac04500462d8c0fb81a102f606040b7822f002a288c0ce80d701860a1a041cac9000e1b3203fc04500ba0ae409c821880fb0aec4ac8306803729b4022805d00b600b414182f10036025c17784f5088226bc12981a105ce129c24081810cea088200fc33703b201cc536801f071e0e6200fc04500ba016c21a85f7003d01ce1288243008a017401180b3036212e2025c3df012e13fc278828e808b000c022803b00b6036424b808d09ea012c25f801c8097000c24b808d008a00ec27a805b01b2068410289af03fa073c19e847b000e05bc0e1827504fa0a0407380d0808b000c022849701190116001804514da02da022c003066e01cc0798045003a161456f80d506c204a4321804b099e0cf45d1831c808b000c03980f308820d840ef81290096000c33580450c860a041ec827516820352039c003007a036200dc01b057901be02e83c3006d019e13980710439006602e83c3004200dc033807307060064037830d04ee190c0b4830704ea0c24022801c80e70534043406f80ba0f0c010803700ce2f4400e830907060064037830c80cf01741e18021029a00dc033807517a20c4c00e80710706006418683bb044e01ba033c10f03c200b40a6803700ce0c4c038838306de1e1402b81c504261db2033c02d006e0d8400c8361021e07fc03d81e100e600740e28785069a0124033836d027a09e447f8059046602fc4ab4073805a053401b82890b0a043403985c705ca) (q (ReplayFast.packedGroup 5 0x9c0f0802f003207fc03d8349167e071c00082850a72001403c846503b20e441ed814701d900460308011012e00fa008c061005e007400c81ff00f6017400485a30022006c2048099152a16241b681390776037c50883870aea0b4c3c287090e7e084c00780170056014c4e8822b0896189c08a831d0c620cb4027832902ed006e030802f003a006402e8009003e015c02482e9003605da024c019005e004400f85a3005e007400c805705ca08ac1e3841902b609d408780df086a0f0200fc061005e00741e3804d05fd004601780190b4600741e3801f00220bfc18382ef00920b942c083a30cce1a440ae82bf04ca027c03a8080803f018400c840901320db400f401180c2006402c80110869016600c802f003a08ac34e4057853a0a0c27881b88053018400c80290575013e06e87310bda1d62013c02700c1012607b8a4108c20c1a014c07102ed006600c842d03750086037802280330184014802100920e7400c804f00c20174004833303960b6404380f30882079412a401980c200a40108049012e0bbc17f80f30031013e030805d0012068c030805d15560022010c06103fe01ec02f8127060610cc0c7854f02d6008405440498092012a026c01905dd012e030805d00720022024c061007f01bc01dc061057a01c40e5402980c2017400485090a1600a400180398096008a014c029005f2f4403040298a16142426e801d0ec2008c024802915de2b7c1ac402986c20af2013c1ad00e20d32011c08900c10086030805d03d20bd43d8401f8272015c0f6808c803703d419981b9137611a40f2401182720db4187400b83ee281c0458057002200a425d8b6480130084021812f085e013c00582c106de0084004834f008604bc00f801b08f6052c1a7895d007e0c7a00dc021069e010c097801f059e0744188835f020e2a7a005c023003e0b3c1b2801b062a11f40108009069e010c097831f020e10ec54f83050015008e0118020804b13e45b0400980360c54010804f03c200240278499009e017c10f81d1069e00941ba82c0804b007c16783ad1781008e021842f025d007e00180088037010c097801b003a2efc010401b803e008416f801b003e000c03e80970582047404785ab0912071c0ee81d104fe114c22687188037007c001807d0042006c047842f01d9006e00f82df00410026021812e8007002400d801d007a00e401d80030105006e004803d0072006c013807f160a00ea00dc009004a276402d802304ea0a2400d82b500b1008e07b8585075602e414c80d1045e01ac040401b891e002405c8495007a00e40178023039a067c00d81c0805f123c05c803d0012) (ReplayFast.packedGroup 4 0xce3848060805f1854030402b80aa0182014c00100d1009e015806080470dbc030402180020a3a00fc0010571006e00082b6803307dc030401380020c2a008c001036d001e0d9800180c20004098806100220064139801b057a03bc0008003058e0eb40098006803701843d280008033004400c821d00c20174582800880330184000805f00ba002400c80ef160a0aac0e54019800e006403080010006083c1d6801380be0144030400780c2001c02e800906c2014a003c0610002000c317805f002209cc1638383075a0aac15e80ef0f720aec2198076800b0f6417183ad04b1000600f80610002004402e83b700110006030800100ba0024002809700c90016002806100260c4a002c04b000a2e3c003806100ba273c0044005800a083c00cc0610027017452380088003018425e801300760d84011801b004e01c40ff807b04f605dc00c80010c5e16ac20a8b78803301840ff807b1799004e03084bd06c20082002c00504c60182002c061003207fc03d81ed06da0044023848f042607740de86250f0a0b2c09f801308720b4426d8a89000a156c08a83f6803f018402e803300110066030836d0031006e030801100cd006603081ed0022274451b843900e500463b0806100220ed41a7861900ba002401c806100220ed41a786190052))) (q (ReplayFast.packedGroup 3 0x5c1388035014e0072009c019004600cc017810f064d0006001800d000e005402485c70002072a006c007092e00da003c007002a0042003c015035a00340a68043005a00a41ad81a7000e0c4c01284f502ee2b8c0ed801c800f26ac29c83e3000e111451d82390025003600a82d9007a00241a7800c802b006c00a8a470085006e01e80090006006c00f833306be00ec010809700722b7201dc03d00120ccc01f8aaa803700f421e8008802b0054004843d0035004e0a6803b002619ba005c00b00c10006000806c806f00dc030404180820182024c0010191011e0008300807f0004182403b80020b7201cc0010519) (q (ReplayFast.packedGroup 2 0x1c00a81ad00060114008835b03960b640798043145e00b450581a705c200a40e7801d0056005c013803102aa0102001c00d0002001c00a801103960b64189820f010e010c0c283a50de200b4024801d0052008c00540018002001c0018761000a00f4004800d002a00440e58047062608740d38013001e) (ReplayFast.packedGroup 0 0x540068001002213d418940018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19700 : (runProg 6 (evenMask 217) (s19700,get4 s19700 0) p19700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h38 h52 h74 h82 h85 h98 h99 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u108 (R u98 (R u74 Z2158 74) 98) 108)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s19700 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6621 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1210,Z2431,Z3314⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z6862 u104 104),(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,Z1483,(R u37 Z2708 37),(R Z4822 u8 8)⟩,⟨⟨(R u74 Z704 74),(R Z7436 u104 104),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1650,(R u52 Z2878 52),Z5412⟩,⟨⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R Z7789 u99 99),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146)⟩,(R u121 Z2106 121),Z3174,Z6006⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6739 u99 99),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 (R u27 Z1258 27) 57),(R u108 Z2462 108),Z3593⟩,⟨⟨Z582,Z7080,Z582,Z582⟩,Z1532,(R (R (R Z2776 u22 22) u38 38) u182 182),(R Z4894 u8 8)⟩,⟨⟨Z742,Z7486,Z742,Z742⟩,Z1773,(R u121 Z2939 121),(R Z5507 u22 22)⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z7836,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,(R u108 (R Z2275 u106 106) 108),Z3207,(R Z6258 u99 99)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6778,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u91 Z1380 91),(R u52 (R u18 Z2554 18) 52),Z3861⟩,⟨⟨Z608,(R Z7144 u99 99),Z608,Z608⟩,(R u27 Z1560 27),Z2810,(R Z5097 u22 22)⟩,⟨⟨Z771,Z7675,Z771,Z771⟩,(R u101 Z1889 101),(R u121 Z2976 121),Z5779⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2325,Z3260,(R Z6462 u104 104)⟩⟩,⟨⟨⟨Z396,Z6828,Z396,Z396⟩,(R u27 Z1401 27),(R u52 Z2656 52),(R Z4756 u8 8)⟩,⟨⟨(R Z669 u69 69),(R (R Z7362 u99 99) u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1620,Z2861,Z5366⟩,⟨⟨Z811,Z7722,Z811,Z811⟩,(R u37 Z1970 37),(R u57 Z3106 57),Z5958⟩,⟨(R u85 Z1177 85),Z2379,Z3277,(R Z6590 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6625 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1227 u8 8) u22 22) u152 152),Z2435,Z3341⟩,⟨⟨(R u27 Z520 27),Z6873,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1500,(R u101 (R u85 Z2736 85) 101),(R Z4842 u8 8)⟩,⟨⟨Z713,(R Z7456 u99 99),Z713,Z713⟩,Z1655,Z2894,(R Z5460 u22 22)⟩,⟨⟨(R u27 Z954 27),(R Z7796 u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2194 u44 44),Z3193,Z6022⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6745,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 (R u91 Z1293 91) 121),(R u108 Z2468 108),Z3616⟩,⟨⟨(R u74 Z592 74),Z7113,(R u74 Z592 74),(R u74 Z592 74)⟩,Z1538,Z2784,(R Z4901 u8 8)⟩,⟨⟨Z753,(R (R Z7652 u99 99) u104 104),Z753,Z753⟩,(R Z1789 u163 163),(R u121 Z2943 121),Z5735⟩,⟨(R u52 Z1009 52),(R u37 Z2284 37),Z3211,(R Z6264 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z6787,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,(R u91 Z1385 91),(R (R Z2589 u82 82) u116 116),Z3879⟩,⟨⟨Z618,(R Z7150 u104 104),Z618,Z618⟩,(R u27 Z1572 27),Z2821,Z5141⟩,⟨⟨Z775,(R (R Z7697 u99 99) u104 104),Z775,Z775⟩,(R u101 Z1896 101),(R u57 (R u27 Z3003 27) 57),Z5847⟩,⟨(R u85 Z1130 85),Z2342,Z3265,Z6486⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z6836,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,(R u91 Z1424 91),(R u52 Z2660 52),(R Z4773 u8 8)⟩,⟨⟨Z674,(R Z7368 u99 99),Z674,Z674⟩,Z1626,(R u52 Z2865 52),Z5378⟩,⟨⟨Z827,Z7731,Z827,Z827⟩,(R u37 Z1974 37),(R u121 Z3132 121),Z5970⟩,⟨Z1182,Z2389,Z3281,(R Z6600 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6666,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1241,Z2443,Z3463⟩,⟨⟨(R u91 Z544 91),Z6882,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1513,(R u101 (R u85 Z2745 85) 101),(R Z4857 u8 8)⟩,⟨⟨Z726,(R Z7462 u104 104),Z726,Z726⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2910 u104 104) u116 116),(R Z5492 u22 22)⟩,⟨⟨(R u91 Z971 91),(R Z7807 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2254 108),Z3199,(R Z6136 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z6767,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,(R Z1330 u10 10),Z2477,Z3719⟩,⟨⟨(R u108 Z598 108),(R Z7120 u104 104),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1543,Z2797,Z5077⟩,⟨⟨Z758,(R Z7658 u99 99),Z758,Z758⟩,Z1825,(R u57 Z2950 57),Z5748⟩,⟨(R (R Z1037 u82 82) u116 116),(R u101 Z2307 101),Z3234,(R Z6314 u99 99)⟩⟩,⟨⟨⟨(R Z347 u69 69),Z6792,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1390 91),(R (R Z2644 u99 99) u116 116),Z3883⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z7162,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,(R u91 Z1591 91),Z2853,(R Z5321 u22 22)⟩,⟨⟨Z784,(R Z7703 u99 99),Z784,Z784⟩,(R u101 (R u98 Z1937 98) 101),(R u121 (R u91 Z3038 91) 121),Z5851⟩,⟨Z1154,(R (R Z2353 u38 38) u174 174),Z3269,(R Z6503 u104 104)⟩⟩,⟨⟨⟨(R Z429 u10 10),(R Z6851 u99 99),(R Z429 u10 10),(R Z429 u10 10)⟩,(R u91 Z1428 91),(R u52 Z2664 52),(R Z4792 u8 8)⟩,⟨⟨(R u6 Z685 6),(R Z7375 u104 104),(R u6 Z685 6),(R u6 Z685 6)⟩,Z1635,(R u52 Z2870 52),(R Z5388 u106 106)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R (R Z7773 u99 99) u104 104),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R (R Z2009 u99 99) u104 104),(R u121 Z3142 121),(R Z5993 u99 99)⟩,⟨(R u85 Z1187 85),(R Z2406 u175 175),(R Z3288 u192 192),(R Z6609 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6732,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1249,Z2450,Z3566⟩,⟨⟨(R u91 Z557 91),(R Z7073 u99 99),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R Z1525 u22 22) u158 158),Z2755,(R Z4885 u8 8)⟩,⟨⟨Z733,(R Z7467 u104 104),Z733,Z733⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R u121 Z2933 121),(R Z5502 u22 22)⟩,⟨⟨(R u91 Z982 91),(R Z7815 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 (R Z2271 u106 106) 108),Z3203,Z6148⟩⟩,⟨⟨⟨Z176,Z6773,Z176,Z176⟩,(R u27 Z1365 27),(R u121 Z2529 121),Z3764⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z7139 u99 99),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,Z1550,Z2803,Z5084⟩,⟨⟨Z765,(R Z7664 u104 104),Z765,Z765⟩,(R u37 Z1879 37),(R u57 Z2954 57),Z5752⟩,⟨(R (R Z1041 u82 82) u116 116),(R u101 Z2316 101),Z3251,Z6342⟩⟩,⟨⟨⟨(R Z352 u69 69),Z6823,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1395 27),(R u52 Z2652 52),(R Z4751 u8 8)⟩,⟨⟨Z660,(R Z7299 u104 104),Z660,Z660⟩,(R u91 Z1598 91),Z2857,Z5348⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z7709 u104 104),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,(R u37 Z1960 37),(R Z3075 u44 44),Z5869⟩,⟨(R Z1170 u21 21),Z2375,Z3273,(R Z6578 u99 99)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z6857 u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1475 85),(R (R u52 Z2669 52) u180 180),(R (R Z4802 u8 8) u22 22)⟩,⟨⟨(R u74 Z698 74),(R Z7426 u104 104),(R u74 Z698 74),(R u74 Z698 74)⟩,Z1646,Z2874,Z5404⟩,⟨⟨(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R Z7784 u99 99),(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146)⟩,(R (R (R Z2033 u8 8) u38 38) u168 168),Z3158,(R Z5997 u104 104)⟩,⟨Z1193,Z2424,Z3299,(R Z6617 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6622 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1223 u22 22) u152 152),Z2432,Z3315⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z6869,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,(R u85 Z1487 85),(R u101 Z2729 101),(R Z4827 u8 8)⟩,⟨⟨Z707,Z7443,Z707,Z707⟩,Z1652,Z2879,Z5413⟩,⟨⟨(R u27 Z941 27),(R Z7790 u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2112 u97 97) u106 106),Z3175,Z6010⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6740 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 (R u27 Z1267 27) 57),Z2464,Z3596⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z7109 u99 99),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1533,(R (R (R Z2777 u22 22) u38 38) u182 182),(R Z4898 u8 8)⟩,⟨⟨Z749,(R Z7634 u99 99),Z749,Z749⟩,(R Z1786 u163 163),(R u121 Z2940 121),Z5604⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z7840,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,Z2276,Z3208,(R Z6261 u104 104)⟩⟩,⟨⟨⟨Z300,Z6781,Z300,Z300⟩,(R u91 Z1381 91),(R u18 Z2559 18),Z3873⟩,⟨⟨(R u108 Z609 108),(R Z7146 u104 104),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u27 Z1564 27),Z2813,(R Z5098 u22 22)⟩,⟨⟨Z772,Z7679,Z772,Z772⟩,(R u101 Z1891 101),(R u121 Z2977 121),Z5780⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2329,Z3262,Z6470⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u104 104),(R Z6830 u99 99),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R u27 Z1402 27),(R u52 Z2657 52),(R Z4757 u8 8)⟩,⟨⟨(R Z670 u69 69),(R Z7364 u99 99),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1621,Z2862,Z5369⟩,⟨⟨Z814,Z7724,Z814,Z814⟩,(R u37 Z1971 37),(R u57 Z3112 57),Z5960⟩,⟨(R u85 Z1178 85),(R Z2380 u106 106),Z3278,(R Z6594 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6627 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1234,Z2437,Z3410⟩,⟨⟨(R u27 Z524 27),Z6875,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1501,(R u101 Z2738 101),(R Z4852 u8 8)⟩,⟨⟨(R u74 Z716 74),(R Z7458 u99 99),(R u74 Z716 74),(R u74 Z716 74)⟩,Z1656,Z2900,(R (R Z5477 u22 22) u106 106)⟩,⟨⟨(R u91 Z964 91),(R Z7803 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2197 108),Z3196,Z6024⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6746,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 (R u91 Z1295 91) 121),Z2471,Z3619⟩,⟨⟨(R u74 Z593 74),Z7115,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1539,Z2790,(R Z4902 u8 8)⟩,⟨⟨Z754,(R Z7654 u99 99),Z754,Z754⟩,(R Z1791 u163 163),(R u121 Z2944 121),Z5736⟩,⟨Z1021,(R u37 Z2285 37),Z3219,Z6270⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z6788,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,(R u91 Z1387 91),Z2594,Z3880⟩,⟨⟨Z630,(R Z7151 u104 104),Z630,Z630⟩,(R u91 Z1580 91),(R Z2829 u183 183),Z5146⟩,⟨⟨Z776,(R Z7699 u99 99),Z776,Z776⟩,(R u101 Z1901 101),(R u57 (R u27 Z3012 27) 57),Z5848⟩,⟨Z1136,Z2345,Z3266,Z6490⟩⟩,⟨⟨⟨Z406,Z6838,Z406,Z406⟩,(R u91 Z1425 91),(R u52 Z2661 52),(R Z4783 u8 8)⟩,⟨⟨Z675,(R Z7371 u104 104),Z675,Z675⟩,Z1628,(R u52 Z2866 52),Z5379⟩,⟨⟨Z828,Z7732,Z828,Z828⟩,(R u101 Z1998 101),(R u121 Z3136 121),Z5972⟩,⟨Z1183,Z2392,Z3282,(R Z6605 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6678,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1243,Z2444,Z3539⟩,⟨⟨(R u91 Z550 91),Z6883,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R Z1521 u22 22) u158 158),(R u101 (R u85 Z2746 85) 101),(R Z4858 u8 8)⟩,⟨⟨Z728,(R Z7463 u104 104),Z728,Z728⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2911 u104 104) u116 116),(R Z5493 u22 22)⟩,⟨⟨(R u91 Z973 91),(R Z7809 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2257 108),Z3200,(R Z6138 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z6768,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,(R u74 Z1345 74),(R u108 Z2480 108),Z3758⟩,⟨⟨(R u108 Z600 108),Z7125,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1545,Z2800,(R Z5079 u106 106)⟩,⟨⟨Z759,(R Z7659 u99 99),Z759,Z759⟩,(R u52 Z1828 52),(R u57 Z2951 57),Z5749⟩,⟨(R (R Z1038 u82 82) u116 116),(R u101 Z2310 101),Z3245,(R Z6318 u104 104)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z6818,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 Z1391 91),(R (R Z2645 u99 99) u116 116),(R Z4131 u22 22)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z7170,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,(R u91 Z1592 91),Z2854,(R Z5322 u22 22)⟩,⟨⟨Z787,(R Z7704 u99 99),Z787,Z787⟩,(R u101 Z1939 101),(R u121 (R u91 Z3040 91) 121),Z5852⟩,⟨Z1156,(R (R Z2354 u38 38) u174 174),Z3270,(R Z6504 u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6853 u99 99),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u91 Z1429 91),(R u52 Z2665 52),(R Z4795 u8 8)⟩,⟨⟨(R u6 Z686 6),(R Z7376 u104 104),(R u6 Z686 6),(R u6 Z686 6)⟩,Z1640,(R u52 Z2871 52),Z5399⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7774 u99 99) u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2016,(R u121 Z3143 121),(R Z5994 u99 99)⟩,⟨(R u85 Z1188 85),Z2411,Z3294,(R Z6610 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z6733,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1250,Z2451,Z3572⟩,⟨⟨(R u91 Z558 91),(R Z7074 u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z1526 u22 22) u158 158),Z2758,(R Z4886 u8 8)⟩,⟨⟨Z735,Z7474,Z735,Z735⟩,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u121 Z2934 121),(R Z5503 u22 22)⟩,⟨⟨Z989,(R Z7816 u104 104),Z989,Z989⟩,(R u108 (R Z2272 u106 106) 108),Z3204,Z6158⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6774,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u27 Z1377 27),Z2541,Z3835⟩,⟨⟨(R u74 Z605 74),(R Z7140 u99 99),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1552,Z2805,Z5085⟩,⟨⟨Z766,(R Z7665 u104 104),Z766,Z766⟩,(R u37 Z1880 37),(R u57 Z2956 57),(R Z5757 u106 106)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u101 Z2317 101),Z3257,Z6450⟩⟩,⟨⟨⟨Z384,Z6824,Z384,Z384⟩,(R u27 Z1397 27),(R u52 Z2653 52),(R Z4752 u8 8)⟩,⟨⟨(R Z665 u69 69),Z7304,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1606,Z2858,Z5350⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z7710 u104 104),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,(R u37 Z1961 37),(R u108 Z3094 108),Z5870⟩,⟨(R Z1174 u21 21),(R Z2376 u106 106),Z3274,(R Z6580 u99 99)⟩⟩,⟨⟨⟨(R u74 Z486 74),(R Z6858 u104 104),(R u74 Z486 74),(R u74 Z486 74)⟩,Z1476,Z2700,(R (R Z4806 u8 8) u22 22)⟩,⟨⟨Z700,Z7428,Z700,Z700⟩,Z1647,Z2875,Z5405⟩,⟨⟨(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R Z7785 u99 99),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146)⟩,(R (R (R Z2034 u8 8) u38 38) u168 168),Z3166,(R Z5998 u104 104)⟩,⟨Z1194,Z2427,Z3303,(R Z6618 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6623 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R (R Z1224 u8 8) u22 22) u152 152),Z2433,Z3316⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u106 106),Z6871,(R (R u74 (R Z511 u66 66) 74) u106 106),(R (R u74 (R Z511 u66 66) 74) u106 106)⟩,(R u85 Z1493 85),(R u101 Z2732 101),(R Z4831 u8 8)⟩,⟨⟨(R u74 Z709 74),(R (R Z7453 u99 99) u104 104),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1653,Z2887,Z5414⟩,⟨⟨(R u27 Z945 27),(R Z7794 u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z2141 u10 10) u34 34) u44 44),Z3178,Z6018⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6742,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 (R u27 Z1270 27) 57),Z2465,Z3614⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z7110 u104 104),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,Z1534,(R (R (R Z2778 u22 22) u38 38) u182 182),(R Z4899 u8 8)⟩,⟨⟨Z751,(R Z7635 u104 104),Z751,Z751⟩,(R Z1787 u163 163),(R u121 Z2941 121),Z5659⟩,⟨⟨(R u52 Z1007 52),Z7841,(R u52 Z1007 52),(R u52 Z1007 52)⟩,(R u37 Z2278 37),Z3209,(R Z6262 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R Z6784 u99 99),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,(R u91 Z1383 91),(R u98 Z2573 98),Z3875⟩,⟨⟨(R u108 Z610 108),(R Z7147 u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u27 Z1566 27),Z2817,(R Z5100 u22 22)⟩,⟨⟨Z773,Z7685,Z773,Z773⟩,(R u101 Z1892 101),(R u121 Z2979 121),Z5783⟩,⟨(R u85 Z1123 85),Z2332,Z3263,Z6474⟩⟩,⟨⟨⟨(R (R Z402 u70 70) u104 104),(R Z6831 u104 104),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,(R u91 Z1421 91),(R u52 Z2658 52),(R Z4761 u8 8)⟩,⟨⟨Z671,(R Z7365 u99 99),Z671,Z671⟩,Z1622,Z2863,Z5376⟩,⟨⟨Z825,Z7726,Z825,Z825⟩,(R u37 Z1972 37),(R u57 Z3118 57),Z5966⟩,⟨Z1180,(R Z2381 u106 106),Z3279,(R Z6596 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R Z6628 u104 104),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,Z1239,Z2438,Z3432⟩,⟨⟨(R u27 Z528 27),Z6876,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1504,(R u101 Z2740 101),(R Z4855 u8 8)⟩,⟨⟨(R Z721 u70 70),(R Z7459 u99 99),(R Z721 u70 70),(R Z721 u70 70)⟩,Z1657,(R (R Z2908 u104 104) u116 116),(R Z5490 u22 22)⟩,⟨⟨(R u91 Z967 91),(R Z7805 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2203 108),Z3197,Z6110⟩⟩,⟨⟨⟨Z141,Z6747,Z141,Z141⟩,(R u121 (R u91 Z1296 91) 121),(R u108 Z2473 108),Z3620⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z7116,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,Z1540,Z2792,(R Z4906 u22 22)⟩,⟨⟨Z755,(R Z7655 u99 99),Z755,Z755⟩,Z1818,(R u121 Z2945 121),Z5737⟩,⟨Z1032,(R u37 Z2291 37),Z3232,Z6282⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),Z6790,(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,(R u91 Z1388 91),(R u52 Z2600 52),Z3881⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z7160,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,(R u91 Z1585 91),(R Z2830 u183 183),(R Z5148 u106 106)⟩,⟨⟨Z777,(R Z7700 u99 99),Z777,Z777⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 (R u27 Z3015 27) 57),Z5849⟩,⟨(R (R Z1147 u70 70) u82 82),Z2348,Z3267,(R Z6501 u104 104)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z6848 u99 99) u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1426 91),(R u52 Z2662 52),(R (R Z4784 u8 8) u22 22)⟩,⟨⟨(R u6 Z679 6),(R Z7372 u104 104),(R u6 Z679 6),(R u6 Z679 6)⟩,Z1629,Z2868,(R Z5383 u106 106)⟩,⟨⟨Z829,(R (R Z7770 u99 99) u104 104),Z829,Z829⟩,(R u101 Z1999 101),(R u121 Z3137 121),Z5982⟩,⟨Z1184,Z2398,Z3283,(R Z6606 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z6702,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,Z1244,Z2445,Z3563⟩,⟨⟨(R u91 Z554 91),(R Z7059 u99 99),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1523 u158 158),Z2753,(R (R Z4859 u8 8) u106 106)⟩,⟨⟨Z729,(R Z7465 u104 104),Z729,Z729⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2929 57),(R Z5495 u22 22)⟩,⟨⟨(R u91 Z977 91),(R Z7810 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2258 108),Z3201,(R Z6140 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),(R Z6770 u99 99),(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,(R u74 Z1352 74),(R Z2485 u104 104),Z3759⟩,⟨⟨(R u74 Z602 74),Z7127,(R u74 Z602 74),(R u74 Z602 74)⟩,Z1546,Z2801,Z5081⟩,⟨⟨Z760,(R Z7661 u104 104),Z760,Z760⟩,(R u52 Z1837 52),(R u57 Z2952 57),Z5750⟩,⟨(R (R Z1039 u82 82) u116 116),(R u101 Z2311 101),Z3246,(R Z6320 u104 104)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z6820 u99 99),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1392 91),(R u52 Z2648 52),Z4239⟩,⟨⟨Z654,Z7172,Z654,Z654⟩,(R u91 Z1596 91),Z2855,(R Z5323 u22 22)⟩,⟨⟨Z796,(R Z7706 u104 104),Z796,Z796⟩,Z1958,(R u121 (R u91 Z3041 91) 121),Z5857⟩,⟨Z1158,Z2365,Z3271,(R (R Z6570 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6854 u99 99),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1447,(R u52 Z2666 52),(R (R Z4800 u8 8) u22 22)⟩,⟨⟨Z687,Z7395,Z687,Z687⟩,Z1641,(R u52 Z2872 52),Z5401⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7775 u99 99) u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2019,(R u121 Z3144 121),(R Z5995 u99 99)⟩,⟨(R u85 Z1189 85),Z2416,Z3295,(R Z6611 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z6736,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1251,Z2455,Z3575⟩,⟨⟨Z560,Z7076,Z560,Z560⟩,Z1528,Z2764,(R Z4887 u8 8)⟩,⟨⟨Z738,Z7478,Z738,Z738⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R u121 Z2935 121),(R Z5504 u22 22)⟩,⟨⟨Z995,(R Z7817 u104 104),Z995,Z995⟩,(R u108 (R Z2273 u106 106) 108),Z3205,Z6162⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6776,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u91 Z1378 91),(R u52 Z2542 52),Z3841⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z7142 u99 99),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,(R u27 Z1554 27),Z2806,Z5086⟩,⟨⟨Z768,(R Z7666 u104 104),Z768,Z768⟩,(R u37 Z1885 37),(R u121 Z2973 121),Z5775⟩,⟨(R u85 (R Z1091 u69 69) 85),(R u101 Z2320 101),Z3258,(R Z6458 u99 99)⟩⟩,⟨⟨⟨Z385,Z6826,Z385,Z385⟩,(R u27 Z1398 27),(R u52 Z2654 52),(R (R Z4753 u8 8) u22 22)⟩,⟨⟨(R Z666 u69 69),(R Z7335 u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1608,Z2859,Z5359⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z7711 u104 104),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,(R u37 Z1962 37),(R u108 Z3097 108),Z5871⟩,⟨(R u85 Z1175 85),(R Z2377 u106 106),Z3275,(R Z6582 u99 99)⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),(R Z6860 u104 104),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,(R u85 Z1481 85),(R u37 Z2703 37),(R (R Z4809 u8 8) u22 22)⟩,⟨⟨Z701,Z7431,Z701,Z701⟩,Z1648,(R u52 Z2876 52),Z5408⟩,⟨⟨(R (R u18 (R Z907 u2 2) 18) u146 146),(R Z7786 u99 99),(R (R u18 (R Z907 u2 2) 18) u146 146),(R (R u18 (R Z907 u2 2) 18) u146 146)⟩,(R (R (R Z2035 u8 8) u38 38) u168 168),Z3172,(R Z5999 u104 104)⟩,⟨Z1199,Z2429,Z3305,(R Z6619 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6624 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1225 u8 8) u22 22) u152 152),Z2434,Z3339⟩,⟨⟨(R u27 Z518 27),Z6872,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1496,(R u101 Z2734 101),(R Z4838 u8 8)⟩,⟨⟨(R u74 Z710 74),(R Z7455 u99 99),(R u74 Z710 74),(R u74 Z710 74)⟩,Z1654,Z2889,(R Z5457 u22 22)⟩,⟨⟨(R u27 Z947 27),(R Z7795 u99 99),(R u27 Z947 27),(R u27 Z947 27)⟩,Z2170,Z3181,Z6020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6743,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1284 91) 121),(R u108 Z2467 108),Z3615⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z7112,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,Z1536,(R (R (R Z2779 u22 22) u38 38) u182 182),(R Z4900 u8 8)⟩,⟨⟨Z752,Z7642,Z752,Z752⟩,(R Z1788 u163 163),(R u121 Z2942 121),Z5734⟩,⟨⟨(R u52 Z1008 52),Z7846,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u37 Z2281 37),Z3210,(R Z6263 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z6785 u104 104),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,(R u91 Z1384 91),(R u98 Z2584 98),Z3876⟩,⟨⟨(R u108 Z611 108),(R Z7149 u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u27 Z1570 27),Z2819,(R Z5101 u22 22)⟩,⟨⟨Z774,Z7686,Z774,Z774⟩,(R u101 Z1895 101),(R u121 Z2981 121),Z5839⟩,⟨(R u85 Z1125 85),Z2341,Z3264,Z6482⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),Z6834,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,(R u91 Z1422 91),(R u52 Z2659 52),(R Z4766 u8 8)⟩,⟨⟨(R u6 Z673 6),(R Z7367 u99 99),(R u6 Z673 6),(R u6 Z673 6)⟩,Z1623,(R u52 Z2864 52),Z5377⟩,⟨⟨Z826,Z7730,Z826,Z826⟩,(R u37 Z1973 37),(R u57 Z3123 57),Z5968⟩,⟨Z1181,Z2382,Z3280,(R Z6598 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6654,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1240,Z2439,Z3439⟩,⟨⟨(R u27 Z531 27),Z6881,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1507,(R u101 (R u85 Z2742 85) 101),(R Z4856 u8 8)⟩,⟨⟨Z724,(R Z7460 u99 99),Z724,Z724⟩,Z1658,(R Z2909 u104 104),(R Z5491 u22 22)⟩,⟨⟨(R u91 Z970 91),(R Z7806 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2222 u99 99),Z3198,(R Z6134 u99 99)⟩⟩,⟨⟨⟨Z161,Z6764,Z161,Z161⟩,Z1307,(R u108 Z2474 108),Z3710⟩,⟨⟨Z596,(R Z7119 u99 99),Z596,Z596⟩,Z1542,Z2794,Z5074⟩,⟨⟨Z757,(R Z7657 u99 99),Z757,Z757⟩,(R u52 Z1824 52),(R u57 Z2947 57),Z5747⟩,⟨(R Z1036 u82 82),(R u101 Z2304 101),Z3233,Z6302⟩⟩,⟨⟨⟨Z331,Z6791,Z331,Z331⟩,(R u91 Z1389 91),(R (R Z2641 u99 99) u116 116),Z3882⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z7161,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,(R u91 Z1586 91),Z2841,Z5204⟩,⟨⟨Z783,(R Z7702 u99 99),Z783,Z783⟩,(R u101 (R u98 Z1936 98) 101),(R u121 (R u91 Z3029 91) 121),Z5850⟩,⟨Z1148,(R (R Z2351 u38 38) u174 174),Z3268,(R Z6502 u104 104)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z6850 u99 99),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1427 91),(R u52 Z2663 52),(R Z4788 u8 8)⟩,⟨⟨(R u6 Z680 6),(R Z7374 u104 104),(R u6 Z680 6),(R u6 Z680 6)⟩,Z1630,Z2869,(R Z5386 u106 106)⟩,⟨⟨Z830,(R (R Z7771 u99 99) u104 104),Z830,Z830⟩,(R u101 Z2000 101),(R u121 Z3138 121),Z5984⟩,⟨(R u85 Z1186 85),(R Z2404 u175 175),Z3284,(R Z6607 u104 104)⟩⟩⟩,⟨⟨⟨⟨Z88,Z6704,Z88,Z88⟩,Z1245,Z2449,Z3564⟩,⟨⟨(R u91 Z555 91),(R Z7060 u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1524 u22 22) u158 158),Z2754,(R Z4864 u8 8)⟩,⟨⟨Z732,(R Z7466 u104 104),Z732,Z732⟩,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R u121 Z2931 121),(R Z5499 u22 22)⟩,⟨⟨(R u91 Z980 91),(R Z7811 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2259 108),Z3202,Z6146⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),(R Z6771 u104 104),(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,(R Z1355 u82 82),(R u121 Z2516 121),Z3760⟩,⟨⟨(R u74 Z603 74),(R (R Z7137 u99 99) u104 104),(R u74 Z603 74),(R u74 Z603 74)⟩,Z1547,Z2802,Z5082⟩,⟨⟨Z763,(R Z7662 u104 104),Z763,Z763⟩,(R u108 (R u98 Z1859 98) 108),(R u57 Z2953 57),Z5751⟩,⟨(R Z1040 u116 116),(R u101 Z2313 101),Z3247,Z6338⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6821 u104 104),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u91 Z1393 91),(R u52 Z2651 52),Z4539⟩,⟨⟨Z656,(R Z7298 u99 99),Z656,Z656⟩,(R u91 Z1597 91),Z2856,Z5340⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z7707 u104 104),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,(R u37 Z1959 37),Z3052,Z5863⟩,⟨Z1168,Z2371,Z3272,(R (R Z6572 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6855 u99 99),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R Z1469 u21 21),(R u52 Z2667 52),(R (R Z4801 u8 8) u22 22)⟩,⟨⟨(R u6 Z691 6),(R Z7425 u99 99),(R u6 Z691 6),(R u6 Z691 6)⟩,Z1644,Z2873,Z5402⟩,⟨⟨(R u18 Z892 18),(R Z7782 u99 99),(R u18 Z892 18),(R u18 Z892 18)⟩,(R (R Z2032 u38 38) u168 168),(R u121 Z3150 121),(R Z5996 u99 99)⟩,⟨(R u85 Z1190 85),Z2418,Z3298,(R Z6612 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z6737,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1252,(R Z2460 u44 44),Z3579⟩,⟨⟨Z565,Z7079,Z565,Z565⟩,Z1531,(R (R Z2774 u38 38) u182 182),(R Z4888 u8 8)⟩,⟨⟨Z739,Z7482,Z739,Z739⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R u121 Z2936 121),(R Z5505 u22 22)⟩,⟨⟨(R u18 Z1001 18),Z7834,(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u108 Z2274 108),Z3206,Z6246⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6777,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u91 Z1379 91),(R u18 Z2548 18),Z3860⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z7143 u99 99),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,(R u27 Z1559 27),Z2808,(R Z5095 u22 22)⟩,⟨⟨Z770,Z7673,Z770,Z770⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R u121 Z2974 121),Z5776⟩,⟨(R u85 (R Z1092 u69 69) 85),(R u101 Z2322 101),Z3259,(R Z6460 u99 99)⟩⟩,⟨⟨⟨Z387,Z6827,Z387,Z387⟩,(R u27 Z1399 27),(R u52 Z2655 52),(R Z4755 u8 8)⟩,⟨⟨(R Z668 u69 69),(R Z7345 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1617,(R u52 Z2860 52),Z5361⟩,⟨⟨Z805,Z7720,Z805,Z805⟩,(R u37 Z1969 37),(R Z3100 u116 116),Z5872⟩,⟨(R u85 Z1176 85),(R Z2378 u106 106),Z3276,(R Z6584 u99 99)⟩⟩,⟨⟨⟨(R (R u74 (R Z507 u66 66) 74) u106 106),(R Z6861 u104 104),(R (R u74 (R Z507 u66 66) 74) u106 106),(R (R u74 (R Z507 u66 66) 74) u106 106)⟩,(R u85 Z1482 85),(R u37 Z2706 37),(R (R Z4811 u8 8) u22 22)⟩,⟨⟨(R u74 Z703 74),(R Z7435 u99 99),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1649,(R u52 Z2877 52),Z5409⟩,⟨⟨(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R Z7788 u99 99),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146)⟩,(R (R (R Z2037 u8 8) u38 38) u168 168),Z3173,(R Z6000 u104 104)⟩,⟨Z1201,Z2430,Z3313,(R Z6620 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19700 ok19700)
