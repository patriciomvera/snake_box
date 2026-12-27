import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25780 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1245208) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 8781388847497343172622) (lf 11342766215) (lf 11342766215)) (node (lf 184724396580942) (lf 127555160834096) (lf 184724396580942) (lf 184724396580942)) (lf 8121131061)) (node (node (lf 1204243) (lf 2080894) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 1261594) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839492374438441861204) (lf 140751448047696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9335178535360133824700)) (node (node (lf 120407194837147) (lf 8560009900915381501960) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 7674728328156437577760) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1013431976714698912) (lf 3162383)) (node (node (lf 122606218043535) (lf 8560009903114404757516) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744817) (lf 120958090969136) (lf 141300197744817) (lf 141300197744817)) (lf 66527500755045) (lf 3342667))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 103363622961166) (lf 57727112224777) (lf 57727112224777)) (node (lf 981902380739747986) (lf 120958896275516) (lf 981902380739747986) (lf 981902380739747986)) (lf 2039929)) (node (node (lf 14295474329) (lf 136349911810076) (lf 14295474329) (lf 14295474329)) (node (lf 1369129474381430824) (lf 107762474844186) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1135030266232520860) (lf 130857453863016) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1148555359906676926)) (node (node (lf 51131384569869) (lf 8117360100739585015816) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 129753110380576) (lf 35738221977629) (lf 35738221977629)) (lf 1876069) (lf 3440927)) (node (node (lf 10625756950164884652056) (lf 129751768203276) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 129755526299716) (lf 1613893) (lf 1613893)) (lf 8255299691) (lf 3162463))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 129751902421006) (lf 128104447385737) (lf 128104447385737)) (node (lf 1540282755446358038) (lf 8117504248913009967172) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 8523833403)) (node (node (lf 10268893331) (lf 9298167925027583557696) (lf 10268893331) (lf 10268893331)) (node (lf 12685058213) (lf 130852219371546) (lf 12685058213) (lf 12685058213)) (lf 140202699612375) (lf 141304359002361)) (node (node (lf 121508719763613) (lf 8560280116893024223240) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091037) (lf 122056797306916) (lf 16980091037) (lf 16980091037)) (lf 130307766132933) (lf 3326257)) (node (node (lf 1008911880453062808) (lf 8781587004781436207116) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15637995717) (lf 1818718) (lf 15637995717) (lf 15637995717)) (lf 16980484331) (lf 3244397))) (node (node (node (lf 17985404941) (lf 139650862661696) (lf 17985404941) (lf 17985404941)) (node (lf 15906250893) (lf 8560009910810986151962) (lf 15906250893) (lf 15906250893)) (node (lf 16846135515) (lf 114362497499206) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658419772)) (node (node (lf 1261038684137005064) (lf 139654620758136) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 3825639449) (lf 107762877497376) (lf 3825639449) (lf 3825639449)) (lf 70925010313297) (lf 3195139)) (node (node (lf 52231030431759) (lf 84671790792716) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819226783) (lf 8560226089090658467876) (lf 12819226783) (lf 12819226783)) (lf 61029808136231) (lf 3547567)) (node (node (lf 125906229436579) (lf 7231817309306648477710) (lf 125906229436579) (lf 125906229436579)) (node (lf 876623) (lf 140753327095916) (lf 876623) (lf 876623)) (lf 131407344877742) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 107761669537806) (lf 15503581351) (lf 15503581351)) (node (lf 22549364817) (lf 8191345257408394657840) (lf 22549364817) (lf 22549364817)) (lf 7852564533)) (node (node (lf 1237139) (lf 7895918118056491204636) (lf 1237139) (lf 1237139)) (node (lf 105015240155279) (lf 130852219371546) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492374438441811996) (lf 9445732879214366670928) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 14093889002893577404478)) (node (node (lf 981886983818403986) (lf 90169080578056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001394393243) (lf 7674737335355692335136) (lf 138001394393243) (lf 138001394393243)) (lf 1153045214430625952) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 90169349013516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197728441) (lf 107764756545596) (lf 141300197728441) (lf 141300197728441)) (lf 1621353597059760168) (lf 3260753))) (node (node (node (lf 13221798021) (lf 1294366) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582308) (lf 8191237152325639897102) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1531287651155091538) (lf 130854501072956) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 141303956283625)) (node (node (lf 14295474309) (lf 8265006128515753967656) (lf 14295474309) (lf 14295474309)) (node (lf 167130062790696) (lf 8707745992987516633114) (lf 167130062790696) (lf 167130062790696)) (node (lf 69825498701911) (lf 140753461313646) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841345)) (node (node (lf 103914654638235) (lf 8560136001704948105224) (lf 103914654638235) (lf 103914654638235)) (node (lf 11658900734477227950108) (lf 8560280130087163756576) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 59930430971941) (lf 3277089)) (node (node (lf 123705863954589) (lf 8560081960708442816524) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674949) (lf 120959567364166) (lf 15369674949) (lf 15369674949)) (lf 16040943843) (lf 3514795))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 8560280120191559106574) (lf 128105521160329) (lf 128105521160329)) (node (lf 122060220809366) (lf 129755526299716) (lf 122060220809366) (lf 122060220809366)) (lf 16980598971)) (node (node (lf 10671546515) (lf 138551351017536) (lf 10671546515) (lf 10671546515)) (node (lf 466967) (lf 8707854079378573721626) (lf 466967) (lf 466967)) (lf 1144037465621479638) (lf 141304358969537)) (node (node (lf 121508719730829) (lf 8560289124092278980616) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 7231916400593078714404) (lf 4362592287) (lf 4362592287)) (lf 134706081079493) (lf 3359031)) (node (node (lf 15235080355) (lf 129751768203276) (lf 15235080355) (lf 15235080355)) (node (lf 15637995657) (lf 2097280) (lf 15637995657) (lf 15637995657)) (lf 69826438324327) (lf 3162479))) (node (node (node (lf 10470137988) (lf 123159664394326) (lf 10470137988) (lf 10470137988)) (node (lf 15906349197) (lf 6936714446720102334490) (lf 15906349197) (lf 15906349197)) (node (lf 14967070875) (lf 122059079008326) (lf 14967070875) (lf 14967070875)) (lf 141304224719085)) (node (node (lf 10805780617) (lf 6493884492663606050824) (lf 10805780617) (lf 10805780617)) (node (lf 8120705081) (lf 130852622024736) (lf 8120705081) (lf 8120705081)) (lf 12987084341976450695200) (lf 3547567)) (node (node (lf 88521357615247) (lf 84671790792716) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 127554355527716) (lf 1581121) (lf 1581121)) (lf 128108608643271) (lf 3260741)) (node (node (lf 125906229469349) (lf 87970459942926) (lf 125906229469349) (lf 125906229469349)) (node (lf 1917146) (lf 107763951239216) (lf 1917146) (lf 1917146)) (lf 811091) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 120955809267726) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933395) (lf 107764756545596) (lf 5704933395) (lf 5704933395)) (lf 16712114357)) (node (node (lf 14161240211) (lf 95667980976156) (lf 14161240211) (lf 14161240211)) (node (lf 131404458745999) (lf 8707655920994969059354) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766869) (lf 129757136912476) (lf 139103053766869) (lf 139103053766869)) (lf 141304358887615)) (node (node (lf 33537319477275) (lf 108860778528776) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451571470490) (lf 8117504229121800667168) (lf 137451571470490) (lf 137451571470490)) (lf 7181492323) (lf 3408153)) (node (node (lf 18144022470681) (lf 103363488743436) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695665) (lf 127555966140476) (lf 141300197695665) (lf 141300197695665)) (lf 128108608659625) (lf 3490133))) (node (node (node (lf 2617319431) (lf 105564391079976) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 108861181181966) (lf 97318121824393) (lf 97318121824393)) (node (lf 134705007206597) (lf 8707854098070271393852) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410180968632)) (node (node (lf 954862087519273106) (lf 125355600674856) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105564995961000) (lf 8117504225823265783834) (lf 105564995961000) (lf 105564995961000)) (node (lf 105785658228184424664186958) (lf 9445732885811436437596) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889590881)) (node (node (lf 14832345243) (lf 114358336749576) (lf 14832345243) (lf 14832345243)) (node (lf 12685107381) (lf 8781650066171335786528) (lf 12685107381) (lf 12685107381)) (lf 64328208785445) (lf 3227941)) (node (node (lf 123705863938201) (lf 8560136003903971360780) (lf 123705863938201) (lf 123705863938201)) (node (lf 1468220762757849094) (lf 1704016) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 68726792478821) (lf 3539301))) (node (node (node (lf 1188972293469052934) (lf 136351925076026) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8560118005452542083208) (lf 8781650056275731136526) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6376104027) (lf 8560280149878373056580) (lf 6376104027) (lf 6376104027)) (lf 16846250171)) (node (node (lf 14429642887) (lf 9298276029010826690656) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 8781650062872800903194) (lf 1515671) (lf 1515671)) (lf 1144036915530088606) (lf 141304224555201)) (node (node (lf 18144022454287) (lf 7674485122781442850828) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 8191147092427720228900) (lf 8523341855) (lf 8523341855)) (lf 9003074085041039229092) (lf 3506487)) (node (node (lf 55528894308389) (lf 8560280119092047478796) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077577) (lf 130856648556636) (lf 15638077577) (lf 15638077577)) (lf 13503516619794991923246) (lf 3342703))) (node (node (node (lf 1216014783430647814) (lf 1835104) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 129754989985932) (lf 8191093043734633545754) (lf 129754989985932) (lf 129754989985932)) (node (lf 1810525) (lf 140750776959046) (lf 1810525) (lf 1810525)) (lf 141304224653501)) (node (node (lf 828750302635278472) (lf 78074452492296) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 8560081971703559094304) (lf 12416622745) (lf 12416622745)) (lf 141302345490641) (lf 3227913)) (node (node (lf 122606352326807) (lf 9445426597056309575692) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222010401) (lf 8191345250811324891172) (lf 35738222010401) (lf 35738222010401)) (lf 131407143526599) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 8191075022739054264334) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465167) (lf 8707746005082144538672) (lf 5436465167) (lf 5436465167)) (lf 2007251) (lf 3416479)))) (node (node (node (node (lf 1122437) (lf 136349911810076) (lf 1122437) (lf 1122437)) (node (lf 31339370061861) (lf 140747018862606) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295916691) (lf 108864268189756) (lf 14295916691) (lf 14295916691)) (lf 16443547861)) (node (node (lf 14295474323) (lf 9371909845535072895004) (lf 14295474323) (lf 14295474323)) (node (lf 1071961176731410574) (lf 103364428267546) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 139103322218653) (lf 129757271130206) (lf 139103322218653) (lf 139103322218653)) (lf 1153061709118554334)) (node (node (lf 51131384569883) (lf 127552476479496) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 9445669802431304302624) (lf 68723839311931) (lf 68723839311931)) (lf 15772475619) (lf 3195163)) (node (node (lf 53330676293663) (lf 1146892) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545760) (lf 1605700) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712016041) (lf 3539287))) (node (node (node (lf 4764852231) (lf 138549740404776) (lf 4764852231) (lf 4764852231)) (node (lf 97318121808009) (lf 8781587005880947834894) (lf 97318121808009) (lf 97318121808009)) (node (lf 1098999269653364932) (lf 9445732868219250393148) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8523849851)) (node (node (lf 2080579607) (lf 138550143057966) (lf 2080579607) (lf 2080579607)) (node (lf 1387172460663054372) (lf 120956614574106) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 140202833862875) (lf 14167680482238421467200)) (node (node (lf 12684894365) (lf 127552476479496) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472885) (lf 108862657576996) (lf 139101174472885) (lf 139101174472885)) (lf 130307497681093) (lf 3506479)) (node (node (lf 1008894837821505688) (lf 108861046964236) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14430036103) (lf 129756331606096) (lf 14430036103) (lf 14430036103)) (lf 1639378441399517284) (lf 3539303))) (node (node (node (lf 10268778631) (lf 123158187999296) (lf 10268778631) (lf 10268778631)) (node (lf 11879620749) (lf 7231844337501482516506) (lf 11879620749) (lf 11879620749)) (node (lf 8255168603) (lf 9445732872617296904260) (lf 8255168603) (lf 8255168603)) (lf 70926889492573)) (node (node (lf 31338296188937) (lf 136354743648356) (lf 31338296188937) (lf 31338296188937)) (node (lf 104465954029718) (lf 6936714450018637217824) (lf 104465954029718) (lf 104465954029718)) (lf 53332690051105) (lf 1157564759124213952)) (node (node (lf 34636831121423) (lf 8781289767206029213708) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114341567) (lf 8191237164420267802660) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3309885)) (node (node (lf 11342749859) (lf 9445804899425009385484) (lf 11342749859) (lf 11342749859)) (node (lf 127556637982856) (lf 130856782774366) (lf 127556637982856) (lf 127556637982856)) (lf 131407411994799) (lf 3473779))) (node (node (node (lf 10604372102) (lf 1867876) (lf 10604372102) (lf 10604372102)) (node (lf 34637904994319) (lf 103364428267546) (lf 34637904994319) (lf 34637904994319)) (node (lf 68725987057749) (lf 120960238452816) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345131228)) (node (node (lf 10404368998033204142098) (lf 84671522357256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711688377) (lf 8191201133424225517600) (lf 16711688377) (lf 16711688377)) (lf 123709890896033) (lf 3244301)) (node (node (lf 87421577519247) (lf 7674566187574735667212) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862469153) (lf 107763951239216) (lf 70922862469153) (lf 70922862469153)) (lf 1044962122311188646) (lf 3162443)) (node (node (lf 6912548903) (lf 6936714440123032567822) (lf 6912548903) (lf 6912548903)) (node (lf 7449862223) (lf 114361021104176) (lf 7449862223) (lf 7449862223)) (lf 137455329886418) (lf 3539327))))) (node (node (node (node (node (lf 286727) (lf 136349643374616) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 9445471634152094990350) (lf 11745419427) (lf 11745419427)) (node (lf 184724396580942) (lf 129754184122416) (lf 184724396580942) (lf 184724396580942)) (lf 8389566565)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (node (lf 11142328850567594819598) (lf 120956614574106) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839366271999406669852) (lf 8191345275000580702288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872510601273245884)) (node (node (lf 102814874558611) (lf 9445453616455050592264) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 107762877497376) (lf 1531963) (lf 1531963)) (lf 1153045214564941984) (lf 3211535)) (node (node (lf 122608365592719) (lf 90169349013516) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744801) (lf 122057602613296) (lf 141300197744801) (lf 141300197744801)) (lf 57731273498665) (lf 3178833))) (node (node (node (lf 13221601413) (lf 116558836432926) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 8117414147233648443406) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 122058407919676) (lf 1744981) (lf 1744981)) (lf 13872528070710125199416)) (node (node (lf 12147957893) (lf 138548935098396) (lf 12147957893) (lf 12147957893)) (node (lf 167129056133160) (lf 8117450182627737239578) (lf 167129056133160) (lf 167129056133160)) (node (lf 1135028616763703452) (lf 140753058660456) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105473)) (node (node (lf 85837127663781805736280076) (lf 7231970428395444469768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 130852622024736) (lf 68723839311925) (lf 68723839311925)) (lf 59930162520133) (lf 3490079)) (node (node (lf 10625756967207516225564) (lf 130851279847436) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 178127595274309) (lf 130855037943876) (lf 178127595274309) (lf 178127595274309)) (lf 16040960235) (lf 3211615))) (node (node (node (lf 10134610055) (lf 123157382692916) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 130851414065166) (lf 101716705222793) (lf 101716705222793)) (node (lf 122609976631495) (lf 120959433146436) (lf 122609976631495) (lf 122609976631495)) (lf 17114833147)) (node (node (lf 10671562903) (lf 9371954901322555981888) (lf 10671562903) (lf 10671562903)) (node (lf 16443220149) (lf 140747824168986) (lf 16443220149) (lf 16443220149)) (lf 122610245099679) (lf 141304359002337)) (node (node (lf 12684861581) (lf 8707854069482969071624) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697948) (lf 127554355527716) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 130307766132901) (lf 3375413)) (node (node (lf 1306097770557636643) (lf 120955675049996) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 13356277897) (lf 1900648) (lf 13356277897) (lf 13356277897)) (lf 16980484325) (lf 3260781))) (node (node (node (lf 2195469) (lf 123159530176596) (lf 2195469) (lf 2195469)) (node (lf 12684927117) (lf 8707583863400931000346) (lf 12684927117) (lf 12684927117)) (node (lf 14832853147) (lf 8191291226307494019142) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658288700)) (node (node (lf 10805780631) (lf 139654889193596) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 1310752) (lf 8120639541) (lf 8120639541)) (lf 53332555735073) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 6936669403027247153164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 8781587017975575740452) (lf 17114325167) (lf 17114325167)) (lf 13208364209916567371814) (lf 3178821)) (node (node (lf 12148088997) (lf 84671925010446) (lf 12148088997) (lf 12148088997)) (node (lf 876635) (lf 140753461313646) (lf 876635) (lf 876635)) (lf 139654017663150) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 108861181181966) (lf 15503515783) (lf 15503515783)) (node (lf 1835217) (lf 8560280138883256778800) (lf 1835217) (lf 1835217)) (lf 16980582645)) (node (node (lf 1269907) (lf 8264852999531353325596) (lf 1269907) (lf 1269907)) (node (lf 131404458762415) (lf 7231916395095520575514) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709890978005) (lf 9445795929609149972560) (lf 123709890978005) (lf 123709890978005)) (lf 14093884496544365527102)) (node (node (lf 981886983952621714) (lf 8117306057544056471560) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138001528610971) (lf 108862389141536) (lf 138001528610971) (lf 138001528610971)) (lf 6913040483) (lf 3326223)) (node (node (lf 8191210140627843104910) (lf 8191093036038052151308) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557105825) (lf 108864268189756) (lf 106115557105825) (lf 106115557105825)) (lf 1621361843598311464) (lf 3293521))) (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 8560172033800502018062) (lf 97318121824421) (lf 97318121824421)) (node (lf 121510330785989) (lf 140750105870396) (lf 121510330785989) (lf 121510330785989)) (lf 136905641238713)) (node (node (lf 14295670941) (lf 105564391079976) (lf 14295670941) (lf 14295670941)) (node (lf 11879702697) (lf 108861986488346) (lf 11879702697) (lf 11879702697)) (node (lf 53332690001951) (lf 8560289170271767347292) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808609)) (node (node (lf 121506840682651) (lf 107761266884616) (lf 121506840682651) (lf 121506840682651)) (node (lf 11658900736126696718364) (lf 8707854082677108604960) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 57731139018789) (lf 3326241)) (node (node (lf 106113677910169) (lf 7305757406889440149516) (lf 106113677910169) (lf 106113677910169)) (node (lf 14295801989) (lf 127556637229126) (lf 14295801989) (lf 14295801989)) (lf 16846282987) (lf 3539297))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 8707854072781503954958) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118211594469526) (lf 130855037943876) (lf 118211594469526) (lf 118211594469526)) (lf 17114816747)) (node (node (lf 14429642899) (lf 139650862661696) (lf 14429642899) (lf 14429642899)) (node (lf 1396149973103722518) (lf 8781641055673546145818) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1008928926708973726) (lf 141304358772929)) (node (node (lf 8117414157133615939724) (lf 9445777875628221857800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 7674638258362913259556) (lf 4228341807) (lf 4228341807)) (lf 134706081079461) (lf 3408183)) (node (node (lf 124255955353763) (lf 130851279847436) (lf 124255955353763) (lf 124255955353763)) (node (lf 15638077637) (lf 122060555403356) (lf 15638077637) (lf 15638077637)) (lf 61030076833839) (lf 3211631))) (node (node (node (lf 1171471) (lf 1753174) (lf 1171471) (lf 1171471)) (node (lf 103365905514636) (lf 7231862351899992031258) (lf 103365905514636) (lf 103365905514636)) (node (lf 14698569883) (lf 127556637229126) (lf 14698569883) (lf 14698569883)) (lf 141304224719069)) (node (node (lf 12416458905) (lf 76974940848136) (lf 12416458905) (lf 12416458905)) (node (lf 3825541145) (lf 140748226822176) (lf 3825541145) (lf 3825541145)) (lf 123710025212113) (lf 3383707)) (node (node (lf 105014166282395) (lf 8117261023746805940236) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356260913) (lf 129753378816036) (lf 35738356260913) (lf 35738356260913)) (lf 131407277777095) (lf 3293509)) (node (node (lf 12148056197) (lf 7231844330904412749838) (lf 12148056197) (lf 12148056197)) (node (lf 5436465223) (lf 8117450194722365145136) (lf 5436465223) (lf 5436465223)) (lf 1666398940121808978) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 122055320911886) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 8117450201319434911804) (lf 6107619411) (lf 6107619411)) (lf 16980549861)) (node (node (lf 10537345171) (lf 98966515908636) (lf 10537345171) (lf 10537345171)) (node (lf 855780697969049742) (lf 8781442897289941483546) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 139103053766813) (lf 130856648556636) (lf 139103053766813) (lf 139103053766813)) (lf 140204578824415)) (node (node (lf 51129505521691) (lf 114358336749576) (lf 51129505521691) (lf 51129505521691)) (node (lf 137451705688218) (lf 8191291205416773091360) (lf 137451705688218) (lf 137451705688218)) (lf 15504023779) (lf 3424537)) (node (node (lf 35736342749213) (lf 107761535320076) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197630113) (lf 130854501072956) (lf 141300197630113) (lf 141300197630113)) (lf 16712016103) (lf 3408215))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289447) (lf 9445624756539425865742) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832804037) (lf 9445723861019995635772) (lf 14832804037) (lf 14832804037)) (lf 140754200461496)) (node (node (lf 954862087250788484) (lf 126455112319016) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1482805) (lf 8191291202118238208026) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 9445777922907221852254) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889590849)) (node (node (lf 121506572230797) (lf 8781587002582412951560) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021045) (lf 9445732852826087604256) (lf 139100906021045) (lf 139100906021045)) (lf 107598678076773038304280612) (lf 3309861)) (node (node (lf 123708011454621) (lf 7305793435686459179020) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468229558850871302) (lf 120960238452816) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1639378441399517284) (lf 3359079))) (node (node (node (lf 145137145552902) (lf 138550948364346) (lf 145137145552902) (lf 145137145552902)) (node (lf 8560118009301034123400) (lf 8781695092272004923406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6241869907) (lf 8707854102468317904964) (lf 6241869907) (lf 6241869907)) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 9372063005305799114848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 8781713113267584204826) (lf 1564839) (lf 1564839)) (lf 1843297) (lf 141303956119745)) (node (node (lf 34636831121435) (lf 78074720927756) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953575611) (lf 7231970443788607258660) (lf 12953575611) (lf 12953575611)) (lf 8707908163813707907236) (lf 3522871)) (node (node (lf 1315079681179164706) (lf 8781650055176219508748) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127557309087940) (lf 140752253354076) (lf 127557309087940) (lf 127557309087940)) (lf 13503584176538449985582) (lf 3482023))) (node (node (node (lf 1216014783430770703) (lf 136354475212896) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 129754989887628) (lf 8560027925209495666714) (lf 129754989887628) (lf 129754989887628)) (node (lf 68725718605909) (lf 8781650087062056714310) (lf 68725718605909) (lf 68725718605909)) (lf 141304224522429)) (node (node (lf 1269787) (lf 8117206978352254140424) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 7231970441589584003104) (lf 16711622837) (lf 16711622837)) (lf 123710025113761) (lf 3326217)) (node (node (lf 105014166282383) (lf 6051252709085342334988) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221944865) (lf 8560289139485441769508) (lf 35738221944865) (lf 35738221944865)) (lf 127008828350631) (lf 3227975)) (node (node (lf 1368103) (lf 8560009904213916385294) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 8781532981377116962864) (lf 6375989319) (lf 6375989319)) (lf 2056419) (lf 3539325)))) (node (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 96766553096206) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 8117459208518689669180) (lf 14698602707) (lf 14698602707)) (lf 16443547829)) (node (node (lf 14295670931) (lf 123155772080156) (lf 14295670931) (lf 14295670931)) (node (lf 8781505959783715618958) (lf 8117414153830718210074) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103053717661) (lf 130856782774366) (lf 139103053717661) (lf 139103053717661)) (lf 1153061709118554302)) (node (node (lf 33537319477261) (lf 129751499767816) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 120957017227296) (lf 33539064504349) (lf 33539064504349)) (lf 15504007331) (lf 3277083)) (node (node (lf 35736342732825) (lf 120955675049996) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595480224) (lf 120959433146436) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1117020816129425576) (lf 3195229))) (node (node (node (lf 9597689991) (lf 139649252048936) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 120955809267726) (lf 128104984289445) (lf 128104984289445)) (node (lf 1761367) (lf 8781695117560772362300) (lf 1761367) (lf 1761367)) (lf 8389615723)) (node (node (lf 5838675991) (lf 139649654702126) (lf 5838675991) (lf 5838675991)) (node (lf 12685090997) (lf 122056126218266) (lf 12685090997) (lf 12685090997)) (lf 123710025195679) (lf 14167680482238421270592)) (node (node (lf 14832378013) (lf 129751499767816) (lf 14832378013) (lf 14832378013)) (node (lf 12953559197) (lf 114360215797796) (lf 12953559197) (lf 12953559197)) (lf 130307497681061) (lf 3178801)) (node (node (lf 8265006124671624773784) (lf 8781541968785162420236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503777927) (lf 130855843250256) (lf 15503777927) (lf 15503777927)) (lf 200119438647396) (lf 3309929))) (node (node (node (lf 11342651529) (lf 1572928) (lf 11342651529) (lf 11342651529)) (node (lf 15906250917) (lf 7674566195271317061658) (lf 15906250917) (lf 15906250917)) (node (lf 6376087579) (lf 9445777908613570691140) (lf 6376087579) (lf 6376087579)) (lf 70926889492541)) (node (node (lf 1261025489527685128) (lf 139653278580836) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515577) (lf 90170691190816) (lf 1515577) (lf 1515577)) (lf 70925010329681) (lf 1157564758855778496)) (node (node (lf 52229017165839) (lf 9445372553860781031436) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 108862657576996) (lf 12819325103) (lf 12819325103)) (lf 61029942616135) (lf 3350935)) (node (node (lf 99517145063587) (lf 6051225688587089690638) (lf 99517145063587) (lf 99517145063587)) (node (lf 127557309087880) (lf 129757942218856) (lf 127557309087880) (lf 127557309087880)) (lf 140203773485231) (lf 3506547))) (node (node (node (lf 11678113926) (lf 136354743648356) (lf 11678113926) (lf 11678113926)) (node (lf 61026184060943) (lf 107762474844186) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555767837) (lf 122059750096976) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131196)) (node (node (lf 10404369013426501156891) (lf 8117261021547782684680) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416524441) (lf 8560136014899087638560) (lf 12416524441) (lf 12416524441)) (lf 141302345474209) (lf 3260685)) (node (node (lf 105014032031887) (lf 87970325725196) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788228421268288241712) (lf 108863462883376) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1071984270166769830) (lf 3195211)) (node (node (lf 6912598055) (lf 7231862345302922264590) (lf 6912598055) (lf 6912598055)) (node (lf 6375989263) (lf 8560226095687728234544) (lf 6375989263) (lf 6375989263)) (lf 8389599349) (lf 3211649))))) (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 96766553096206) (lf 15503515811) (lf 15503515811)) (node (lf 22549241934) (lf 130853695766576) (lf 22549241934) (lf 22549241934)) (lf 8389566517)) (node (node (lf 5570256915) (lf 139654620758136) (lf 5570256915) (lf 5570256915)) (node (lf 97318524477583) (lf 127553684439066) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839492374438441861148) (lf 9445723872015111913552) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2089087)) (node (node (lf 837756402579759250) (lf 90169080578056) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414197357364871227) (lf 8117450185926272122912) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 9445746397716005126304) (lf 3244303)) (node (node (lf 7010483411371519295630) (lf 6493992581253686394892) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557171377) (lf 127555160834096) (lf 106115557171377) (lf 106115557171377)) (lf 66527500754985) (lf 3211601))) (node (node (node (lf 1351813) (lf 117658348077086) (lf 1351813) (lf 1351813)) (node (lf 57727649128457) (lf 7305793436785970806798) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132995625029) (lf 127555966140476) (lf 51132995625029) (lf 51132995625029)) (lf 1693423836756607032)) (node (node (lf 14295670937) (lf 139648446742556) (lf 14295670937) (lf 14295670937)) (node (lf 167130062790702) (lf 8191237158922709663770) (lf 167130062790702) (lf 167130062790702)) (node (lf 1135030266232471708) (lf 130857722298476) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841401)) (node (node (lf 10805813403) (lf 103363220307976) (lf 10805813403) (lf 10805813403)) (node (lf 11658900736126696767540) (lf 140748226822176) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 55531981545509) (lf 3178785)) (node (node (lf 10625756967207516225560) (lf 140746884644876) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 21743960133) (lf 140750642741316) (lf 21743960133) (lf 21743960133)) (lf 15906726115) (lf 3318163))) (node (node (node (lf 11208351879) (lf 1474612) (lf 11208351879) (lf 11208351879)) (node (lf 128105521225897) (lf 140747018862606) (lf 128105521225897) (lf 128105521225897)) (node (lf 118211661586583) (lf 122058944790596) (lf 118211661586583) (lf 118211661586583)) (lf 16980599019)) (node (node (lf 10268893319) (lf 125357211287616) (lf 10268893319) (lf 10268893319)) (node (lf 16443154597) (lf 8191345245313766752282) (lf 16443154597) (lf 16443154597)) (lf 140202699612319) (lf 141304359002305)) (node (node (lf 14832345229) (lf 8781641045777941495816) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 129753378816036) (lf 4362592315) (lf 4362592315)) (lf 134705812644005) (lf 3391797)) (node (node (lf 11208532131) (lf 122055186694156) (lf 11208532131) (lf 11208532131)) (node (lf 15638077639) (lf 1933420) (lf 15638077639) (lf 15638077639)) (lf 138554371817700) (lf 3309933))) (node (node (node (lf 17985404941) (lf 1736788) (lf 17985404941) (lf 17985404941)) (node (lf 15906349221) (lf 90170288537626) (lf 15906349221) (lf 15906349221)) (node (lf 14967070931) (lf 8781587036667273412678) (lf 14967070931) (lf 14967070931)) (lf 141304224768237)) (node (node (lf 10268893321) (lf 5239505895649074839560) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 120957017227296) (lf 4362543145) (lf 4362543145)) (lf 70925010313249) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 7231817308207136849932) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 120957285662756) (lf 17114325151) (lf 17114325151)) (lf 13208337187768711561254) (lf 3195205)) (node (node (lf 11342749829) (lf 8117261024846317568014) (lf 11342749829) (lf 11342749829)) (node (lf 181426532859982) (lf 103365904662576) (lf 181426532859982) (lf 181426532859982)) (lf 139654017630382) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 114358739402766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 8560289146082511536176) (lf 5839167571) (lf 5839167571)) (lf 16712114405)) (node (node (lf 1728659) (lf 9371657643955939688476) (lf 1728659) (lf 1728659)) (node (lf 131403519221903) (lf 96767358402586) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218715) (lf 122060555403356) (lf 139103322218715) (lf 139103322218715)) (lf 141304358985967)) (node (node (lf 1286173) (lf 96766150443016) (lf 1286173) (lf 1286173)) (node (lf 104466222637210) (lf 9445624766435030515744) (lf 104466222637210) (lf 104466222637210)) (lf 7181475939) (lf 3391763)) (node (node (lf 8191210140627843072142) (lf 8781388846397831544844) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197728417) (lf 1540156) (lf 141300197728417) (lf 141300197728417)) (lf 1621361843598295080) (lf 3342673))) (node (node (node (lf 1006706695) (lf 139648580960286) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 8781532962685419290638) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832804051) (lf 8191345264005464424508) (lf 14832804051) (lf 14832804051)) (lf 141303956185273)) (node (node (lf 810733705035399300) (lf 9298167911833444024360) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953460911) (lf 8560181047596826542106) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701855) (lf 8707863122861712195676) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808577)) (node (node (lf 10537361549) (lf 8191237149027105013768) (lf 10537361549) (lf 10537361549)) (node (lf 12953559227) (lf 9445723845626832846880) (lf 12953559227) (lf 12953559227)) (lf 64328745918533) (lf 3359011)) (node (node (lf 123705863954585) (lf 8117414146134136815628) (lf 123705863954585) (lf 123705863954585)) (node (lf 125358554259588) (lf 130855172161606) (lf 125358554259588) (lf 125358554259588)) (lf 1126030764565946594) (lf 3391845))) (node (node (node (lf 7305658333200028598407) (lf 123157785346106) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 8781641049076476379150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122060220711062) (lf 140750642741316) (lf 122060220711062) (lf 122060220711062)) (lf 17114816731)) (node (node (lf 10671546503) (lf 125359358771296) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 8560289133987883630618) (lf 1564857) (lf 1564857)) (lf 1144037465621479582) (lf 141304224751841)) (node (node (lf 1302559) (lf 78074720927756) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 96768029491236) (lf 8523341883) (lf 8523341883)) (lf 130307497435301) (lf 3424567)) (node (node (lf 1351717) (lf 140746884644876) (lf 1351717) (lf 1351717)) (node (lf 14027366537) (lf 127558113624156) (lf 14027366537) (lf 14027366537)) (lf 69826438291503) (lf 3285391))) (node (node (node (lf 1215997190170861574) (lf 139652339056726) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 129754989985956) (lf 90170288537626) (lf 129754989985956) (lf 129754989985956)) (node (lf 16846119067) (lf 129755660517446) (lf 16846119067) (lf 16846119067)) (lf 141304224719037)) (node (node (lf 12416393353) (lf 8707493781512778776584) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 7674638256163890004000) (lf 12953526453) (lf 12953526453)) (lf 141302345490653) (lf 3178761)) (node (node (lf 122606352326811) (lf 8191048000041778364428) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738356162593) (lf 130852890460196) (lf 35738356162593) (lf 35738356162593)) (lf 131407277777063) (lf 3342661)) (node (node (lf 15369412773) (lf 7674566188674247294990) (lf 15369412773) (lf 15369412773)) (node (lf 6376005711) (lf 8191237171017337569328) (lf 6376005711) (lf 6376005711)) (lf 2056437) (lf 3375485)))) (node (node (node (node (lf 89070240841860) (lf 126454307012636) (lf 89070240841860) (lf 89070240841860)) (node (lf 26940786663433) (lf 127552879132686) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430150867) (lf 8560172059089269456956) (lf 14430150867) (lf 14430150867)) (lf 16980549845)) (node (node (lf 12147957907) (lf 105563585773596) (lf 12147957907) (lf 12147957907)) (node (lf 1071961176731410598) (lf 7231970438291049119770) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218709) (lf 140752253354076) (lf 139103322218709) (lf 139103322218709)) (lf 140204578824383)) (node (node (lf 33537051025421) (lf 1114120) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 8560226086891635212320) (lf 1548349) (lf 1548349)) (lf 15772459235) (lf 3522841)) (node (node (lf 35736342749209) (lf 108861046964236) (lf 35736342749209) (lf 35736342749209)) (node (lf 7121298999747529801888) (lf 108864805060676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15638257833) (lf 3473751))) (node (node (node (lf 1543626759) (lf 1376296) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 114358739402766) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443482325) (lf 8560289152679581302844) (lf 16443482325) (lf 16443482325)) (lf 136905574121656)) (node (node (lf 954862087519223940) (lf 136350717116456) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11363716799950966136868) (lf 8781587012478017601562) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 105785658228184424664121374) (lf 8781713150650979549278) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889394241)) (node (node (lf 121508719730843) (lf 120955406614536) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 96768029491236) (lf 16980091067) (lf 16980091067)) (lf 130307766132963) (lf 3375401)) (node (node (lf 123708011454617) (lf 107761535320076) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468229559387742214) (lf 122059750096976) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 200118431989860) (lf 3408231))) (node (node (node (lf 145138219294726) (lf 139650460008506) (lf 145138219294726) (lf 145138219294726)) (node (lf 8560118009301034107016) (lf 8781713106670514438158) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8255152219) (lf 8560289157077627813956) (lf 8255152219) (lf 8255152219)) (lf 2072701)) (node (node (lf 1253401) (lf 9372081019704308629600) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 9445795899922336022554) (lf 1564823) (lf 1564823)) (lf 53332690051153) (lf 1157564759124410592)) (node (node (lf 52229017165851) (lf 8190993956846249820172) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 107763145932836) (lf 12953575599) (lf 12953575599)) (lf 9003056068993060733092) (lf 3522875)) (node (node (lf 1315106069458231330) (lf 9445732841830971326476) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114362498449544) (lf 127558247841886) (lf 114362498449544) (lf 114362498449544)) (lf 13503584176538181550126) (lf 3359091))) (node (node (node (lf 96217938911367) (lf 138553498501216) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 9445471640749164757018) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 9445732873716808532038) (lf 51133398294557) (lf 51133398294557)) (lf 139104664527069)) (node (node (lf 32437673631771) (lf 6936669400828223897608) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 103364830920736) (lf 12953526441) (lf 12953526441)) (lf 141302345490593) (lf 3178765)) (node (node (lf 122606352326799) (lf 87970325725196) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862567473) (lf 9445732855025110859812) (lf 70922862567473) (lf 70922862567473)) (lf 131407143297191) (lf 3293511)) (node (node (lf 2751782947) (lf 90169483231246) (lf 2751782947) (lf 2751782947)) (node (lf 7449731143) (lf 108863462883376) (lf 7449731143) (lf 7449731143)) (lf 2056403) (lf 3383707)))) (node (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 8191147080333092323342) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134419) (lf 8191246184813662093372) (lf 14430134419) (lf 14430134419)) (lf 16443416757)) (node (node (lf 10537345157) (lf 9371954881531346681884) (lf 10537345157) (lf 10537345157)) (node (lf 1450033) (lf 8191201130125690634266) (lf 1450033) (lf 1450033)) (node (lf 1135030266232520916) (lf 140752387571806) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1153061709118423230)) (node (node (lf 51129505521677) (lf 7231916385199915925512) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 122056528871456) (lf 68723570860085) (lf 68723570860085)) (lf 15772442787) (lf 3326235)) (node (node (lf 53330676293657) (lf 122055186694156) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 122058944790596) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1925227) (lf 3277149))) (node (node (node (lf 10134560903) (lf 105564793733166) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 122055320911886) (lf 101716168319113) (lf 101716168319113)) (node (lf 52232641470535) (lf 108864805060676) (lf 52232641470535) (lf 52232641470535)) (lf 8389615675)) (node (node (lf 2080563219) (lf 102266661453876) (lf 2080563219) (lf 2080563219)) (node (lf 12416622757) (lf 127553684439066) (lf 12416622757) (lf 12416622757)) (lf 123710025162911) (lf 14167680482238152835136)) (node (node (lf 103914654638221) (lf 130851011411976) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058205) (lf 1343524) (lf 12685058205) (lf 12685058205)) (lf 125909316706469) (lf 3211569)) (node (node (lf 1008911880453079196) (lf 9445624755439914237964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126458200121478) (lf 140751448047696) (lf 126458200121478) (lf 126458200121478)) (lf 139104127639781) (lf 3178861))) (node (node (node (lf 756688309476966532) (lf 136352327729216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12685025421) (lf 87971265249306) (lf 12685025421) (lf 12685025421)) (node (lf 14967087323) (lf 8781713136357328388164) (lf 14967087323) (lf 14967087323)) (lf 70926889361469)) (node (node (lf 1261038684137005078) (lf 136354877866086) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543157) (lf 8191093047033168429088) (lf 4362543157) (lf 4362543157)) (lf 53332689952801) (lf 1157563659344150720)) (node (node (lf 52228882915343) (lf 5903651734897633214476) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 8781541981979301953572) (lf 12819325087) (lf 12819325087)) (lf 57731273252903) (lf 3408193)) (node (node (lf 12148056227) (lf 84671925010446) (lf 12148056227) (lf 12148056227)) (node (lf 127557309071496) (lf 130857453863016) (lf 127557309071496) (lf 127557309071496)) (lf 140203773452463) (lf 3539315))) (node (node (node (lf 11678236815) (lf 2031736) (lf 11678236815) (lf 11678236815)) (node (lf 61026049777679) (lf 108861986488346) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725987057693) (lf 129756331606096) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345000124)) (node (node (lf 10404369013426366930962) (lf 7674566185375712411656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622825) (lf 8707709967489032486944) (lf 16711622825) (lf 16711622825)) (lf 141302345375905) (lf 3293453)) (node (node (lf 122606218076303) (lf 8117288045344570212364) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268288241696) (lf 114361021104176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1071983720075411622) (lf 3244363)) (node (node (lf 11342766243) (lf 90169483231246) (lf 11342766243) (lf 11342766243)) (node (lf 7449731087) (lf 120958090969136) (lf 7449731087) (lf 7449731087)) (lf 8121131109) (lf 3309953))))) (node (node (node (node (node (lf 141839281831942) (lf 86871887822876) (lf 141839281831942) (lf 141839281831942)) (node (lf 11745419399) (lf 103363622961166) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 140749300564016) (lf 184724396580942) (lf 184724396580942)) (lf 7852564565)) (node (node (lf 1234031379621265427) (lf 139654889193596) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 131403519221927) (lf 129752707727386) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839492372788973043740) (lf 8781650092559614853200) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023726687)) (node (node (lf 981871590655615122) (lf 6936714436824497684488) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105016045559963) (lf 9445615759235775758368) (lf 105016045559963) (lf 105016045559963)) (lf 1153045214564843680) (lf 3260687)) (node (node (lf 8191075032088930599054) (lf 6936714439023520940044) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557171361) (lf 129754184122416) (lf 106115557171361) (lf 106115557171361)) (lf 66527500738601) (lf 3244369))) (node (node (node (lf 1613957) (lf 123155906297886) (lf 1613957) (lf 1613957)) (node (lf 57728185999369) (lf 107761669537806) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045637) (lf 129754989428796) (lf 64327672045637) (lf 64327672045637)) (lf 1693419988130267192)) (node (node (lf 12147990661) (lf 8265006123018195828766) (lf 12147990661) (lf 12147990661)) (node (lf 1369129474381430824) (lf 8560172040397571784730) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1826911) (lf 140753327095916) (lf 1826911) (lf 1826911)) (lf 70927023841377)) (node (node (lf 88521223397517) (lf 8117414143935113560072) (lf 88521223397517) (lf 88521223397517)) (node (lf 11658900736126696767516) (lf 8191345248612301635616) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 59930430971973) (lf 3211553)) (node (node (lf 10625756967207516209176) (lf 96766418878476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 21744091205) (lf 1622086) (lf 21744091205) (lf 21744091205)) (lf 16846266603) (lf 3342687))) (node (node (node (lf 13355835527) (lf 136351522422836) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 8191345238716696985614) (lf 128104984289417) (lf 128104984289417)) (node (lf 122609976533143) (lf 127556503011396) (lf 122609976533143) (lf 122609976533143)) (lf 16980599003)) (node (node (lf 14429659287) (lf 136352327729216) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675520925860) (lf 8560280126788628873242) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 140202699579551) (lf 141304358969569)) (node (node (lf 14832607389) (lf 9445723832432693313544) (lf 14832607389) (lf 14832607389)) (node (lf 4362592303) (lf 130852890460196) (lf 4362592303) (lf 4362592303)) (lf 128108474179749) (lf 3522869)) (node (node (lf 15235063971) (lf 127552744914956) (lf 15235063971) (lf 15235063971)) (node (lf 14027382921) (lf 1949806) (lf 14027382921) (lf 14027382921)) (lf 1957999) (lf 3342701))) (node (node (node (lf 17985404941) (lf 138552693194836) (lf 17985404941) (lf 17985404941)) (node (lf 15906152589) (lf 6493992588950267789338) (lf 15906152589) (lf 15906152589)) (node (lf 16846151899) (lf 120959567364166) (lf 16846151899) (lf 16846151899)) (lf 139105067180253)) (node (node (lf 88520954929289) (lf 76974940848136) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543129) (lf 127554087092256) (lf 4362543129) (lf 4362543129)) (lf 70925010214945) (lf 3318163)) (node (node (lf 88521357615255) (lf 7305604284502109274124) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751483038) (lf 122056797306916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407277777123) (lf 3227973)) (node (node (lf 15369314469) (lf 6051252710184853962766) (lf 15369314469) (lf 15369314469)) (node (lf 1925339) (lf 7305793455477668479024) (lf 1925339) (lf 1925339)) (lf 1144045712696983726) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1163278) (lf 1384489) (lf 1384489)) (node (lf 6107603027) (lf 8781650074967428808752) (lf 6107603027) (lf 6107603027)) (lf 16712114389)) (node (node (lf 10403111059) (lf 92369446043676) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 8117360110635189665818) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709890977949) (lf 127558113624156) (lf 123709890977949) (lf 123709890977949)) (lf 141304358887647)) (node (node (lf 18143888236557) (lf 103363220307976) (lf 18143888236557) (lf 18143888236557)) (node (lf 137451705696443) (lf 114359947362336) (lf 137451705696443) (lf 137451705696443)) (lf 6778806307) (lf 3375385)) (node (node (lf 1318945) (lf 96766418878476) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 120958896275516) (lf 106115288670369) (lf 106115288670369)) (lf 15638257893) (lf 3391829))) (node (node (node (lf 1543577607) (lf 102265856147496) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 9445615749340171108366) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916741) (lf 8560280145480326545468) (lf 14295916741) (lf 14295916741)) (lf 140754200461544)) (node (node (lf 954848893111255172) (lf 9371954888128416448552) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953460905) (lf 114359544709146) (lf 12953460905) (lf 12953460905)) (node (lf 69825364418591) (lf 8781650099156684619868) (lf 69825364418591) (lf 69825364418591)) (lf 70927023611969)) (node (node (lf 12684861595) (lf 108860778528776) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472891) (lf 8707863089876363362336) (lf 139101174472891) (lf 139101174472891)) (lf 59930162274341) (lf 3195173)) (node (node (lf 106113677893785) (lf 8191201122429109239820) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 140750776959046) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 3457381))) (node (node (node (lf 1122313) (lf 1523770) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 8560289127390813863950) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1794139) (lf 8191345268403510935620) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 14429708439) (lf 139653010145376) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 8707863086577828479002) (lf 1515687) (lf 1515687)) (lf 1144037465621446814) (lf 141304224751809)) (node (node (lf 18144022454295) (lf 7231763265011608305676) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228243487) (lf 8117360116132747804708) (lf 4228243487) (lf 4228243487)) (lf 134705543946405) (lf 3473719)) (node (node (lf 55528088969251) (lf 8191345237617185357836) (lf 55528088969251) (lf 55528088969251)) (node (lf 15637979273) (lf 129757136912476) (lf 15637979273) (lf 15637979273)) (lf 13503584176538450182222) (lf 3309935))) (node (node (node (lf 1216014782356905990) (lf 125359358771296) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 129754184581260) (lf 8117306067439661121562) (lf 129754184581260) (lf 129754184581260)) (node (lf 9224371956933029675162) (lf 130855172161606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653533)) (node (node (lf 101715631349897) (lf 78074452492296) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 96767761055776) (lf 12416622761) (lf 12416622761)) (lf 123710025212065) (lf 3211529)) (node (node (lf 88521357582479) (lf 8559982881516640485388) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862583857) (lf 140748495257636) (lf 70922862583857) (lf 70922862583857)) (lf 128108608413863) (lf 3162439)) (node (node (lf 125906229436549) (lf 87970459942926) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 8560172052492199690288) (lf 7449747535) (lf 7449747535)) (lf 2007267) (lf 3391869)))) (node (node (node (node (lf 9463472261) (lf 1277980) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 129751902421006) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698586323) (lf 8781532987974186729532) (lf 14698586323) (lf 14698586323)) (lf 16980549813)) (node (node (lf 14295441555) (lf 8265105201110486532124) (lf 14295441555) (lf 14295441555)) (node (lf 1071953480082833550) (lf 7305757414586021543962) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709890928797) (lf 127558247841886) (lf 123709890928797) (lf 123709890928797)) (lf 140203773386943)) (node (node (lf 51129237069837) (lf 120955406614536) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 8781587015776552484896) (lf 35738222026805) (lf 35738222026805)) (lf 15369789603) (lf 3162395)) (node (node (lf 53328528793625) (lf 114358605185036) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595545776) (lf 114362363281476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712016101) (lf 3490135))) (node (node (node (lf 2617368583) (lf 136350717116456) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222821) (lf 8191291195521168441358) (lf 101716705222821) (lf 101716705222821)) (node (lf 16443416773) (lf 8781650081564498575420) (lf 16443416773) (lf 16443416773)) (lf 140754200363192)) (node (node (lf 954862087519273092) (lf 105564793733166) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1387172460931514421) (lf 9445669799132769419290) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 105785658228184424395685918) (lf 9445804944504986124382) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926620958785)) (node (node (lf 10805813389) (lf 122054918258696) (lf 10805813389) (lf 10805813389)) (node (lf 12953559221) (lf 103365099356196) (lf 12953559221) (lf 12953559221)) (lf 128108474425509) (lf 3440943)) (node (node (lf 864779649745649816) (lf 8191237151226128269324) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15503909063) (lf 127557308317776) (lf 15503909063) (lf 15503909063)) (lf 200119438647402) (lf 3457383))) (node (node (node (lf 145138219417609) (lf 116561118134336) (lf 145138219417609) (lf 145138219417609)) (node (lf 12685025445) (lf 6936696432321592819738) (lf 12685025445) (lf 12685025445)) (node (lf 6241869851) (lf 8781650085962545086532) (lf 6241869851) (lf 6241869851)) (lf 70926889607277)) (node (node (lf 18143619768329) (lf 126459138850916) (lf 18143619768329) (lf 18143619768329)) (node (lf 1368215) (lf 90170691190816) (lf 1368215) (lf 1368215)) (lf 70925010329693) (lf 1157564759124410560)) (node (node (lf 18144022421519) (lf 8559928838321111941132) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 8117450188125295378468) (lf 12953575583) (lf 12953575583)) (lf 9003074085041038983332) (lf 3277117)) (node (node (lf 1315106070263562277) (lf 9445777877827245113356) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 1044949476048404616) (lf 129757271130206) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 140203773485287) (lf 3391859))) (node (node (node (lf 95668115988614) (lf 139653010145376) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941189316623) (lf 96767358402586) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725718605853) (lf 8781713137456840015942) (lf 68725718605853) (lf 68725718605853)) (lf 139104127525053)) (node (node (lf 10404224882845128286226) (lf 7674539163777948139528) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526425) (lf 8117414157129253093408) (lf 12953526425) (lf 12953526425)) (lf 141302345474257) (lf 3195149)) (node (node (lf 122608365609119) (lf 6936696424625011425292) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567457) (lf 8781695104366632828964) (lf 70922862567457) (lf 70922862567457)) (lf 1071984270166999206) (lf 3342663)) (node (node (lf 3154452519) (lf 6493992582353198022670) (lf 3154452519) (lf 3154452519)) (node (lf 5302181903) (lf 8560181059691454447664) (lf 5302181903) (lf 5302181903)) (lf 1859795) (lf 3408255)))) (node (node (node (node (lf 1155205) (lf 95668115193886) (lf 1155205) (lf 1155205)) (node (lf 31338833158153) (lf 8560081961807954444302) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698569875) (lf 114361826410556) (lf 14698569875) (lf 14698569875)) (lf 9298276040562678857908)) (node (node (lf 12147990681) (lf 125354795368476) (lf 12147990681) (lf 12147990681)) (node (lf 35737416622121) (lf 8560136011600552755226) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008927827197329564) (lf 129757942218856) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1153061708313116862)) (node (node (lf 51131384602653) (lf 96766150443016) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 127554087092256) (lf 68723570860061) (lf 68723570860061)) (lf 1053968771944571042) (lf 3391773)) (node (node (lf 10625612834976808796184) (lf 127552744914956) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602263833815416992) (lf 127556503011396) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7449976939) (lf 3342685))) (node (node (node (lf 11208302727) (lf 1425454) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 127552879132686) (lf 128105521160357) (lf 128105521160357)) (node (lf 52232641372183) (lf 8560181070686570725444) (lf 52232641372183) (lf 52232641372183)) (lf 8523833435)) (node (node (lf 5838725143) (lf 123158187999296) (lf 5838725143) (lf 5838725143)) (node (lf 16443187381) (lf 129752707727386) (lf 16443187381) (lf 16443187381)) (lf 140202833862815) (lf 14167680481138641207360)) (node (node (lf 121506840682637) (lf 140746616209416) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091061) (lf 120957285662756) (lf 16980091061) (lf 16980091061)) (lf 134706081112293) (lf 3309873)) (node (node (lf 1008911880453079192) (lf 8191291194421656813580) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027382981) (lf 1802332) (lf 14027382981) (lf 14027382981)) (lf 15906726117) (lf 3195245))) (node (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (node (lf 15906349233) (lf 8117288053041151606810) (lf 15906349233) (lf 15906349233)) (node (lf 14832853203) (lf 9445804930211334963268) (lf 14832853203) (lf 14832853203)) (lf 68726792364093)) (node (node (lf 1261038683667218440) (lf 138555109113976) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 9445471644047699640352) (lf 3825639465) (lf 3825639465)) (lf 70925010329633) (lf 3162371)) (node (node (lf 52228882882575) (lf 6051225687487578062860) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 114360215797796) (lf 17114325179) (lf 17114325179)) (lf 61029808365639) (lf 3440961)) (node (node (lf 15369281699) (lf 6936669404126758780942) (lf 15369281699) (lf 15369281699)) (node (lf 745551) (lf 140753058660456) (lf 745551) (lf 745551)) (lf 139654017663206) (lf 3252619))) (node (node (node (lf 95668115988614) (lf 2064508) (lf 95668115988614) (lf 95668115988614)) (node (lf 11142328850567662002214) (lf 114359544709146) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 68725718556701) (lf 130855843250256) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513899808129212)) (node (node (lf 87421711769747) (lf 87970057289736) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622809) (lf 9445579730438756728864) (lf 16711622809) (lf 16711622809)) (lf 1153045214564942032) (lf 3326221)) (node (node (lf 122608365592731) (lf 8191075021639542636556) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115691323553) (lf 1441840) (lf 106115691323553) (lf 106115691323553)) (lf 1908841) (lf 3293515)) (node (node (lf 11745435815) (lf 8191093037137563779086) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 122057602613296) (lf 1712209) (lf 1712209)) (lf 8121131093) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p25780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7c1a580f901060a0a4a8c29d04e124ce5d383eb17722e9c1fa83f707e60fac6a58951126628dc51c845d0d1e36bc26480cf1b8124ce70683e10b6e1f0c3e687570f7e1fac39e87270f7a1fa438b83f507d626fc4bc837307be0a9415482751b9224cc10d8b63004201f40a6817d156a044407c832b033e020415980d5028a02b24dfc3f507d62c5c4bccdaf030237024a8c3e11a9616dc3e287a50dfa2e9c1fb83eb137e25e44a88da513d926fe1f983eb137e36945894979974e0f846a585b70f8a1e9437e89c107d636bc0be89791b4a265a4bcc97914b604546c449c187ea0fac58b8da51381352e32a8ba707ea0fdc1f983eb1be628dc51c845d1a9537ce5d3865507ea0fac6f98e0d87e60fac63d4df39be631fa705c52719ed38266de87849c0f1efc3f587849c0b09d41524df39b5e06046f94e0385aa0e52700c431085637c21c8c0c3072137fe2158df49bfb1b6436a82f9072937ee26480cf089537e60ff82949bef1e34395c75b0e5537d66f883e89be71174276868f093a10542644df18b5616a42fc4def82ea364a6f6c4e3175137ae1b981a29a9736bc347849d1a9613226f4c1f11bcf0af416c4c639bca31941fc8c629bcb0fbc1f68c728e8b11746d787450999378e09d849e9bc3089402a4ddf81aa02ba6c9c4f51b25377634b84cc9bb71a3c2f14dd986ba375e324830e9bab005c0344dd3824e01a26e8c0ed05b1373e27e840a9b9b03ac16c4dcb80d200841364dc9807601ea6e3c651061d3716278840a8dff1d6c37f4dc3821e36226e0c68f08ba0514276849f1b7613226dfc68d0bc51ca63e687288e271c4c39b4dbd8fd61e6a141c74d0fce1cdc141474d8e9a0b2a6ddc42d089536e627a868f099a133c23280790086112a6dbc4cf08ca112a6dacd9d001201e26d9c7c319e212126d8c45d099936be22e868f09da13326d6c3f1146136ae08f84849b53022c6954da7807601e26d2c11b00c9368e0458da188d2041a6cfc49910bd367609f80689b3710246ccc2a91b2f1cfc3c54d9587c2361a2c4c589074d1c8603086f50dee1fa43f587170dde03e400080548c5718ac2fc471b8d6a0a920b2c7cd0e3503f62718c92817b03ec07e80bd0e4205926c9c68f099936462948b549b1f087467e4d879b0e018a6c6c65f0242362e2db8d89998a01926c3ccc50b6d361664684e31639360e1f88a3c9b03089467e473f8f4a1cfa6bfc175099535f63c6879f08060f7c2414d7b82de05cc16c4d7983f232e26bbc4e3081135d63d287c49ae70bec0784d7187ce132a6b7c0cb089134e61af8d389adb0cc4163830d004a07746b5c08b002935a602987018e021fa437647818f020f926b3c7650f0935960318d638806358637f875b0f19357e37c80550de31f7c3784d5d8fd61efa6adc75d056d356617f8cd69aaf0b44166818485fb0bf43184d5588b6057407c4d5383660e6a6a3cd4700c5354638187658fd61d926a7ccc70de935266a480609a9b16646854d4b819e105620a844a9a930e946a3c6ff0eb61db26a2c7730fbe1c126a1c5350bf134360c582b6999f0bf469947e586c617823a3c2290596333c39a47218596343439046e98dd21d1a3f1c6430d311e3e3f8878e8e930b2c31387490fea1f823afc75f0fce1f923a2c6430cf5062e3a287e2830f061c16a818a9a831bdc69fc7eb0e4d34f630b867c8e271f9c3894d3b8f2a1ede3e987b68fab184417986308e1f1c3c06e46eb8dd61f542f547118e8a1c42289c5130af11d763ae87458fe21d1269cc64f0d3934de3758749059534d606e82cb199e1c3a699c60b0c611ece3d987f50e1d34c63d987f50e690a66321869a852f0a5c16982989a5f04ec0e04d2d838a0832695c463020d1a0e0b5816705b119fe34185ed0cfd34a632483109a4f031c692c4150891154630986810be615422abc6150d01154e102851b0aed0e7e2a985ef0aad0e6e1cf82cd07352386307863491bf0b341698250918f231c46f86a911c1348e09f8d21804601a268fc3590d39347617d82529a3704dc3ddc01f00d10e4617b81ab01e10e061c8838105b116263b585890dcf1b9c3dd4cf599ea346667c8d178f8234563ef87669a270bd41298d1185a60e5a687c01f028a01a2140c28105961cdc686c7e70e99342e17e86369a13149c46c42558bda17d421c424f849e0b3c12a4d0785fa18d2682c2ff0c6d340e28985769a0318343174cff819e131c1b284490bea1a7267ec063054633ee37b87eb0e7933e629383a699ef018c372c6f90dca1d9c1d34cf58a4e16d2679c6fb19e31f343ce4cef8a5e0e9a676c5a319d600340e585790a9a177c1d685c50c9a185420b85f899d7081410185e099d3088402a4ce78b460fa2672c76b0e671e943994ce388ca17e2670c27b00e1337e23483e88e631cc40314cdd8cbe16e266dc21b19b300cc02a4cd78c1618ca66ac2f70739334e22085eb0f261fc43eb476f8fd21dba668c72f0fd61bba3a1c2cb0e86333e3fa8748999b00e40384cbf86ca190c65f4ccb8dea33263f4870081cf039c16c4cc78fd21c5a662c7c50f4a1bf2398c1d50df21f7c3984cc38a5216d2660c40d088132fe25f86c30d39024e049809d00292376104857c916b23742c188b4997b031c2244233848a08cc16c4cbb80920ef21bdc2dd062e0dea65cc50b0ac507960ec81e50029) (q (ReplayFast.packedGroup 6 0x1dec1f2474b8efe0f92396c77907c90b2e3a882ca8e1b1d3c16546e18e960b2a0e1c72d0385021e3868086800f1b8400346e38dc6001a36fc6df000d33361fb8ccc9adf10746b74d4b8846127a69fc2d901d60af40564d318eca1bba67dc0290862322e2a783ac92ef11844bb4c87850a0b623e7c7a50f9d318e34385d2987311742778d7e986f0a342f04bb981d22ee2619c38f179d30b62978cf6979f00f45e74be186fe0a2c1584bcf807e0b625dccbb9015d1d1e02a805305d61d1a5dcc00f00b92d8e6988228962f0e9c68b85b4962b04fc6ea46f38eb61bca57fc40515f31e1457bc6f700c12b16309867a956f13dc2054ab58cbe121254ec23f05b1295e022828f00f526be20b846e935b05e416c497788be17e2464cc6307e60fd4643479b84920b623a9c2cb0ec21d4a38cc7eb0e311d5e69f879a8d731ae45d383f714421ae40cf8ba707ea0fcc14e8757021a25dc61b8dcb135e232451b8c2d022e2a740b4808b00fa041c0828291156d23261f9810d053a2be4087811d153a30b404584631a5604240bd88c909ee30e41cd8ab092ef1d5c08686b9033e0a743fd8dcb021a258c3df87cc92c711a40be8ab48f9b1f344bb8963022626b23e6c7cd021e047454d47cd95ee045c52b47578d722e9c3ab87cc92fb1bbc37bc7eb0ded1f361f98c228eaf067c3fd819f0d721f344be8c2709a60a746e2839b0cfe1d5c562897918552bae0f3824e958b30cc558c37910b51d5e1f083df0ead25e61bc865910bd1d5e57b89790ead25fe1bc8c2a92f32bfc32c8af68d732e9c35c897f07e60fdc51e47c388ba127a35cc6b9033e2e9c1fa83f3053a25e408687fb1b9e2ac46e587c302d228dc4e747c3821a01f403c8291001e1f0c27c89cf020a041c55bc46d061d2ac65588d1b13a52ad63918106939f2ad44e7811912d92ad608a812115892ac6086811502422b4465789c182d236a24bcc19f0d722e9c4bf89c107e628dc4bc4aaf8c9a1a7252fc65f0b6d296e1128063147333ec1544a3789f2102a4bfc19f0d721fee279840a8d731ae43fd8ba707e60a7451b810d12fe046c08f8dcb139d25fe0868b270242372c4bf4a378ff62e9c1f98c99033e2e9c1f987fb0d7225e620584d312f232324f6c03b12d7006402e47c58d220a442f146b9974e0fcc3fd86b9021a0a746e587c502362712464cdd709411f165d387fb12d51ae63fd819f174e25f41f9829d09ee0e6c3e28dcb093232641f986b916660dd446447c587e632641f984f707c2327432d85b70f8a1e9437e8065138927061f98c9892fb102c0cf496b87e62c724aec95d0236044408f896a92bb25f4090811912b925f64be811514bd25e61f083df0cbe1d5a3fdc7cd033e371414e839b0ff625e41b98dc50cfe2f8442f89bf8cba2f3a4bcc29d033e1f343fd8dc50cfe0e6c1b98dc511920dcc5e989518cbe217a3fdc19f0f9a371433f895116420dd414e8dc507361fec42f49519b8a2baa499c86110b21aac42e48fd87be197447bc4e50909225621a8df48ff7196c32f8b2c8faf0dcc15247cd833e1efe275840a833f2e9c1f58c1f174e0fdc1f58a35033e2e9c1f983eb0f9a2e9c1f983eb1b4e2ed44898ba707d60fd45dd87d7174e0fac4a8819f00fa09d46da83e1054a1cf43f587bf177216dc32d865f1b7232123ebc951033e01e40048dd300fa0a445d383eb008601141ba8895061a09d41f087d70ff616da44ac0790086322c27a868f1b6e37ba3fdc37506d21efc3f5873d054608945de8bb705b213d4347862d0db51f5e18c884e8f9b05d45da47418eb61d023e1c1bd03720bdc1cb479d8db21a0430586da8ecf13d434786d88baf18b416c419f974e067c2eb47579b6616da38bc22519b1175e1f58c1e864b1f5c2f5419f974e0fcc1f58bb5174e1d9c1928ba70bae067c47e42df803e04b404580b4833f1e741f5817d033e044408f8ab0833f1e740be814d07d60f843fd85b70f7a1efc3e187e90fd61f3438b87270e7a1d5c1b9832b064e0fd41fb83eb054a0aa40cf82751b920b7c4bc88f685bf0b7c1a581f701ae0a0a3fdc65f17651e761f5879d021a044408f8da315611e761fa83eb07c20f7c5dd87fb0b6e1efc3e187eb0f9a1cf43ce8bb3090a13945de84d306e61a3c26683e7054a09d42f147fb8cbe0fac63c4723801e01e22ebc9ed174d0d9e3d48722864b175c4df8507174e0fac63e8ba707ee0fac51a8ba70bae25444df829d073627b426983eb112a0444192817d155d0c96088810d06e611745d383eb07c224cc32d85b70f7e1f0c3f587cd0e7a1fec3ab86bb0d0a134414e89c105660a941928275060601fc1b380450086379c13649339b522ada44acba70bae26fc4f683eb1129232632d88c8912b0dcc14e839b112a0dcc4998c8093db0fac58749c1803e0a9413a807f001e010c6dd80b4937f2e9c2eb83f307d613b463d49338cb6367a2ebcba71266175c47ec3eb07ee28322ebce0d0bae1d9e1f58bb88baf0a741cd85d70d730dcc42d45d788ba0a741cd83f507d60f8458c8b170cb60dd42db87bd0f7e1f043e187e90fd61f7c3e687170e7a1fec3b387570bae05340be8a5b07d60aa41528979021a127c2118433074a2c022ebc45d1b4e133447e86850d72188422e84cd0552083c1128b1507d2175c464859b0c261d124bcc1f707ea0fdc1ef83270656) (ReplayFast.packedGroup 6 0x1ef42db4b639ae213241b2869a8ee300cc377877100a601541d982eb16c53d6e2d185c49bbf1bc46ef4453806611442294edb9db6367a3d8c7b10a653d661f3849e9eaf010c1c04f5589da38827a9c4371b953d462348f4f825a367a7a6cf4b1ac23caa7a5c11d00c13d2679284029e8f118c0844f459c361bb27a1c12502da367a7a0c5411afd3cfe0ba80789e7b19bc27d84a107ce171279dc5f70b593ce62d385a5086210ac2fc4f3789c6054479ac3f11e5e100a799c70b0f193cc639687829e5f1e0c66488c89e5b05440374f2b89c6100a777cdb70b3e3bba794c78308013c9e3d78f258de61e32003c0070dc3021c3704f0f9e1e0eca791c66f09391dce3b987869e4338242444f1f9aea3c763c584049e3716d478cccc500c53c5e3d78f159ac2018a789c4570e9d3c460ba87ee9e1f160c66c4f0d87f6056c0394f0b88d20632784c1ed01613c1e3b283a49e0b168c2f14d5187ee23246a883a69ddb186c7764f03847a08b40f28db981120b623a5cdb90e953c061d3876b0eda1ccc37981d51dff000c02a4efd861e19441f447a38f4612ca668ccd103a9339667281d49df7321c77cc18100f13bde00780b29deb336c2978e169de7119c2328ed29de300e41fb806e9ddf1dcc1f24ddf874a377c029445388aa114c1d8805301763bba6efc4231bbd3bbe1d283a707620ecc213850b19a53bb60f682c69dd71a3c2ef4ee99b4e0d846e44ee78306369a772c27b00e53b8e0848dd9020d33861fe8ce09dc304cc034462385c6188a76fc2d705293b7621183a49db70d740844ed982fa369a76bc51d03953b56236846b1da714e42a485f88e131f3c3844ed182a22322767c2050a36072a766cd1507493b2e227872c9d930b6407689ec9d8f033c226479b8b3e16d211ac2350f353b1622d8ec387f21cb2643c079190e01ea760c28f05220b6275fc42d1cdd3af601d8db29d77060475cc18305b1321e1b08c86883b10742254e3189b238c275bc27500f53ad60988eb3811604226e3c3e91b8e0422758c45d09392bde57b86ee9d5f023422184209d5b078400a4eab859a06226dbc3f51b6d26b60bd89ac8f2310a43bcc7910ef13aa673783e896c707e45b18d788f1f103422084290f1e1e4a753c7530f321104660845309053a9622b815102ca03e2751c01103e13a8634785089d3f03643a987989d3b1ca43834e9b80960b6274cc3fb02b601ba74bc03907ee05440878e9580de332c0304e938b46337a748c4a31bb20422747c54d1afd3a361108cd89d170bc40784e89805a014a743c5270dcb1b940304e85876635140374e638c22398a741ce731999388e00d8e229d030bd41264e7f87f60574039461d815a18740574e7d82ea369a73dca571af6369a73cc4fb094139de17782c69ceb14ac67b4e738e0639c637b80629cdf169c2d285f89cdb02b4057861d058d39ae1d982750ab2178205bc0b703a539a64bb85f90b4e0fa2733c521074d1e8e3a787a291fb168c47e4e4187f63902732c1c70ad2147a731c2f30c65398604684209cbf390c66c4e5d8766351466640b7856602c605b800b0161396e10d8d5f9abe018a398c0030e6139661108e579c5634c669880548b7b14e42a483a912ee128c2de83e89cab11ac2fc4e538fde0a3452b817302de35ec119838f0561394628581f90ac6181c3d0c7b50f4214ca727c5c51c9b19d44bb83e89c9705a47064e4986b6375a723ce430e2d391666d8e4392fa018a3d8c7150f6139060ae806e846308c402e4e3f8cd217e271ec66f0b8938ee35086d89c7300a42a683ac9c6f1b7436d86430d41350e29f8d428ea314cc3d687508e1b1edc3864e359af601e403e804305120b62719c07900860b62709c3fd1c2538c6228848281cf03bc0734e2f8dfe0182716c6f500c138ae29583a69c532bdc3b84e278c2a19f2712c76f0dd9388e120805c9b27364c3478e109c431a3c2644e1f85b2387606480cd0029386e664806e82cb0594383806e9c3319542dc4e179a620e9a70acbcf00b9384e0168ce09c230f9c2ef4e0f822e01923f8c1c70fe10c9619287b49c1b04946cf4df3848e0ac26f7c289061d379e22887809bcb071400a4dcd88ae03ea6e5c42f0bf11d563aa87f89b83009c1d64dbf8b6e36ee1f184848fcf04943f3454f8a7a153c2fc4d3f804a34fa6dcc7cf0ba136de2ad83b29b6b1f3c3ba4db3803608e402e4d9f8116041a619c37f186525ae074896a9aff009c21983ac93830a3403d48fd8ad61782464c02d00dd1ff60718dcc8feb15b42cd47f18a6e159c28f47ef851a01f23f5c02d00e11fa6023807e8fcf022c05747df899a193e327835f061d1f7613d8ccc8fb705746aa87d9800201ba121c59f04f6174a118c23104860b623e9c04700f11f2601686f5199201c23d7c3eb08091ea608f88fc86f716ac6df4345868a0dea3b0c12513811d6e46483eb1bc91d563b087548e2b1d8438a474d8fce1d3238ec75b0e391c2e3ad870a8e9f1fac3a740078fd6001a397c7eb0e5d1e5e3d487968f231ea43c847ad8fa61eba192c7f10649021e3f880868f4b1fc43f747a18fe21eb238fc7f10e3d070e3fa81c28eff1e943fe47598f4a1d62371c7df0dc51dce3ef87728e5b1fa439646df8fd21b7a3bec7e90f911dee3f487a08bd71f742f547798fb617aa3a8c7d90bd50f963be83e48e9f))) (q (q (ReplayFast.packedGroup 6 0xd5c3aa500d803240327cfc3f71f3d3ff62c18ffc9f6f13ec7db4f81818e3e026bcc5831af10ce619c90588fe316a43f850a99ace3ed2853c88510c242963598886a1471014850cd67074d427e1e4857d1cc6166a84ec0c30319426e231812b09410a6e1aa829aa13319dc8425097874e42566b38f68a127114425950918ca216b2845c0252115407e0638445203d423e34e85e28fcf006407487e68fcb1f942ef508d89de127a845c2c120be1ff478e4d4b874a352c0304da9826236a2844c03300a5421e1f58fe8a10b118c09a84a2a107168c2f0508181d236ca83fc27b19f935866b08f4a8f971d943e54bb980322ee283ec305096941ee4be8056a0f3025400a448d891a0fa27e5c3ed1f9541de0168e98a0eb11442425073844a34c467c4e91828a022c2318e911e9d258e0968962a0e3183c317506f9cd61bb20eac00303a937d6215848b1be941b622883f30e5937be236807d1bde4182835c5e10bca0d942d59069897e1a727a1c4691e85419e11090169e5f0fc47978f2a99cb33941d3501982b60fec26c8451203141961f88f2aa0c70fec0374ec388a23b0a724c03b13811d560d58fd28d130cd47244305869a190418287550d1141860458104a0bf012c6f2495d8bb60fa2304c609056d1f364ae87cc9b1336242dc505d86b60a4a82dc605056d416617690578c2e0b1a82ac6cf05f2335a312c6010c49414e1b1869ea0a30d0c1ad831284630d6c2f1417182e205dc1184e1b9c360182805cf331cfd353e22b900b1a9e0192827c15b15752bde016861195ee0152179c61105e618d2826c2f30c220b1a735c3f71cd51d3619f84a28e6f1d3439b827ea09709d41585049a092297408b8b1aa093043c08e8ab8a08f2a640878af4a08b0454821c11b14b90ee61dc89ef02aa28f21dcc15d02a22c72068c0d107721052820cd451b6d406680c84b28f4f1c2c3d3433b86760e6a81fc2c11e3940f61ba865d0d7540ee15182e5054940e60908064a06f0fc40168225202940d611790338ade34b2818c45d2061020e04180b901f140c627584cca05f04b43dd4f7599923dd27e2c3fb1f8940b67928408a00f011c3c590070f9e0f8c2e7502b88760ef2814c0391b6d409e18c81a29c1338242425025851a3dda798cf310801408e01a815700dd40860458e0d08d634ac80fc61d087202ba80ec14d06d2068a80dc3f51fd140663d3870b00dd405e1f8802d202b10147928054a0271ebc7928cd89c4b00cc66c8e251b6d059e0998dd4811f023c0b38106a023047c6f5500f825e258a806c08901ca02ca805c11701f140262a5853b0bf1401e3c587830f9e1dec25a84b1029a10ec03f83bd04ea15642ea500583521f4a801c4d507da101a800c3ef07da315a7ffc65f0b3e362a7fec1f91ff7142c2b24ff982b63d127fbc15911913c3e3c287830f0e1d943b786f11e1e0e9a7fac3ef080d3fce2a5853b12ed3fc62d18f6b155e0fa23f9c7f319f139ae01c8cc90ede39ac0384fef86e60aa27f6c457022603e27f5c11f09b2114455a4e59805a39627f4c0330765352e0868d4a9fcf033c2244fa7890a38be717879e884302442104f2382ea1f4a74dc45d09da3c8a164cfa700c9038605f8cc081b7038416480da8c4b0b8c312404980923a6a7f2c7db0de93f8e01683f10dea1be466486f100e201bc02a805301720d3c0fb82eb1a693f8608a87da9fbf008c1d64f49805a0fc47a480529fbb3ccc2034fdb802600340594429881a10a27ecc30f02113f5e39487890805358e6b180608e93161c10a87489ad300b41f88d6911913f5608780609fa70bdc1cc4fd1818e112a751c2d5059a03c215cc0091d45062e0c582b89f9f00940598fcd802607c27e5c4dd08053bde00c8ef700b93f2600e83ac87630fdc1d84fc787e2100a7e2c15d11913f0e0a380b08cf3125430a86789f8312fc1b2869e9f7f071400d803f00293ef62a78fb89f77211442d8317109d3ee601483ac9e8b00b47a280548183031406080149f6f050433984a49eeb1e0c20247db998e33241fd87da8fef14d44bb47a580723dba331c571077901b6016806c8c7318e47ba86630f4a1fda039c3f100e53ed61f884048fe7359c20246238c02188a374c6e90fe5351e6a383a49f6700b402a4fb1805a3dba78ec0250159067e152819f0e7e3c727d7c58f0a2536e60128db9015d3eb637a80629f57167c1f7872c9c3700b470d86f4896f053421d84b69f531f6407c4fa799e6120a7d2c45107da1d3a7d1c6f90dee34543c283a50806108c26984a49f430fc44644f9f80720eca7cec36105293e6e34384b48fa31bfc3e84f9985f609421d8c03907613e5e234816d09953e56075838f03813e4e074801906fe0e2c1c78e6d179e02241184f9182d201e27c7c1691b4d3e360768f8b857602b27c4c03307613e1e6b383a49f0b08242bb47ab8e2a1eaa7c1c01504060b62322c6450c8e0fa27c0c2ff01e13dfe1488f7d82e601f27bdc13f093d3de636d86d90c16341a78dc5291e353dde023807a9eeb18e4344475f817203721bec3490d660ba4312875f06f93dce67c8cf51a2a3dc61f0878708093dbe1f884051e6601c27b6c6430d391dc637c86f71a2a33bc3b883a69ed711741f44f6987de10127b3c0331ecb36dc7b1c7730f5d3d861b286a09ebf195424e4f5d893e129422786550e5a) (ReplayFast.packedGroup 6 0x10fe3d8804f031e0e842e38f7f14ae31dc81584a707da135480187f3217e1e142118765074e148c21f8137174e011c8aa87fd22d140ae52b8f7f0b8e3dc402783a11af204dc8158b6718d238cc023915505a235bc69f502b826e3c8c79f8ef916b6003c69f4e5187420f5263bcd9d177d1ec6601801f031e39441f687b1224613548018c770f06011c3bd902a8f6339441f684a7009e063c1d08f7f14ae448c80187850f621d9463683a5008e455421190d4a247367464850d59ade04dc8b54e51831e394463b8f23193131de63b8c6d194a1ec47b44e5199323c8c2e38e5118d9424e1f684050f0a1d941d385230f061dec6ae87f3094e3dc40c78dd31b3a435426a9123212645fc2cf913d14be46061318a78a2ff10fc5d650d597a2167c86a8a82a2fb00247c85093808e40ae3e98f771f3a0534104902b21251ece677852f22e510fe80187830ede0fb47c490030f0e1bc43c1876f2026421c844843f044608543d985629af300cc1f587af0f0a1e0c3c387650ede1bc41d28d79074d45ee03c800f015a0bb40db5179857a02c2728d0130f5e086c72851638e9a26645e2891522f239f48b18bc0a2f32c545df51638742400c3c2876519de458c59e5177873e21e28bac65f0b7545ce32f913aa2e3078c058516f8caa108c252516d89c210228b5c7fd015d18ae16c8a9d0c56166a8b4cd6f015d3c3e32f811909091ece3d980dc8f631e1c3d886f119b51ec63c28765074e0e9430387870de21e0c3b780331e1e3e241d9908900aa02ec28582230f6203726bcc0551f120ecc84480bb1af1459e17c859a9af73ddc3e981731af643167c182091c4735bc1de422d807603bc00d8e2300ba1f4c1168d7a81df006c07790c49c0f381c2dd516586aa0e5a8b1c03b21c603a4116823d1c4635ec3e9516186aa0a523a6c74d1761345e1d38d170b713b0e2cf8ec2a2bf0dd458c515d829a36a2229c76f08a61cb277fc59f07ea1cb23a7c59f07ea1d3a672ccef0a5e086c3b68ce50de63bfa3cbc79701c1334e213842519a544fe1ac869e9f9f014c02a80d5041e3f3a889d13f222609c23a6c74d1331456e3c28d768e9b1d345bf51598ca20c428abc15508b612d28aac3bd0ad60f728a9c5750779394601983eb0f0a1e0c3c38f0f0eca1dbc37883a5074e3fa47288054a2a30fb43f9474d8e9a2b8a8a7c08b031135e66608d3b1af1448e5a08b4714ca0fb4891474d8e9a2f1489acf7116793eae10d8b6a8e9b2f143a68fab226a3da46bb8bd09f571d347d58f69178d451e0e3851e9f571d345e287850f0635743b283a508462f1c2cf85b70caa451c2278faa8e9b2f143a6914f1aee2efa8a7c74d226b1e146de8d5d04c62efc2718dbf17191d36131874d1f96101420483e10d72139c0238f73162e14845e08bc31792443c2b58daf03022a7489f862d0b351d3613187850f1a1d9439583a5084644d45c68bc109ba44743a68a80a26b1e146ae845d229e195489a83e8a29f11748a3514d88463f3a8a5c111034d45262cf85b69b7f197c08f8dbea28f05142514eb3825a3aca3d0c50b0f42158a8a2c7871f95444e0a382c1074a0e9c2118521222602d417d8fcca287167c5dd514184ea1f5a890c0ed224144fe760807f1a5a3ae289ec4571f553b7e16a8edea2771dac6ba85ba9c47388c1e951398a5e2d3289bcfcb080a0fac63440938406024a89ac59d0b6d31de1f783eb18ed44ce0a4826ca26310146cb82a2a25f00640728089015d359e6b38e2aa25b0b4c0c4512b847a08b416c5129886a17e2893c12f021144960f882c104e1448e2cf90d4a2430af478e511f81ca0224069511d82aa444288dc147093d3dc6677852f1a2a3dc458b51198b3e2c5a88bc501164221c426e8d84a22b0d6c14a511385823f0a888c1111bd5443e0c182910fd11c8e0be87230215443622b910c9d2309d47bb474d85be04b4231874d1d2144360898482a2170de426f81a2a213115c79591079f561e0a882c4e7117d2a761178a9ca20704cc880c463094534b62b68d2c8967055422d84b2a1ff022c09680aea1fb022c0978f1c8f47114426c87a2a16f11a485b4f9d8fa63e747bb50fb86ae0e5287cc12d20c143de08f84d91fd61d5c6f550f58236068a75ac4631d6943ce272837703453ab601d804707b107be0f78eac91bb23741e28576a1e3045c71790f09df3010c77c50f188ae045c2424e359c6a43be16b90ed808a321a875c28900f943a602387d302de321a873c04707794396144817300ed438e07489ec9e2b3c542024b3389aa138459950e1823a38c286fc5c507ce127286ec3f51f113c3e1f580331e1d436e2d18ddaa1b342847e550d787da435622d872ca1a71be437886f50ede0fcc66c85831fd143460198db69df700ec77d50cf88b6055407d50cd89c613745e550cb8192030c78e4cb189ba139c65850c980f205e464350c782fa01e2862c23d00b9430e045812f004a0b0405a4e5588da3952860c6f7217542fe1d290bd9ace102285dc785200542e60ba807ca16f022c08550b58c360b1a859c5ed0be61552719cd7b1c6542c6295909698c70fe463150af81ca27b2856c687110142ae1d390219ace400a80fc0cb203d3fe609290209d4b044c7524d4f822e353a3afc3fb1ff117ee1f58f2a85c30b843af437d8bf60df27c6c0191f19416628e90908eab)) (q (ReplayFast.packedGroup 6 0xe843be822d0076439407382851be606ac03b477d807e0e8463b877d193624f463f477d910600fc12b83a118ee167c36d8c1f0cb616dc46d87bd0efa318c13a8f7707a9236e641876104ae2acc87e8c1e910700fc7298883146e236c29791191925236e4418a3716c9220e01f8e5311b644642978882927b0fb478a48db985a2d1a441c6db1675100626d84008dbf14bc2938b76888f0fec39643e58cb245220fac1410685070e0248447077900fe883893d1b2634247058bdf04ae3eac0e1803f19ed070e32d8659183e28dc617403f8a420f940e1810d00ce1be468a83a508461b7c49c80e90472420477b803f007a07d236fc10d00ce1be468a83a508461bc412b85af027619fc092802d1f9e0acc3ea80670dfa1d645c88bcd150a0cac87886b71105070e1f28025039a070c49c80e904724204007803f007a3c740fac2bd17c20b620e1c523053a00b403191251a8e1bd437c80d508461bc4057805501020bac36f81f50452070c39a43e599ee095c5ef8fab1dba19542d8865b0cb230ec60f8c2f07fa04ec27c88db230e113c2118ecd07c93b766508f19229136ce27c8edc9a13364c6848db30a4e0e9c3b58d75143216ec32d8a069b6724f451f4d0984ae441a619cc331b65236e27c84a0919b167c2d948c58b76231432a86b50d661aa44668d0911b613cc3ea8d390685441e49e8cf7168714bc2938b4281ef053407b4eb18b6a0f842004d95a20e3da2560c013001a02d249eca0f1b2644ec6ca9141053a450c1e88a37127a0e2c6168ac089030f8c2404ac196da0ff448480630dee2b0249ec57f0b5e19fc49e91191d6214bc8878906a28730b41e885c70afe0a7448480630ee20f145ad5141985a2dba89dcd93179235ec6c9913a927b15fc49e80630ee20f14637513b84ae16bc51b867f1d6221fc7aec659171d3b762cf85b71b161f040868d151dba3d7289bc67f1d63196c43f4d3f811634fa702c52f227633ba6cacd951d6238125afcc2d16bd38166ca8e048ee30fdc3b84d959b2a2ec2892c06312fa3a22889c0630dfa35d48a185b6a21f1d1c03150fd8cb604546c54d959f56364c12b8a4514423c5432d8d948adf15bc2cd474787fa00b437a86f919921bc403780710e8e014a83dcc2d167918fe72a810a864b18fc1924f879f0e101283ac6db178d412e07381c09fff0f4448a4fab87e23c52697c0e91a5d3e060908ffe9e0f11cc3964eb1985a018c37b87851f6a2d7a702cc2d13f9364e6e78d7b941e018c37b87851f6a2ec26bcc4231e0d352e14586910bc9319601686f90de21bd46648c6507fa01bc3f5874781720d3c13e87469a2f0fcc3b84cc78dee1d946a54ac1805a1bbc38180550fd6083c82544778eda1bfc03387630b3e3bfc23b8d1691ef196447b4791893a1c6e2508423021a352235cc463026a128231ec2c121f918e609891008a8b13ac7584085810a2dfa23cc521229910fe0878af8816f000c05b436d9d8a1bd21b5c03b01de006c73e8d7a842b086c83d8062817b136483a4085976208548c58085017a10fa07dc1751b2502f605e80fb00c63dc478a8f170dfa1bdc5ad83ed1b2a1cfc3c280470ad62d9c2048d7902ea364c13a871b16dd03ee78a8f1707da31b407d8c99008e24ec6bc8fab04ea33f210ad18b010a10fc1b680bd831e01ac0318f151a8e3c5c37e86f50dee0f7c1f783ed08461cfc6638785194a31bc64d84091b2a011c73e84d308f219546bc893d192609d48b484a5054a40ec1518c29021a04ac18c836b042a02f4560436d87422f140318f151a8e3c5c37e86f707da3654211873f0f0a102423c84d30caa03ec1b6804722aa2f042b58175221e1fa46c98275051e0a9435a854519290db663391690d7103ee73e83c918d1021621f8bc51e2a365432a8d4700c61bdc3c2840908f2134c21183ed010a2c6c7588b1c810b10fc5e28f151b2a19546a380630dee1e14204847909a6108c1f68cf70a4614b47b48f171ee21bd466386fd0e7e02141b68b671d622d92042c65508f2134c21183df1936324c63784a51c0a043431c8ac101f203ec042863d0f2118e60be81350fd24504614436d887e2f1403186f70f0a10242738f151b2a351c23c8cf70a5a14847b486fd0e7e462c1d09113008e0f248aa8f7704ea0a8c15287d7041e0db40ce8639110217747c08800a22710fc8c58bc500c61bdc3c2840909ce3c546ca8d4708f23c5c37c8d15226e31c48898c669c0b05340cc8e050fd1444e01283a70a42017c6d7818103062a7489280112225462e21f8bc52313018c37c8d1519f22f0a8a7c089229d0cbe1a9832f1bad461e09d84a4a30b2d8467b5183844a38928bfc379034d45f60e3801496c314bc2938b6088b3168422c872ca2d708242bd474d87de1d3236dc3ef1e290e261c486daa2d30504252516385da0b62891c52119ed43562738408a1273ddc1048f9ca0570aec0584dd3a2fa374a21fc43f176118ae04684388a8b15ac3f884ef08ba111c22184cd0d2617e42a2862a9b3b04ec69f4d7982ea01fa2eec5dd0b351ec62ac874a8e9b167c2e8443f8e9a26648b18b7f0f6210fc0109134887f1ec421f90930f62367421f8dd3009e35e486a902b1ed1435664d8f2318dd35e63d88d9d1ba6013c3d78d7920571e0c89e902b1575367621f87b1212636740278c8d20570e8463bcf2307a9) (ReplayFast.packedGroup 6 0x3fa47788ccd017607e41a78bd905963a643cb46c98d922ec25ecc2eb005a1fac03781f716bd1b2650786c912292dde22e813b21190d7675a8da906ba097c1878dd70b4e17125b9c3e709452d860748c331f251b2603186c91fc52d7e05c834f1a691a0e3418d9e962f04745df47c389d61f0a584c1511fd92b1e19980b4956705bc5e24aada17a0e9a539c11714c928d61fe845b02ba3e6a0b7c16f23110db61e48ba682df05bc1e8836c8f97398c319860d03e10db61b68bb08edb0b6414382b106b2178a1b6c16f20f60db403186db0dee1e147e5876d1c923af40768efb19351db678b83c91b5a3c52143c2870ed91e3e0978d9e8ef30534778477187a22f0a3b6c28b05b11b7e6b0906482df05bc48a4091812217e20b7ce0b02dd11ce66b86330c1e128a229c0250022010c6f44429870a0ac21c8cda91d6a376431c416f82de2f0a116c9c100fa0ac4004801100860d5c8b181f082df05bc229907b19ee148411d80630df21bc437e87591a8e108c14e802504ae0f141c8836d085231bc61480331a2e046c7e78c9b05660af477c822d190e32a4022838105b20a24158442999ee351c03186f90de2345437a876f0a4614b42cf8ba70066437402980bb0851116605d805287230a3452b89c100fa0ac4007804307220d5c8b180b288a705bc1e28063185a0a7450786df174d10a63b783f51dfe43742398453081e10a422c87788dbf1d1c3b8416f82de4622364c0630dee1e1437a8cc907e2449446481971f8d19661f885d78fe62f0a23bc3f10fe505be0b78bb088e71dbc2cf83f521ba114c3c7416f82de39421ccc0451a5905be67b852102de0e840238399047611cc81987e920ea15ac8aa85e50b36033c1b285d719fd11ce36d828d178d0e6603186f70f0a0e647e5816f008e1b6c61683a108e61fa45b6856b22aa17942638b6688e70a345b6439982de011c67b8521185a00fc1d08adb04760e6481987e908e615ac8aa85e50b36033c1b284c719fe062431689ac88e71b6c01f8b2287331b6c01f828d15d10db601f8ae282df0db4498836d0afe0a7451a802d185a44940318cf71a8e1bd42968cc902de0e6406b8e9908e61dc463044738dea1dbc892829d0b8e167c1fe8c651f121cb43c7847322250e660318c2d007e0a74584910f0ee105be1b6803f02de28d45af802d00c61be43788055041e33dc2908c2d0afe0a741cc910f18fd0e662b582b10bca166c12b824706b20be41cc436d9f56283a195c3f10f0a1e0c3c386f719921bc403088c903223a22123c56b0bca1b242cd422d8cb60ddc195416f9762245413a8fb1141d039e34289330d5a1abc439403f807e08b46e4803f045a00ec872828501ce00fc1428247045a00ec8728e4908ee05bc1b6447788ee19621b6c247007e08b4724836d177505be01f816f045a392412387cb07260a1401d90e507fe0db436f83a70ed61db468a8d750dfe1e1c033810d1d62134c82547cb97c61f2c5ef48c5825206da123c03f048e08b601f83a1045a0a347bb88c507b1238e7bf8a571c65231601f8e530459196601f816f0dbe0e9c3b686ff00ce04345f1839309fa06f40e081751c6e0dae17f8e32845b08b41b5816f1b9e32a2116c36b045a394401f8f2306d6196449e8bd88ec73b143c14477807e1f2c2cf8a3716d22d0c6778763179a231423b8baa918b3c8c3e98169150a3b145ea47cb8b3e33d223ac46f07d10db667b86db16c10dae1b58dcf02de2f221b5c6db176108b65dd8bdd19f234543c3803f0f5e0dac5d6416f88ea00fc01d90e51b920a140b780e781ce3af20b7c16f007e11d47c78e491cfa08b42d783a1073e0db44624475807e08b41d08475051a3ddc1ec47bd871e38ca23ac7cb08ea1ef429383a70ed635d42dd865b14e51ef61168bdc8efb049469f44758f9600fc0b7822d0b3e4464293877d00f63ddc85c807d001e0114021816902e6095c23a865b1f0243f45568ac707ea36ca23acd9d08e91df688c85270a4200fc0b7822d0d4616bc144877d0d3e095c51b84750cfe196c7c088e30d0e32aa3bec289050a1ef43be4475a232149c61a8c2f07f211d2539c25717251f2e11685af07420e7c0b787cb118b1b7c1d3876b0eda35d437f85bb00ce043432d8bdd0d462e4c1c588c48f972d0c88c436d8b3e4464297852716e629cc1b680628f831f2c67c416f82de08b401f87c1051a295c7bf91851c660e3c11b82b08f8305bc5dd822d02de44642938bb68f7b08dc719436b9e463ddc1468bdd22a22f620b7c22d07421b6c3de83d3007e392473e822d0fa605bc1b586df074e2c5c68a83e10f0e10045ec47bd845a0e841ee474d8e9a1f3c3c58f688cb3394c5dd422d845a00fc32c8e530f7a2f1c01f823b04ae44647c084750a420fd41fc877d078a30723dec03f0cb2394c11683c5178e446423a852f07ea2d6a32cc03f1566091e12390e288eb19642cf91491b161ef43e0872d1a2a11d41d24ab3807e394c5e383a1045a00fc63b8bc11762236e2288d949107398c058422d807e394c1168a371926220c11d803f045a095c51b91190a421df446d8ab300f60ac403e8045019a0dfc1c782d895671a1c2d786a30cfe0a2434f88e30cb6308246dc03f110608ec88c85210efa28dc646477d9e7e05d427990b91df200240088045051207c416c82ad05e206fa116c883007e)))) (q (q (ReplayFast.packedGroup 6 0x544790c06f19921e0c83241fd83fa00526c8c64b0d311c6e22e866f0e363a6a605c44f1dfd25062718f211e5511363e98079008611321dcc3b914ba413c4f1492992422d3c494890a92432484605821b1281248610e82211241356e297852918a10d16459834511ae197c566cd0f177d235e1308bc4916709745c648b19b22311a43dc4371fbd145e28b81ca908f17dc2f9846e8b7336f46ae85b88a3b139426f8c8c88eb072c2fb85f30a3a11d23aec5f70bde10e2304c15b02a22b322c2c5850b0322c42c088b28b0b161c2c288d6868b40bc687825d04c20a7443f867f1a521a8c8df8d5b2382184c305860910a221ec16e83448c13182c30b8846868b0d1418b875d0c11356e8df8d0f04ba09848178d29053a19fc351884f1ab6211430b91c18c8a1a026adc2e90c02356a8dfc85b1a1e0974130867f0da2102a8dec04f01e10c36186830f011611b46e351bb85a60b3412551b982ba3d1277ecef31d5105fe2348f4f1d6605fc1318efca36f0fc43ec9064a36b3bc47998bde8fbf11a485b878f0fbd014e5ec80529c5338a47cf51b38bc6177c10485789bbf1d946ef51af821e46ba8d8cea3186946be3ed86f51fa946b601c918ea3570d5c1cb407f852201fa20cc419082e04228d4ce0f022e3f928d3c28f13593d7617790569a1b0bbc16c49bf8b1e340a32dc65b1eba309a32dc65b137d188e3008d0d0c45469616782d701e1463e74c8f331f9523064609155843624a61128b68918324a410e890687331ab4460422f845e0e62599c4e31665237610488dc84870ff4121511f8a76463a76dc08b1db53abe2328eae807b00f488f441d819e4552065c0cb0839067e2d7819ea11704e4845500787f2401a8d1c64b07d13f067e0905300f9468621387a09dbb0fac76e87dca33f022c0968469029a041a8cec0390d1e39762f185df04ea156472e519b99963d2a8ccc6f7232f1e14204519584ce412a3ecc7850fb21e0a6b3cd670809464e2958aaca323086c02a4f298a6a3ca28c7c1c70ae242f28c6c21b1f65462e2028f251d1133466688fb29eaf270452b8f56a3131f9414951878ad6339c8c2c5df0fca2aba8bfd06f19b545a613d8d8e9dcb0ff477241db83b639da8aac4bd1a4936d68148db5221f156c2cf83f50ba1429e85d8294a14b0d541b081be918f429c463910f0d5a4292460c6a50d5623028a8cbd91d1145362318131093d17662ec82091911421637f8f4a861311b41844ac7958e421273cc66f1cf145162908fde8fb31c6466487d8a2873324670511b89d6446a5bbc43316ed1d1e37a8cc91c261d1a8a0c1430f751c8e863817d0e4644ee022911500f9449e2cf8a5e9c0338047b54dbf89c63cac3c28dbd1aba36fa662ccc51e954466275845d0cee051c25047518a1a16c431d87509fb300ec03f451b840a146c2bc4dbb82a23bc22dccdbb0b712b1e0a3808b158e3ad26f2cc2f01752f3e045912100362f3c7ec80e51bca0b627ecc08b04aa187431e8439082e3f62450c8a511421aac44d511389b6438a87ec0c3018a01e2640d0fd192a1354640510f8d4a217a883c0e710ed43f626b84db18f1438e64e8c7b09c2323285ec5a50a3d42ee03d836100f142be272917ea0c700b4831460f8c1e18ca7b1cf63210d3c6e78d83e11e2942561f887eaa11b3da47998e1299fb086c67e50838b463daa840c24d00b9412e6178084a067049c6ea4fed8ce209aa7d1c6e500c604347d14fe38a8217127e7c10102953e9622e84a28293052469048419082212c18e885e917b0c8c18c88bc9dbb332476e4d7b9af601827cdc28d21051c8e23487229ab70c5c6ad83449f272134421831710b13d7e07880ac9e7f02bc17880b49e5314fc734479b998a1e6a70cc5211c32127278cc6f51e950c260458309224d122608f84889e17011c8634efb889217d479d4c898a3215da642cc8509b23222724d13d0f051aee32e83770d751fde29f87f68eeb1dd4130825d1a1e2ec45e28f690f0a357472491488eeb2ec436d89988b9f173c3ba45bd8b7a35fa77bcfa521753bbe61789189dbb138c7944ecd82fa01fa29eccfb00520eb4290853d0b6625dc7af4ec9875e0f6a75ec30302153ac6234817d020d39b661789089c932e3432f8bbe9c6705bc4cc4de988ae044c47b4dd980660fd47774dd7844238926d9c65f1855122632f84889b5b099c6244d9d8a4235fa6c9c12d1a41362e08a80669af71bdc3c28fca9ac30f3c5e1443f887e3f2a69fc3af07a534d65cf83c318d5227e1e18ba69127227c44781d1112534b62fa867a818f031c2264d179f963112684c1371ba933fe84a8cee99eb38ac68a9144996338ac4e34ca987de0fb44e94981936204444c04c8784c22662641c0c31cd930be6d38dc91906030c0768c2e99070aac4f648c582d22312632d0af1d91173e3e785ce986b030c0c441298216041c094830e8d7319dc35c4c3389c632c2618c4e5190530be01d8c86985b10b404680ae9853186421c85f70aa930767858108846f08dc11582d88b0720242c188148fb305443ec8fec95fb2bf408d812116552bf657e811d18612f8e3c28f6897bf0fac20147979f06081c16c46c98cde13ec86f40bb978602ec1e88d7a817702ec48a42cb9ab241540e040bb8d92283c1e291251a8e018c37a8cc90ede1be43788ba71f660bac01683f70762) (q (ReplayFast.packedGroup 6 0x1e023ddce6b0de91db666590628eab1a3c3ce46b1821e0544403417589de05d46d846338f92018a2c0c29500f912b63cd8062895300e48a1437f9d22360218fc581106d0c3609e8d2085e7212418b88528457152477e420189c2139458041ab8d4a20ea07ac3f12315031e1f68d66814b23a44d482211309028e7c1807a80b30cdc178805904020c3425480a520ae028c04a82d3072a06ac0d781c5072e1b140da80150092031c07a84cf0896106c26640f5a0c21eec1bf8c22818f129c06382f2814b12a4178805904020b4c1ca81af035606d418680a5094a418443f822b109e0c7c54d80f5105112a6178805904020b4c1ca81af102d11fe1dd917c8403080404f881684a3204c40c8587101108068b18357061a04348308201036a11fc8b1810d1baa3a8a100c10d22c60d5c186820120c2094423fc47f0952044408a89748953410c4b0447fa08e264223dc47b184e047c08c8a6288fb433458d447b984e2cac0888ac886a711ec1a98b0502222a8a23dcc13152a044c5794353823e046452c4251821a1eea115c10d06a6206a100c30d04a208ac8b1835707060804731810d20c2029423f84a908f611f425684af8c8a34f2256c10d10a6206c07a8ab888fb11f4256831f10a21ac464a44ad88fa30ac54d86b101ea2142254ce63109a21cc43b84cd08ce34f443a831f116911fe086906108fe346c319447f85e632f42f885f50cfa12a44268863104e21d407a847f063e2a6a254c47b095a215444380f5063e2a6223dc823105620b423d86ab19290bce25782f3105a12a44124633939e308a100c10d014a0bc4252861720ae08040e38c1c895730ac61184db183d0806052807d01d208046f1437f938a045455d42f3895612b4436420185e2043405284a520ae185c7ac864708be25dc100867b2012147c1dd804c84570d548b1420d86ae06220f7cc8121c50166178820d014a42d46e0904d013e1eec11581ef07260e04078805b00b20bcc2cd820504010bce5cf8de5133d0abe025915283df1d54178820d058e17c405290b51b820ce404f87bb03de08ac15782f300d61db4319886906fe3a8c44483d107923f443fa85071f4a1422444cc5b1bca275a434c1ef013e08348268339055e1db431982f300d61d5417882c70be2029485a8dc1012a028c3dd822b1fa6458c0da80e90fea472c44c81fd0b351fd644484cf13aa02ec62c476d85e2083416385ed014a42d46e0904d06b2094434d8fd311b208cc3fa463391461a9445242f3855e1d54178820d058e17bc2f880a5216a370419c904d013e1eec0f7822b0c6609448b1837f1d4630bc02d856f05e60f441e4909f1142141c7e8876d07ce1342319c75505a601dc7e981b505e6226c35888a285e728bc05d895a855f08348268868841b0bc4776820d014a188404a80a305e20abc0ee801500b203c4179837f22c50bce04a80a320be22342cd8e8a841b0b14178886905e61664319859307260e0407881c500b20ab41064869813e07bc40c456f985e255c6f28a2a893f044c4ef41ef821a029417882af03de06d41bf8eed0f76127c51b84a51afe473c074905507aa15bc8b1449f85e23bb4186822b03de0dfc0d58393093e0abc731886911f6225c08c88f513a1225e178896f112e0b6247dc22b136223d68b18897911a166a434c1ef061a0dfc0d5849f01d203544348121022e23d48b18077224a277a434c1ef061a0dfc0d5849f01d20bc406a8869022a23ec8b18077224a2792434c2d9124e01dc8928a22893f043483041ef821a029424f88690f761f34251849f10d20abc086822b014a0bc4252845d047247346ea8201012a26040ee83d103de41342838a610b3521a608680a52202043418682f1012a1eec686886922c5127e086830d05e2185c82b825b012a127c75a810908da1a0224fc10d05e2415c12c81dd112e096c0f68617014a1f3424f8f590c8e25dc33d851f14c322341c0489785e247341004869a0c206ac8768896895f21dc43484af104d2606530898112dd298657d8a9f0236298257dc115021e2bea115c57f05e608aa44bc357112d473e07483dca39b016411c425186b2458a115c251045607b443c4897912e0612686c35706fe41843e64239836a03c2115c251239a08ac11c837f1a193a2e7dc83d88473473412882391d154736290825103ba0ab42c28201111a01641dd9163009a0d5c03e4c1d92ee127a46cc1b501d2226620583dc84a3226412848b58d4a30aa128c2f10afe22d402d8250916b0bc416385ef209a42d42bf85850af20eec7678200913b043c534489985e20254051904d216a07f44468584912f3074082488d840a22322c2c585116a2362446c20b04010c3604f830c86a711fc23e8862861b0d4c186488b86a60c3a444c8891116225c257889c911712b425588989113222c44484a91119219e022807880ef011414280769037206c433847b10e9472e1db844a83df07bc85a4201814641e20fec20103f93e167c283bca2a30fec57b915100c147260108068a2a31be437886f5199245428e3c7af0ee60ec22edc3e709a235c42ed836309e21a6a842c5ab07d11e7e842879ea38b3abc7de50d3a1a61b928e1c3f70762467421d83e71c4147063f28f6c997f168c52b828d1f363ebc03e85e3197e171272ec03907ee39728dfc62f1a02182c2e2504f87e2) (ReplayFast.packedGroup 6 0x254c01d826b062a020c4d6896881071c646de84e30b5e0fac08984571e26121431d850d0dd61c543f6866106f242bc15480830432037a24fc26907420ffc1e98ae31e7a09242fd87850eca36f43c184e30b460e9c1d2852108461714735849e8a133dd428489c2935b022c0978015225e3e346758ec1135a01f2284cc8f04d22b8c1ff8bfd18420dcc79e8249147600e48c78c8d1dda3254284839b2209092619182489eeb3dd47d1c26913313e6e89782d901da40aa7bacf3d15c62efc5bf85fb0f1a1cac3c5873f1eaa17ec3c28765074e0e947ba8985141d3dd665c8a429eab138c5c690110fae053413a8fd895972b2c6574f3d87fe39424bfc37312fd338e67183e89e4b2da448c8f218bf63c9466d449f8caa0b7c24f8485089e0fa224fc11f093d0b7e6ad82df05e2415a65cc5fb0f061dbc6648039231e22646668f9f19720ec2565c14d02a23d445654e9d8cee17126b8c3e71d3a35c2784c64508dd2cb65998b2c9dfb14ac3724e499c923da24c2c3f11309381e3d785291c0d3bbe13d8f6e9b2f136c3018d97080d34ee2ce85e09973038413b8d3b19713bb62d18d2c9c1319742708e091f8d3ace2938e07080905960b28dcc930b3dd43ee479d82ce3ba401d80171b4e295c133908303120b4487e837b21010c8e6d38ce702023752124cdc91dd2005c6d38a5718ca092475d847506450c46329831088530914214437b8b46339c84189850fee159c2e28e3d238228ba1a5c28d06f609744e0804314ae1fbc1ff879c850300cc1f587af202620fc42787830f0e084c10f834b0ede1bc414084591f113a867cd856713093a7675084d09d170d643628f6c9cf311747aa4145886605147848d7e8b7b05142de4e659e4a400a55ac121156926162d189851c9d1e767ab82b1048a08cc75d86910a021e726f2c0b91bc9392e2f8846e9b3345b41ba8d989c8704948304e298a6e09aa70fcc2f144d385e29c854912ee10cc24e48258cde1e447d183e71049380e0ae83fb022e3a526facbfd068a270a6b6c5a507d10336045801f1d66041c76d818d11ea030c066861d1ada02b2641c8f5190606326f7d09907210c6e57c90d48537213c40b831b1089082e16e829a840b081410580148e1f2abc8d1869c86930b9c1a4870e87670fac1d987ae8b0f21e42c3887c9bcb0d3c39b4d03a2aa3034112822116a12f7e08e8d028ee70fac5ef83b38ee60eca6f1c03920311ba61688e028c0b04e482642b58c0a0ad4374866099ab2fa489c8c0296fb412c4fe455b96d22db42ad8b5a8c0306d466a418b8c02062a312cb7d04f62832171c44b019e13320c5c2e3031618925b1c61b0aa90b961f38b6283ef0b940fb423985ee08e2686c6a31a1936c622e911a8a6f14dc7324d5b803e43fa6abc04b20691b3e30586ce90371b2c40d489b8836226a0cfc3ff033d1d2611187489a5b0fdc8ce4d1181d645ea229c04508a5070e16881c29a1b0ffc8894c41823e43ca39cc15d14b90d9e1b387388cf70d9483443338c2e1924199867a960b185405a49e5941227945bc42dd859e344215ac2dd0569183630685c48403080462084e71609340e0ad8e9499971c0c6ef8704997f083c06a805c8e0308943804cbd9ce6384a09ec13d00d13206233908483d707740f580148f57118c67344e98be234b206dc4e90f56036a62dc3f30072056c0378e9d1bd518ae058862b015910061f6840098b3298428985de9047156c71446cf8d9e208a60ec2250ebd2cae16985790fc92c062a98d0303e12bee2bc857b0a321a5c2f14af38682126e24d8e268c3330047778a3e89170ea430c848b082f105c21c435786ae0d5403e434981720d2469b4ac98936155a250c45d09412b1e02483bc954708947a247438e86416a40dc4b910350cde1768337072d2a6e071805894c7355c87d4a618bbe08242f14a598a3600523d3c7a709691f661f887d9080d28be2d185de912b10b444a4a2398a6356c5ab49e584f62e8a4ead00b2005273e4bb8ce6930b1fdc673497587e235924abc9571cf125be680907107591d9e1c6876692af1fdc79e48d58fee17122e7c68707f2156c2e790d091a7018c6658ce09187234c46a86b3118523ee2b8914691eb0b44166818c91d3009c2198ac691b33bcc67348b585da0bd40f8462385c6188a2d9c3e30b65229610d870091470b4c1668252914319dc89185c49137130c7f3422986ae06320fbc1f7053e08a2301c375054917ae2d191be8a1b180c31d850d0bd522661f88f20888f11442234237846e0ac244bc6f722b5223625a82750d0a178a444cf391c7921b6045812d003e377a434ce4b02d204946f744c188361304237486389861f4a42acef11e661eba09ac1351e8d2146046885090a7110c1de4851804a051c160842d0169213623283e88e3713b438d47518c061d422eac3fb04f61a1c2ea4849a176062241dc02d20e520b670b8fb2904f39ac7d648258a4238f2380c02d1f661c0467047119c863a32218c4311be91b060c483650bca17fe2f185190af108ee205828d1eee32fa117c03320de0152115c027075a3abc115422d851a08bc11d822c85c31b047b642b785d217fc0ca82e10e220ada411c2f90c611b4e17c86d30c1d206e1ac8aae86470d8470f42b58c0a0c8c15a4809884645123fad1331a411f2605780b30582052a3c0c59f07fa))) (q (q (ReplayFast.packedGroup 6 0x290206fcae3029e037c0a9854707d63cac3c28dbd0fe2099c0708263184d03867ef842309c6047c241844f07d216ac33040df84ce09641ff80851891020e02a8ae301c2037c23d845512a6270c4e5863b1dba263c2718ff50f063324778814d199a00e482788e7010625847b185cd04ae42dc327888088ab25344cd89cb09c63fd43c18cc91de205343c2874f089e00e482789610f1e138c7fa878319920fac81187850e9e11543b78dbd0072463c4c987730762157c4c88cd3091116ce2208809091111ee571847b0b6617ec2718ff50f063324778814d0f0a1d3c22780391dba413c7a7825914ed17ee2fd85b291ef2a4c7a88c0e8bf70fac6df8263172516ce23d8c93130a09645c0447b94760fac6df8263140d037e02a80e101be268402a80e101be2b8c4e189531346096c76e898e81bf11ec2d98ae304ce037c1f585fb0f0633243b78a17007246dc44c918f199a3e7c567814d0b963b2c7a745b388f62b8c1338cad235a292a23dc14f15c6099c06f825909c6285c76e91b5236e467c54840df81be2952070c05501c226645718bbf08f60fac2fd87851b7a16cc7f5850c8b6736fc1318c2288f7099c5e240e180aa26640708ae308f6323c23d83eb1b7e098c4b188f68883197c2d9844091ef0fac61d9109153d11ee23d85471f72108c5df84e30bf61e146de8561891214361318b8c88f714341ff85af08f60fac13189630ac244246df8a948ac336fc60b450d87fe16bc5cd847b84b20212070c8f701c2054e1338c9e81c32b8c07084e3029f099c64840e181c236b41e7891481c30fac57180e10a8e3ee4211826719223cac3c28dbd221a05fc55f40e1894e0fac57183ff04ce317462987751e562fc43c287830f1a3d8c6de876f0e5615847c4826312c611ec6138aa91bd61434886814f02a6038247bc3ff232a3942479c5a31d42339c13587f71d39015602a899890f739b44fe47ed8b4638f23dbc4dd080e37dc88e479999fe27f202acd0f00a91c5610d8fee8bd325fc603837717c916e61678796893f1aa4440430589ce137465b4281a05a46420fdc4e709ba2dd20c8c65f023e16e2041d18f133901560418999178601541e78bc515c62efc02a819103f509267a88b5083232b8c59e8191173107ee14081fb04920c141248a08860b30bc5bc42498a5e0922140c1fb1ee20a041828a0909c60fac20387831b7e127c2d0c4511dfd127e5d18b891b4e3724096808b1f1a469a182cb9d1db22822140c1fb1ee20c141408a7a860b3dc427183eb080e1e1438c8dbd0f0636fc53d8113227a115c78988f70b3a0c120d0c017007637246d38275029a0a8c65f81a0860b005c504830500d2050c6114305807601e41f4814d097613146e6830510ed08d611a8c6485030fac27184070f0a11443c6872b0f061dec38c8dbf022644f40aa90cf221641f20fdc3ff16fa2d520c8c3eb1e561e0c6649023199a1dbc01c918f09c609243b990bf076214940fd8cc119a61e5422a87b7093e3cc206fc03909c646d48c791b7029a32d47a88ad280ab2b8c06f8b690b4201540c8891880ab2da448c8ae3006617ec79087850f0e1e346ae87650de21cac02a8bdb19de2e7c14091270bd23092140c20f09c62f745c28281142917a612e8b848b43037c647435387420f5a06fcae301be0d4c48a81911679158e5358f5116b106462fd8783199233343b7908703f60fac7c487870de21e146de8f2f02ae056401c918f09c63ecc744821f03223a9a1a9cae301be3cf41a989148883197c6d5435389c60ffc01985fb0f0e1e34378872b167a3c8402a820f06a611043ba8a0f05022f1a220cf2116fd0d4e27183ff16f21dd45d18a09051a1fbc12e82b1029a0da481783530345104e096834b81163b6c6e342819a420a343f7810d203a0ac206fcae301be2d9449a803907d632448c7828121aa3da47e384d31926323464a868f1a5a0f9c71084cd087605347c48d451de10a0601c918f07d61e0c3c38cc90ede1bc466690231fee421c7c48fb303f6087c3a987b90f3211042f484131dfe158a06fcae307fe2d942d080df11e6250c3ba894504ba0d2c4939137128d037e51d83ff0502435406f834b19290a061ff8775053a1e0c3b790870ab22f44146825d0bca193c14045a18b4224d2330cfdf10f6372a2d0cf2719b62ff2286c3732295142667f8bd081c33a7c070449f8b42158a041cc870105092685085fa81bf1dd45e8408395c6020c06f8bbf0492127c31d89b484932b8c2848249180214341348c248a1b047c27183eb1e561e343959011029a369c51f8c5b236e325c7498abc84930f3c2718be904d209246088a27023e316c6228e93154236ec0a887070e524042284c3ff07b62b8c2d183eb0a12008c2a08fe3075a09a432a8423171a047c4a0450992562d547908be881bf020c5718bbf01be1424286863b879e267a286c083177e037c4c94509977e127e4c489a71e4223aa06fc0df1ac22e6206fcae301be3c9460040df95c6138c1f58f2b0f0a36f406f849f17d2008c2a083ad084644348178a8c893f2b8c790891481bf0fac79587851b7a138c5b68b4d16aa3b74011854113fa0eb41348423171a443408f8a6d1c62258c5b3408395c63dd4284849f1e7a013c2fd878d0e561e2c39f87850eca168c2e389a7131200641d383a50a62149421184251972) (ReplayFast.packedGroup 6 0x339c62c864d1de63b542374945861a2ec24a0d0b31281250e2378475083f107c00a4941908e11bc2f8855492570234045846e924f211c1f449138c861b0c33e48f79ad6052a474c6c31ed923068c485e091331914725867c91133b541f4485591822f923f8cc1f0bd2457c57647bb9fbe17143d7c6150c8a19f23bec77d12251e96749869d02f601fc00781048efb45545fd8221169502968aa80a48ee734c41d3451385a6144c3f247559ea639821f5d0a700f501561f58aff00a91d3e30a85c48e87046c57f46c9886a3afa184c85121860c248944665886623a41c845fb99ce3fcc3f645e78d2639722e6c4571e1d16ce0058fcc81bf169c06f458d8b4a451a2b3cf331f89158e33787ed09f6385a1b3c7bb1c1d058e13f836702c5157623083e88a8f13fc43844838db6290a220d15d15410ece6648bd885d3150417443af93ca01c21afc6650dad0c3678b805485d3222436442a78cd217120d3c4db12e9068664b90db1945067e270897480ab01544cc4103820600520accd2315c5055e640875482a7138c571414f861a09b202acd0f00a9036639f84dd0f16102205fc9571431020e5178ba50d1e2e7202ac0830ace02fc06c805502a6053c2fd415387d6054c1308c2f04ba387c68d8ae31e561e145038d5d1b7a056452041538ee6346c571826104ba09645c683eb1e561e1c37887851aba36f40ac8b451d1a246a06cc0d902ae346c0a9826704c606845fe8c21075e2b8c1b98c91033e09d46e441a181b22e0406c815304c62e3c06c80551a362b8c48b87af044a09243c54153a282346c57180d900aa2ff45b2821d02a63fbc5c7415781b202fc51d41538e7e1e2c3d740d98ace020c1f5815702a6098c13380d917ca346c5718f2b0f0a36f46ae8b8702b3138c2d940d98106055c2b380bf00aa054c3d781591a362b8c27181a11a362b8c133826301b21ebc3c28d5d1b7a138c3be40d99a362b8c1318c270f5e1e3439584e3023e0dcc0d3901101721e2c39f891b044a3d9c06c8f6282b31ebc3c28d5d1b7a099c1318d1b15c6138c52085b3140d054e1f582670ee634241318ae3189236fc5c440d981b2054a0abc157228209b20a9c55d02a5055e5bf8083017e01542e68b3d07d6346c5718f2b0f1a1cac3c5873f04d208747f78f551441054e271837320220a9c1a78282817f02fc12c815902ae159c42a81531a362b8c0a88d21025a2a0a0a9c083073e288c43c40bf82ae2e040ab805500721ebc42a8f6f238e1e2c3c380bf04ee1cfc378815315c634243a7891684931cfc7f7415984c2099c0ab805502b23424571826900720fac7b2918f080a1e2c3c1873f19923bc46dd8acb049230247498a8e84932cfc5c781d7843a3fba0acc1570106093c494883482af159c2a380550bf6055c01c8f6502b21ebc42a91c70f4a0ecc3c2814d087615646de8d5d007a075c68d826315c6138c8c791b70b66308c124812d14f109261318da314f1075e13a80391a122b8c8c791b714f643e4096808b1b42367c8908fbf18ae0f9c16c835f0bcd056601c8d1b15c6463c44c91b70b19055e2fd80550a8e159c1f5815704ba05640eb8d1b1b262b8c8db8dbf14f1075e3d787851aba36f442a814d02ae097401c8d1b15c6138c8c791b70ac614a42208b8882b3097401c80551eca151c2b383eb07fe309c6248d1b1a42364c571810d1e56463c44c91b70f062b3c0a68ad319921dbc66683b104ea10ec6b88ddb07d2120c56a415785d200e47b28d1b15c6463c44c91b707d63cac3c18cc90ede3e7c2ac858d0f0a36f46ae84e30b66333413a814d02ae23dc1248d3b1985055e1f58f2b0f061dbc7cf855d0f161b9c39f87850e5e00e444c815902ae2cf429481d71c0d16360a6858d025a2a1a2c6ca871b462f5a174c0391eca2e843d78855238e1e941d987850f16053405f834f04ea15642ae8dbd1aba1cbc39f86e71a122b8c271918f236e158c29484410a5216ec2da859d03ae17845f941d7843a0aa40eb858d05d21d0a3bec5b317191dce1ff83af07ad1d3e11280570d770d24154463b9b7a35742d945fb810617322a3c0830b9a00e402a8f6507d609846848ae31e56151c8c78899236e1e2c3c1814d0e7e17ec47b85a31cd517ee01c8f6504d208747f78c2317263a4c53c45cd87fe3b2202ac05f075e01522b3c08307fe0e8469f456181d245c45dc455f96c206da0d0cdd5021a06822a3c3eb1e561e0c3b7902904ce151a124c24914cd151e1f58f2b0f061dbc7cf85591992333413a8039231e46dc3c5877f09c609a45a385a316823bb474985e714ea29a434286ba891345e46dc4483889e3822240c5671dd511560428a0e811f023c3be40e18cbe120452f40df88ce0fa2041c05f075e15fc02acd1b00aa020c4cc8bbf15c6037c22a8039209e138c1f58dbf080e1e0c664876f199a3bc413a814d1f3e1564070918088ab09645718bbf01be115424183eb1b7e098c5c8448387d63cac3c28dbd09c6151c7ef84230ac111ee1ff9195140906863c6872b0f161cfc0d04455977e2b8c06f845507d636fa22ac5af07fe098c5c48085140d054e01c918f07d610143c18cc9179636ec778919f1505053e6178a3a81bf2b8c06f814f04ce00e41f58f2b113246dc3c1814d19921dbc6668f9f04ea156454380e19e9e098c87c83e70c9e179a06fc0df04ce)) (q (ReplayFast.packedGroup 6 0xfb426e8d630e86228444e42af83ea339c22f90830f5600ec4af898b07da25cc7e5815509ba1e0c3ec877b130e12cc0a3843b055e198c734843521763e6a304c01d00e6191c4c4861b1cfa18245b383ed09aa29cc6b146479f1e262430dcadb079e2d92304c93d16e107d63d5803b185e07d22c4c945003a2d6a1e7c8971e9507d67bf8da703ea39ea124cc2f16990076039803b185e2514124879d1b4e37247748ce7051e346c11a801d079e319444d820f077a15645e1852b0b110f3e5718bab1bda464a00ecc2f046a1e7468d8ae3003a0f3c69a42359b920a3c617879d1dd2005c191803b18ca08d477c8646879f372413a821d05461cfc3c58d7715aa2ea200ecc2f003a0f3c1e483c317dd0f3e5f383cf17ed0076617857f0c1230bc191879d1baa005c00e8be6849329d44cc861b07920924031476b909201e20facce708c2226c18981f48c37266453a80730c361dac1e483c3188d1dae7488d8e8c3730bc304c3c316f107d6673845f0b46198c7348e4d0b8a186c135838703e9092637c8d151c562f0a07cd0c100c501ce0398bb081b3044c0a883fb09b21c9488e40c78eba072a039ca750792250c4c0826101b201cc30487ab04d2420c0638a1501f209244ff89db13f20fb43db42498a5638ac10e90d90ed6092461140c793ce27cc06389f08c1301cc53a83c9147e250c06c807313de075c8c989fc83af138c51d40f993ee33d450e407381b229d44c082610792250c03987ab04d2420c0c380f90f1218240eb88a68e4b1c9c392871919923ea2453d0830792325a3eccfd72221075e84184dd21b214843f685e90736075a3c4c0f9128601cc3d589812106061c13483f101b209846b390a30a421fb42f4839b03f6075c0a8815b14e1075e28388a680e729d41e480f900e6075c64791b71579075e53a83c900e62f3453a807307923a4c64b80f920ca1e243c1407381f20fc406c80731ace2d941f88d67236e29b2039c0f907e203642d183e91d26359c202878319921dec0eb8b7109ba01ca0ebc0d901f20fc44c0826114ea09a474981d7080a1e3439587830082138c3c48c23202204b45a5814d20c23b3c3278a2e8f1303e4271877b1992168c03983e883af075c6048cf5169d075e83287850eca38ac5a640f994ea0f244a18b1f07e203644a18d6715b5036653a8b6114ea260413083c912861e243d5826921060f0c57080d917de2a9c60a8c550c12044426e87db0e4a444206cc5a307d20f0c84182690f560fc422787d901b2054468b87850f061c646648f2d000203e40888b8881b32a9406c81d68fb30f0c1308be88f13260453a83c912860f0c4f0898518a2138c3c487d9154d1e2627183c904c22fbc1348e93159630540ad811f1bd61ca43c49064930b2604134894314ea27841e18985154246dc62141d794d6075c54a498593023a4c4a18a7513c20f0c1308a9f0f1a1cac4f58b5716b22d4c4c28b4893d72604130894314ea0f0c4f085a313d60fa254fd0651f96313a4f5ce93219a10243c587830e7e33243bd80731846075c5f6407387e2113c0ad8073096a09d43428f0493c30f0c570498194ea0f244a18aa90f5626044f08a9f13d628fc56e8e7513b52b760878fd50dca288437b852b0f0a435450149eb93ce39d44f949e19552420c54f898115521eac4a1847513d6278421f8a28953f254c4c0ca7515521eac1e48943153e26644c08bc30e36297c56e8a6d021e2be486a8b6e95bb297c56b498193322a7c53a8aa90f560f244a1818715ba2d44304898116aa043c0a3880696ab0f2455e498187921eac4c08af91f692d462d188a114be2d440878af9144207ec7e34b5194d229c408d8d7a95bb266454f8a7515521eac1e4894314ba2c7c2d188a114be2b7456c81151fca018254fcaa921062a7a5a2c0011d292a7e5548a9f133211d403186f5168a043c3ed8c44968b1eac5504aa994ea0f245548b4516a22d545088f4b0df227f451f8d151c552d861e18a2696ab2aa44a94b519552250c4f74b45955211d45044aa994ea0f2454f8aa9177e1b7c5a24b4b803235aa5a2d0650f0a1d94658898895db3b3c1de4aa9955229d456ac3c318852b4e1e18b5495532a7c36f8aa895970f0c62a4aa994ea0f0c4da4a9f92862b8a549d0211c55261627189849523139c26e8c74950f25145fa49439a122a1a237c94308de106c1574a87950e2ec2547c52b21421002543ca7508ea266454183c9147e289c73a89fc95073eac4cc454783de151a53cc1a718e129d64a28ba694bf0fc46b34a55822e29f2525c2d1089126564a28c60913f25144ca4475928a227a00ecce7007601e452b801d1b82026400a8a5908ea13145174a23807642ec16890fd049a385250bc4f5142d28863f685210dc9285e2d18ddb0d1e28bc10490a505251a7685985130d3a31623b3c6710ecd07f60fe824c8fcf04646aa42c988ae045c164409184ca04ac23180910b8905ae00d80e90fce04947fc816b179d258601389608a2f145c767859a8c8f168c1f489430c8e19342e285910bbd1e7658a879c8e73056c39c40918cea199c0488ee293cb0e6c41849a1934237024d6c1691c8505de0bb8ddc934319147a949919902338a272c37909ca068a4c2c15b202125867a983ac928f1364808441f86f2139445f401d807600746738539128e33b420f49478b46) (ReplayFast.packedGroup 6 0x12e280832306aa0e6c02588a90bd2240a1aac5a30f8a37f2100cce7008e0b7c262412780e20074093800d99ce11ac23685a311fa15ac6a182910b8a28bc18784b30f4a339c25985a30b8619a4006400780e2339c2008201000e119464085a308fa3b4c0e486608503168c67384651902436c34785df14c215c414985f906aa19a430686d680970a04454400788fa168c00e840100e20f041278ce7000e211c10082150a92008c025846f0c9a191453085e305260b341aa86350dae13fc0f788c7098e301a23ec201000e100467385a3098a081e47e856b05be081c460404b80960eec460443f90c6198a191cd8509aa11f2100c01d0802339c003804704020b7e2b58a2f077a19342604201849e20d48aa82211709001e038801d19ce11b423580071a86049e03983dc800f01c403980070b4601c42e2810d19ce003430a82de80e7168c673802311120eb42e28615025a0032003cce708d203cc200801d00e6049c290832315d6001c41a915504422fba003cf0104423c048aa80071251049e03980710b46339c2348401003a17140e48e550cd2185c8c380f3049e224c0938505087e14fc6198201160d14fe421883303a221ba21fc24f087e14ac29f8921149232ac3af8b288a7f2ccc00384c7843620ca003ca1f000e30320e4c5710a3e0724460407380e2339c2348401003a168c25980730b8600343348617098e23f42b58291155e28ba263c24f1125003672a85710a3e0034034407380e2339c25985a3080200742e2832315d601cc490888e896704043e9407388d2374c290843f0966400c3c2872f173e08840ea80728967340c447443f9e0245541108d0321b22bc2200c26100e10d260ca834886571a8c27f43238a7e14d4174ce5519cd0a0645686a9115d08564d085c4822b00b4701407180e22ec2052c65d18820ddc0a68ebd064d01c64a280a516b602944c480a5003a24240528071022a0a04673845f08c2420c10a8ed305d108562d1821485d324f45ac428180e2029408a82808343455441a4115a04a018c37a86f719921e1408a90831f561eac4ed89ff087e10044f385631405045608a90250f5627ec5358fc521062d6208ad02504be1eac0318fab0dee276c4fc8785022a28845019083080227fa052c01d128a029449781a1014a0c8a0d0c0710b460abc038801d014a420c673846108be24f40d042818b46228413541a1929239d44968ed31afd02960d0889f00e2168c15780a505020ba403881a107da1eac4cf82210656131c2c484010f0e1bc4259458992b646e44b844c78fda152429c89ce8657253c8dc8964814b007403881a105d24094673846108be02942628ed30fda269c19589cc898b00741ee432b88020ace3c5873f1d220a8a140c1a105020cac4e3428185d20fb40d08071003a40940528d6713520fb478085210fda275c26d84011f0e0a043c2878b0f0e108c001872f0e7e1bc40e982a900ae0acc1ba80d51f8626c2195c2210a5620b44a642e9834201c484189c4834301c40d0832b11e613144a2857f01760fb46b284dd09b62b8c61e82e918e113164a280710342420c63443b389ba2b8a195c1a1003a0f6a0d0c93d03410abe2b58a2f0fca168c1f48ff10fee1fb20d0c0710342420c13fcd831e29068649e81a0842b171433b826a834301c40d088f32106340c10a8c97008e09fc2908d7f17da3adc6c74215a10639d46068063042a396c37e8cf71a8e0354001873f0e66148421181d30fda0acc6598fc305520dd461141a1927a409484181a084ff1cc46af41a18342018c37c86f104fe08847d98a1284ff018c37a8cc904fe425413a88fd17a909fe51483c1149d068626280ba81f70fc40168bdf09aa100c7a487830766405a038cb3d177e01c400e891481bb093c41a407180e208844cc82af01f6283a038c99901f201c2041c0dd0e2609fa038c99901f629d4038832b11fa09d40d08082865728fc0168e5b18010abe0168d5e834339cc84a408399fa286a038c0fb133229d403884e1017606841e0856b0105068651f83f1034209d4319407194ea03ec4cc85c7055e063c5e183c1053a02ec50483f1005a3d247e387850f061e1c37b8cc90de2383c03780711f6602e41a7821302c50abe53a80fb133202ec19583c114120abc570432b942a2b9c157c32b1f8d03ee07d84d507da35944cc42a78c8a171207dc99914ea007415384c7204a24dc12484e309c20abc2b588ff01f624fa157c901055e328a263ca7513320a9c8128bc1008e1f4c2c4856b145e131c1de45898fa6053402390c7170a2a1410d861a854f266453a801d054e40947bb82751b1e247a153ca751332168c2c484e1204a3ddc13a8d8f180e2ffc262868f0bbe15c45f488d9054e264230dc1170c13115c390458984922662262c2210a563c02258c43b096112ce7d9894c883f04643ed4323803a23aa157c76704d509268cc8062846b39948c641fb805a2f7a0fac15d09aa3cd2003c02d09aa400c79a87850f0e057c0b087650de20e941d38fb3084a087c10981cf000d01ce7328ce8803b2ec4039803b185e00740fa8323002e1e746ea8da71b923ba411a8ce7026e0a3c5118c650ed63b0417a84bb098a3de45b28b4d15b6107c5b741f5803a01cc2d182490b122b4c30487ab210607d41578ae3096629c40878fd514421bdc0fd91968967))))) (q (q (q (ReplayFast.packedGroup 6 0xf72162c84f10fe0c74422428189fe0a0215ec1a107d10ade6808d0b0faa006c02081f10aa618bc31b83bd0be2292a15ac27b107d0abe34f8699059a17b4318428190e221f4355888081b3115c06c42318a761632100c0250f9107be2fe874883d70b4c57d4119968622c2069c0d3024204644b341e982423e9a0f2c5ef0be619f2002c945000a2e9a0f0c01b0faa34cc15c82ff00b9070e15c80ee81a726ac54b81171835003604d85b2800b001400681e10ad628bc32185a30fca150c88f80d303861a3c54e859b1cc6182c15c88530bf1034e2d1856b0fca28bc2a188fd223e3db447482e10d8a1774069823f153a111456341e1801a168c00285430b890036002800d223e168c72683e903bf118422f90090b89001e00381df03c230c4589400d801a09940024007800e321458c40e79266039c88386b71109078626f84d71621077e2738b3309b62c9a04fc87d11021a9443f400d800a099c04f8041000a006c00681df03d2078483c805c83bf027c02081e5000a003400d81e703be25ac47b41e5800a027c00d800d0a96153488f862b01d20ba411841b990b6213c18c887e8357216c24f887e813f0034002854d07b901fe42d887d0d5a2202039c87f10fa1acc42d405b837246ac0e04049907206ac41b403d86ca1c3a00ec08b1caa0422006c0050092010402d896b03c60124020805b12d600f4092801d001a0b3414080e90b46085403f809f142e01cc2e28d4d0622119c5798fbb10b6211443e882910020adc432409f80b6168c0068215009203a400e82cd050206fc020896b000a447c0e685af09fe1a8c34885e306b6027c683860b024e213c422887f10b6220432082b4813f027c04681e4813f0d7c71f86d680b7168c0068005007a012410a8025003a447c0a5808b040207ac2f682c50166072402d90b70a021714305866903e60e6c0f78f93184900360248041000a00f4012800d013e078c02e400d800a012400680411e0625aa006c03d0092052c002808b004a417c0208b4b001a0284781805c84a70c8c4384201842a18fc18581c883d7052c2d1821503d6178c1ad874f0c7d07ae2d186910d2a07aa0f9c587106907ae24d85c4824f210445e82f281a71b743468e3e8093001406983dc807b01242d18215000a00f415e82c5003a049c0f5809503e617120f5c03d0b4601243f283bb03d600120f9c1b9036e1b444898252824f01242d18215000a00f4162911f024e022c1184127824e08c2024c03d000a0af406983dd03c607cc024896a83e7001401e82bd039a16bc2e382010112022c04d82d90f9a203c0f985751026205430385830f41080615e804903d500f62d18005003a034c01e82cd042a08041ee80e9036e0a061c1916506b23c12129d1650bc50806002801d01a600f416a82d3059a0804129805b0b46001401280b10e9e18aa039c2150d2e01ca129c5a3042a001401281f1158209540e4906104631f3440b421586ca0d842f14201804a094c0f880131ebd00f6002803d01a7168c88f8214807b00f40028025239e3c74009808903e244ac1ee403d8b46001488f8215000a009401e8201008244ac044901f01ca432c0694201800a009400e88170f9a022c056905f1a3900f6002802503e2004c0e280250462080401e4231a1960b64100d12107b9049e72a810680e7177c1db84d0807b0b6480f803d07b901c63958d7c803b096c002400d9fb640346e8400798662cb2002c007132a168c00282af000a01c42de84c4800b01c41348071000a1004673800d05be011c100400d99ce11a40934005803a001c4988073000e2cec1aa800d0802001403885a3050223643dd400584620074006840106aa001c3be8ce7108e168c0038c1f141a3ecc3778719000a33442908214800b00145d98a7f0fce2ed21aac01d001a1004003877d172e28340168e57176d00361188401098a01c40118007003a1df41278d1b001a10fc3f889e4801b011c673800708de1404326864506aa0032118d02f00e100363f8839b03de22a2003c0071a1e01c2003c07104d22514003800d16710686329830e801b01c40d08e9304c208c400682008463001c00e8905000e2cfc003839900e206841308ce71d26113c140823122aa2cdc6cc8b6e84632f944fb823114cd0e66003801d120a001c0d080711e4610fc1308399167d10fe0388ce708ca32042d1868f098a177c76985710cc10e6659a915507322b646cc8ade8733138c2f48d9a83430684003801d1209068603881a104c2049e0068127040100366738047001a0b7a025c373009506860388261003a093c00381a116990ace159840480e709a4038400780e209a4003801d128a24440388007128a2ea45c5826116f6086c03982079a362b8a039c37309c6366a025c4dd1b35001e039804b000e100400e8e930402093c1034231980e0464704407380e2012c640807311b219846738047087d01ce00e804b19ce3a4c02382df07b9012e00e8401009601cc100824f000e081e48f8919043a20d2100cce70b46081a039c04b080201c409380730989049e673846b08da168c2b591851a86049c2e241c98c9e08c418741278cd2072472a404b80e2011c003840119ce007409382df049e0804011846f0bda19343228d1b0a020c8c0258355125221541cd862f08fa230c32e839911a111f64a5821d180d) (q (ReplayFast.packedGroup 6 0x34048df86370c5e25bc7e482d1059e17c400483db089232241de40738d46001403987e3110101ce00286a30502220489f807285030abc440427f84c20fb426d80051aca272a109c07f036a0ce4058420b9b221f8c7f141e1800a3282003c20b176a084c00386a300b2087c27381e0843f082c10f8bb48483046c18d421f8416084c86a87850dee018c4ce400784c2001a0b9c3fd1da1001e1058c7b000e082c02c86a3000a087c10981731846090464d835d0a42425a120c37709ce26dc86a878d0e56457487a421f8416016458e825f1846087c08d811112d9087e18d89c4800f0164351800704331414438421380b22c74105c20b17610786283826903c108466c886990c9a0fa2105c0590d46141c04841e1873617a445f41a7808e1a1c1f684db0f06069c803877b04ea15643f484b7077905ce28386b8817f00145d1409189b621c202ccbc100b21a8c00280bf0d3e414c04881730fd20f520d3c04709b60fe4343878b0f06401c3e7877b0ab2318c1de83e3096104ae1868b94817f42b40cf40918d3e414c0b98fd880b302fc5da80bf0122016409582410d0e1894351800504d2307c1ba81a720a6082c46541a7917644fc45b4059817e283405f812b048201644cb827b07f21a1c6c7806320fe3a0c37e86f50432084439f87cf19920a942ea85d31dca0dbc288856502be1c3202cc6a300b22cea095c12b017f02fc50981a7000a024405f8c9b04f6073e14b883e834f02445ff80bf817e1a8c02c84db07da067c0d38b1504d2073c0f08a0706ea101c3c5873f13ea0aa410d88ee83c309a41f684db04f60784203878b0e7e180c58a890e83c33f7470941cf8122281404886a300b202fc0d3819f03c22c541f684db080e1e0c3bd8a35166a073c48641e181222de20d3c19f017e1a8c02c81a703c209a434383ed09b6101c3c5877f140e40f450841e18d0e0fb426d827b061a09a40f084070f161e0c39f87cf0efe33242ea85d31dca384c6708e7f0a2205840af80370426359c15b4213842640f453790331215084e483903314d1078613d83ed1b2e09ec60989d520062a543c190331992384c49141a78122281404886a300b202fc0cf8b3507da136c00281a7080e1e0c3bd8a35039e24348198a76839f0fb420387850eca1e1c0168f35074a428c80b816102be087c10981cf0dc6104437041a787da136c5f590030f0633243bd8a35151640cc48e802d075d067e0028bc68247001452140bf8246271404880bf0246001464d8b8314260fbc351800504f6018c6b286fd0e7e180c15284ab0d6a19dc14b88b8824702fc048800509b60fb40cf81a7048209fc26d83ed1aca11c40c7827b061a078452f8d97080e1e2c3c187cf199217546318e1319c239fc28888e7006e15943da871f02460a044d883c913550a060a082971121078626d83ed03c109060488b7e833f0fb426d8241050102fe00280bf05360fbc0cf8955148e13846b2419f933a067c5e5429b93a632bc0cf8a50817f136c1f680bf04ff35944a640bf834e02fc547827f07da136c14d827b061a101c3c587830e7e1f3c66485d518c63b94670851102c2057c01b82b78aca1ee481d87528537024426d8975131d069e351805913ea1a8c02c81a7130509fe1f684db000a09fc140cd6512b109fe0028241834e272a05fc0bf000a40040f0c4070f0a1bdc03189928123346c0488998838f1db4031409181222ec2095c00518fd0246048857f01762e7400284db20023592048c0050d46016409583dd04fe136c0e38a8f012225d452941c789b602444ba8a0082572e7409584db012225d451640918d0e0242095c12b125a28a462a906716b104ae1f684db1ac902460488880813f19740f440918d4644fc34c87e320a637cc2f6807305fa0ac202dc073227e027a02cc26705d2024400d825b00b203a409586670cee19d409d8c2d0bf240240e38561092a34bc45a805a838722641f4412b80b202440e180050255070e2e181e10482335c73181c283c3333c0f0423f8b4a15f2048cbc90a8e009409d80590cea19dc333825b000a0a5c3f18091058a150c11f832f050239bc2fc8537038e22d415b829b091a2a6c02d423f847e01fa162ce8f07b902462a3802500b219d4333825b058a02441408e6f0bf214dc543409180b2096c2a382c5000a1f8c03f8e6301210b1633b80250cea199c00287e3058a1b3c1408d13201207cc60042c58c5e01fa11fc1af047e335a048c05904b617042a185470cee2f945438e29012234a47dd4281827630b4046842d153602d2095c7e3050102fe27084db189d016602c85430a8e171405f8f391c7102fe18582df00b2096c1858c0704ca30ac2a185470b8a169c1f38005052e099c6ab812b11160bcc211831d107e0b1413d80ab017d0c764ec8d4718bd04ae1f381af047e078c093915902561a0a185c00500b2150c2a385c51b220f9c0d582f310fe220435286a710fa1b4c43842dd8b3206ba15bcc1f03bf0c345c541af906a216c14f883e80b3099c2a380590a9a38e42158cfb1cde171202cc05907a503be1f381de80b3099415b825b000a151c1ee82dd0082006c077839705aa0c2c02e81af036a01642528b011a4e0ef2185c1e703b2171400a8c891c450bce24e81b309450ade15b82e9977a29147d589cc85bf2ebc1868bbc856f01cc1e98005056e) (ReplayFast.packedGroup 6 0x4ae08c800500d62ec41868c6f04f600140e7411988ea04645d08021026604ac82581191762290418e83c902cd04660998021023204ae58a86a304c619fc32d887e82332ec40dd812b07920e7c08c88788377038413f416b8a4e2ab2099c1331789059e5b58a5f193d04ce5cc899902662ec2010cd090041036e1868a30804326641058bb10042001473e80979f56120a010cbb10416008404b80db0786059a06dc0db061a2ddc1e18ba881b703a427a8139071a06ec0a68f431cfa0f0c18689b9061a28c418683f114fa045c5a28d4e812f2ec41058021012e329c73e8097061a05ac06d89a4812f13d404b416b937a3eac51940db989a382c0b54021804227340108bb1041639f403186f70f0a3ed4522402180420f0c105802117620c3406d8b771751036e5d8802101b60f0c18e40db9762008406d83c305e5036e5d88021046a0f0c0ef40218042082c27a84a701d2063c027880101b621c2010cb8d04162ec401089c91cfa08a2010c20b176239f432f8235061a26d44a989b907e20f240104235824236341f08afe84533eac520421d9c1e115c37f8780842738641d64097871a03a404b420b9a120b7a0d2c30d18cd03ee1868baa81f313ec41240e1861a0db2005c00b16fd025e09c81c0806b1cfc3e78cc90069002e10e8bc5176202140708bc1012e03ec07c81a50016021450c830d027e0fb404284fb04163e1c2118f7b094a3d643358a0b0a6e25da105c0851ee62852005c00b041506960428bb101f23dc44fa40f981f22f220b3c30d175d03e6070809717822ec407d8167027e0cac13183ed034a03e417e8213122a423420285671511084e27d83ed080a1e0c6648915202e03d401690a31192083c06a8f6f0a42053413a8247037506965e08bb1031b0fb42eb4167810a002c10940fb88aa2f04070808501f6025a0a0c73900dd03ee58a81670425025e5d88bc1010a24f44a98bc11762025c07d893d07da0ba42038783199225ec83b88e681f72ec40428097178203ec4a983ed1aca13744f740fb9762025c5e080fb05e60f241f687f3133d03ee1d98974812f025c5d88bc1010a24f44a9409797622f041f680971e2a269204bcbb101f609bc18680e109f609c40a08fb70ce60e340e081bd0db2035404b836501ea422c49740fb976203845e080fb139a0c347058a7902d70f2465140fb89f603ec099c30d1c162e9c1e48bc281f70fb409d82f3079210143c28765133e149c759916f0745008675989c68017021477080211dc204cc0058f471a5623d407d82d7049609b4196905d035d03ee0c68229237603ea088c3fb08b60444392911081f70d840d740f9827e13ec231909b01163b8a070c0e1034a31240d28c9101f20cbc0d2911681f32f041978085034a038407c80fb02d6290401084d5127607d479a8f49157e053406a8ff882d70214520893b046a2daa07dc0851782290449d80fb139103e65e0832f010a069407080f9067229041318c2707da10143c1841f02d50ce65e0832f034a0c741e4833916d505ae0b58abe81f306945e0832f01f2272219cca93193d0cbe63e81a5834a08760708b98834b2ec4039821d065602145d88bc107da0cbc19c8a3b061a0fb448b90a3005a423480b85211ede2f44107829f175206945e982750ad6166c12385e50d8e22fa19cc91706721fcc524433990762f32197c30d065e0f245d4432f861a2ea40208bcd0a4e21e40f3896a843b2ec40398bb11782400c3c386f101c20cbc26a821d065600840428a0f122a3cd474481f5029a03547fc8a80865f2ec45e0821d06560fb413182fd07922e3432f8eb317850cae89a8bb0858b1b741ac86d4843b2ec45e082c505e60fb4186821d1ac90b164cc832b058a2ec45e083ed1c16359426a83c917990cae070899317622f0407080f917350b165d880e1178224f44cd807320061e0c3bd8ef70b3a13541f6818f07ba0b1443884510ad60fa42ef91850d0a1b2c36186c7096a216c43f887d0cbe0df20fdc3fb03f50c761868c6c8617011c7ce90931c46417a070cbc514ea0f0c5d880e105fb0c345d3421d89aa319a109c739030e20a2070c3c101c2093c41a8145a2aa246410e890481c30b7c0118bb1028a0384109807281c30b7c69182df17622f040d283ed080e1e146ae8dbd04c62e345df9175101203820d2c4d5177d051616f82fd06162f045d883b315c60fb4203878d0e561e2c39f8263171a0dcc3eb82750fd205340d280d502890c2e5d8807305fb346c16f42f3861a26e2174c4dd12f5075629481d519d10b7e5d88bc1127a2662162c9c311b6272a047cedb011d0ade763844c855f04847178ab48537056c87b40b781aa02da140cdf111f509fe5a1917684a704b40458dde84273b84105c187077220a2048c30d18d101ce2808252806b167c13d83fd095a41fc67082430fba3b9481d85d103f23ff401a83510e19016e34085571915001e351805b000a1f8c856830d0d46001c02d8091041601cc1f684db000a0f046b289ba8417170c01183ad092a13fa039c0910d46141c04880050d46016c3f18007065619d424c84950c5e38e4109405b800e016c7f186a30a8201cc048850709fe3ce471c8fdf16e60504135405b800a1a8c140805a80e7136c00386a3000a09fc34380730416233c7a0832a80e709fc34380728503001c351800520e2))) (q (q (ReplayFast.packedGroup 6 0x5aa0d3c0051645000e001826900e705d44cc4003971a0ffc001807302ea03de68d8998800701c40ba8f23000626641338b3c80073da43c386f10f161cfc3c2872f0e320fbc023821b1fde464415491310006000413a81d31d9a1fa4190831701ee29720cfc00518dd05d636d816b87fe067a099c1331c85054e09c80eb05763e5420e80b08277118c098834a81f301c448a40c79dbe1daa041c45d07d216943e9804721261b2419c83bc80e32dfc0388d0f010502565a185ba8107031c038805507fe020c002815301f20c3404a875b02762a4420187850dee1d941d2842305e601847ea811b04be0e4454b413b87fe00143ad830d02ea26e204ac0f902a60ffc002813b02d6069c18280951ac9069e0fa81a70482097c61141f597c61bdc030811b04be30aa0b5c17507de0ffc00280948277054c07c83ff0742087c4e683ff000a32a40c782e908061e143c18765074e148471e859d06ba0d4207cc15307fe00140b58ae30eb604ec18680f907fe0e8410f8bae82770ffc0a983a102d62b8c1eb821f134a04ec4ab41cf85123df20b5c15302d6085c1ff80050742087c0e7820d164a43a41228d4700c6359421186f909a6345473381f4841b0fbc1f68cb683eb437c2e08e4f07d215a424982cb0b35073e1ff800506aa05d41f783ed166105d641284d31ac905ae10b815307fe00141d0821f134a0d544bd415382a6097c4cc8b8d0e36046c18d8bc882a711741ff800502a62b8c61c817509de42e477c8415093a0a2474d829882a70ffc0028f2312f6018c37b87851ed22c8a041c0831789031e0638d0f00e1031e02a8999017615fc10b407180e2235c1404071839e0154063816b204a0ffc0fa815300e2270402187ef051a0d4c106817b04660ac47ab8218841b06241068365056216542f241f5a04a394c1a9416ba04a0692038c9c10086002400787ef029a40941868f11030607d40a9816b1756295c14682d904660ac47ab82ed08520da40a98ae31fa602b4059810d084601c40d141f5a04a2ea2063c28104ba0a0412c80550502073c0fa835f04a60e841b08383071a011c7bb90c9050a011c00f812d01163cfc0638d6a871b0c345718c7316ba14bc86c4383861a007c5d6836d808e1f4c3b580cf15da38721b0ccff1ed22e343c28dbd15ae3fac5a0435f83ea0a040e7805506be09744b1825906c22a241b08b8d16da33bc3b48cf10b9a138c57443619c9233fc532435f85020154129c25906bd07d6140825d0502096402a8281039e07d41298dd306c242ac801852f0f0a2e346ae865f22922d1a1b0c36115a233fc53843619c92326a129cdd304b22f4467f859f1ed229bc3b18b7083eb0e841ff8c76839f283c5df836d050201541b0802d07fe001400f8d1b039e07d48db9065231e094c56741f5803e00b459781f520062974129c78504a61e1a0e7c37d07fe00140e791b716410d8602a828104b20d8459e4323805a0c8c7e38f350f0a1e1c43683b886fb0fc47a8814d1ad2232406a87031af2356a1b6c28100aa0db4521826104b20dde3cc8a4086df419456d436d85022efc68d902f150246dc571436187e214bc851435f8a122cfa197c3f107de2932140c3ff00aa0cbc4cc80051565085e1d083ff07b9082e4cf90b11305020e719805596fe245404180551599057e10582808107020c1868c3d065e409410b408385fa0cbc041832f042e01544cc835f02be3c541f68bc082bf0a343f4817d177e3dac7008c810b3a057c78d83611502043c6e180610dee1e1420484d30a7a2cf21b0d1c515ad0d7e1ff90251ca60f6a10bcb99065e0bf40af8217141d0bae1f68a3c842f171c1f88fb11f6a03d480b878305d6085c6648de511910d6601689c5231e25ea1aac4fb0726011c79190e921ca18b471b4351938a435c4b4434f85ae44b219cc45d088612f4734867509390cbe83a899886572f2c83b8ae485d30ba44e2431d8e72418a183c43322990b7e02387d31eee3e7485d817901fe16e20d3c1a721a90a067de854f086e0a047a942bd9dbe011c14a82cf21890036006917c855f228c6fc405580aa2dfa13fc6f71e95015602a8914848f06e45c64055846a0152095c651025508d61ff877482c715240b14229861e194415e422781be08ac6b68f52841710bc75741639cde222202acbc700aa409417e41618c8a2b242a88fde80ab2e6402a8a0e82bf0f045e1408387fe01be0028bc480ab020c02a818f00de2f0c1e082fc80df00b41f88fb51f62058c3c190171992085c113806f02c2057c39b4163805a0fc47da8fb10f0a1e0c07a90170dee332410b8e0f00de0d3c05c816280ab01544cc4083941e0fc402a808315c63d34179408380aa283c4cc86df041600b41f88fb51f6240543c180f5044e085c664806f069e02e4041420b87822c7a02acd21021a09645078055174e0f045e190671679077e79b8ae2839f001455f41bb89c635dc31d878482cf11a42094133860e1ff2095c65307d10466893827b0f8e1d043eb409380763b9c6e48dd5052a37e404989ec81b736341f182ae815f1c2c3bc409587da326a048c0950b65016613d89a2806b187420b80ae80431bf401a86f4800f2dfc01083c3000d008608c80050042016473e8297141e0ad45e34007800e2fd41868bf9000f04645d880db1cfa00840038e7d0121036e09580db1761) (ReplayFast.packedGroup 6 0x2f1c7d580850082099c11a806b07fe01040028297056a08d44d340b787fe07840204085810a02da07ac30d01bb0ffc0cf8040810b2cf402a800301c2021205fc1cb002902de0b5804081370ffc020800516d9025e0d38040812b002c1ff80bf008102168588bc280832f140018041079201541ff830d0006412c0428a308083010402a8e0b00060ffc8258a3f010b000c17e805507921962020c00301c2010402a818d17aa000c1ff904b08ee284a020c04101c2000a020c04100aa021402c8bc31aee1e143b28cf8810b0ffc00680028083266412c899900aa09740208b8d0f662cf2020c00300820f2402581a4808301544cc804b00822efc459865f1c0a000c02780951aea1e2c1b7887a80832664001800b07fe01041e9405980962efa020c041002e0162038c28b03d6352a02cc0e9026e05c42af40578016289a02ac00b173100c610580308097343c4cc4031801626d2006c00715c5002e1868ba70786000e48a800300aa0c34042800b001a00c44d98c3f044a40dc6c08d5f012e2892018c00300aa012c03186f90dee1bc43c28059044a296c81b8d811bc23da402b82e7068e00bc018828280b3000c0258071001a02147d58a2a801b000c02a830d001a016404d90371415026e00680b680b300340018055016e089402c8d811abe025e13a802b00f50166006800b05e5003600680710006015407c804b1e2a40dc175400d801a03d40148059012e117467d804b00c63c5412486fd07c2134c6ba8dff0425025e001805500e203e4112804b00c6296c78a903704921be41b483df09a61bc402b80d5012e06fc0e0814d02da043439089e2812f075c4f7405980e2025c005800300aa021402c894c80e303e4001805506fe012e4cc800b85fa012c001805501f2089400583f1080a1e2c39f81810f0e1bc402b878319923e8405c8fb104ee1aea005c00b141d012e042800300aa098c01b400b80e2012c0ac800a809703e4001805500160894006804b03021cf439f8d5d0f1610141f08d9d0b69012e0a4800b80162b8c07d80dd01f2000c02a8225013600345c681bb00963234640815e81f7098c06ecbbf001a03e400180551aee2cf43c386f10f0a1cbc11281d480173c8c0018055001a0a742d783ff01ba3434005409b87fe021404d83da816f021407d409b9a1e026c0018055016e0cbc202878319922f447098a3a816f026c09f800d178e0fbc1318b8d1e3e449a04dc3ff010a0f740018055053a03d404d80f51e4602dc0ba8c931ed21e2c39f8b1b000601547f7850c82eb021407a80b7000601541128bcc816f3c8c0068175016e065c7b487851aba449c1318af4832f0fbc0068dbf0a1902de05b878b0e7e098c5918181800601547f78b8c82eb000c02a822501f302145e140f581ea021604282fc801b0bf4006891480b30a7414b883f206e03e2006cbc500b2099c1ff8005001a04fe0018055178e283c4528b3c81f3285413d8bdc80b301c41e0800300aa00341ff800500b2405c50740f5800600dc02a4059853a0a5c41f8225142a025c02c40dd9a424014438409b80460c2a006cbc5001a01c40018055053a0ffc00280471eee42ec01382bc810b0f04038400d801a099c0068071010a16f45df408580e200341e0800300aa0a7412791551e46008c1ff8005010a02dc3c587870e7e1b9c378805701aa0aa4151836904ea1fa465081810306037c023822704563d4c26183bd0ab23b3c2b9858b002a0b64310809b060102de6bb8b22810b01c400180551eee0f048aa827507de44c2006c07101be0ffc002800300aa0a747bb80850a9a38e41e082af0052011c0068f52810b02141ff800300aa3ddc13a8005139633f45b640859ed2000c02a8f7704ea1e2c39f87850dee018c4c1821b054501c60018b98806f0a748aa80dc8007245401b800300e202dc07c80851a1e3eac1ac8fab21520e9c01683f1094e27247b7901701ea101413b8279053e1e2c3c1877f199223240a689cb1b5e02e411181ef12f627343a981970d7e1af43fc86570d15021605b800300e203e41ff829d027e05d4042832282eb0df45df81df150104fe54180b681f301c405b802d1ede063c80b822304ee03d41f884050f0633245af88c8816f01c400183ff053a115201bc915006e0fbc00183ff00e23da414e8785010a3e1c6ae842301f202dc09f91030caa452209fc03707fe01c414e8003010a03e405b859f07de3e1c2118f690f0a35743c1908d027e098c8e485b70caa27747628a13053a117424e83e909da354c8ac8246827f0ffc038829d000602148468376816f40bc05b40f987fe0a74042908d148102de7b88f690f0a35748468a111c92449c4ed826313bd00de05b800307fe03e414e8085027e23b4472827b08ee0c341f78f691dde36543a6878b006e1f3c8518f87048614b42918ffb081e0c9209fc00307fe03e414e8085016e04fc031802111e104fe001891b016f0fbc00183ff00e2423414e80851e2a254a039c07900123442001c91505fa05ac0ba8071211a01cc00182691299000e0fa826703ea01cc03880031ed21e1c378878b0e7e1e1439783ef1f0e108c84689f503a604fc05b41f580e601c484681f480e701c4039826707de2cf410d82b2816f086c8c880b700ad07d60ba894c8007000c0b541d393d2281c38a89f4800701c48468a0f0006)) (q (ReplayFast.packedGroup 6 0xfdc01c8bdf1781007e57181111332343c04d801f018200c45d383f7178a168c1f4844f177e2a040a881130e4a13940578bc8818300c41a28c0317ea0564546826908ae044c1248b8c8137007c088806b1d2603044e4401f95c604444cc809b00d600c40608ba71a1e0d142d7806b003e067c0ab8bc9177e0614540401f803e050c1318dd5173200e41fb828b02a204247528081048e2452084c9351dea2d9204dc09b0061030600f812d011611a40bf8cdf02ce375408485a9066202b48d281cb018104464cc829705322b8c687806b03ae31246228c43006a09a40ad84d91542044460841d79a1e0a7c81781d7183231a463380d91555075e5e0806b07723bc4383872900620a7c5e285a307d2113c0eb82a1128e2efa150cef10e0a1bc43818dbd0e160fdc6108a99124a13646f18de7022645fc6a88717090a10f43a841d787a2099c0eb80fa853f09a45e24299850e2dfa14bc28713322dfc5e08ae31a1e056c8a08bbf052743dc5c6428b91f23bd4536428780620a161a289988507254461542818072380a13cc5a3104d09de7a58ae283cb3c643bd8cc9088e16740f2425387ee00e4742424982a20fdc05787251882301a123c02d19963bc20d0c269003e099c0d0424389b21e9a120c751017908ee63491af155508d65598bfc84570f145d3421f90762f0a0f2c3fb02b61364228888d1e19074e1b9865f064d06ee1e38030818b17142d18541043d013600284fd09e6168c1f4814909f20efc1e581bb009a074c0f291b30af20b4c7b6404d8b46001427c84f309fa0fa41df83cb0292146c1e686450456389c4d783ab12560cfc6b58205015a0314026422b800a13f427983bf0b460f2c0dd8dc0844f1a2469c8f04836b1fec00241a7800a13e412d894119cd03ae2d180eb0b8a0ab47458f0481d7069c1ec81b5000a13f427c80eb044e42cc68f41ed8c2a105a075c0250a9607b431540e3800a13f427c85a3034e0f6407181b701d6171412f84af0f5e02c2075c005034e0f6427e82270cf6096c85940e38b46038c07582870bc20ac42ba825b1f31089e00284f90b463c1453085df05161ff42b8822704b630a2113c48916c602c20d3c00509fa13e41e381a68447168c2c98597145e1f9417085c4843f3164289870e834f168c0d3825f03ca46cc5958f6c84331c3c4634177a0e234047ef416da2b20c441f4412989e605b42348f97190205dc09483bf0195085e1fb872d0b3a39aa0e4c1250116095c1a583e708da05240e4851b14b208148308e1d0099085646f8be08427018c112897d1f6502be34784f1015d03363b78e6b07620f9c066420d9fc238b2105c46307d107d60e9814a83c30a4c16a804c83bf00141df83cb01c2168c6bf84330a7225dc24e866f0375075e2d183e9108e250428191b30d8617120eac5a309760fa20e9c5a3068217120dfc3cb000906f678483e8837731642898f6c834f168c12d869d0b89069623183e90d9237ba0d0c5a307d211b4749808b025a072487c82151905040e82c810282af13c40ab419f87361ba4531868f09e2133c266841b239638420cbc14b0f9a20320c2c151022637a43ab84e4820f0614083419189d611746fd9030820f118c0988da91d6a3b6c84e8895020e02c431c84f706650616275810680e3117427584331afe0c1c1e58db10a8a184c3a280711cf213243498ac480e3033c0c2844b00e213a202dc64500b502be69691c307ce1ddc05784cc831b16ac2f341818a5233a40c886ee820f118c44a914c819b16a46f8843b0ea900d60968d0f04d237540ba808b025a007c06680351d464274083417584d2059a083c12d0116041c0d090f882e3466c70940658f3601920b5ce5507d103060608d6a82bf3c4c3818f2c806f013c01b405b8052016a066c12d019902e605c834882830fec0a041599bea00320a4c3e7230904fe1e68004826f0b3c877412388d6108207ec23b000903ee2058004814b047c052408f824a023a069c47101a503e62f885ed086e3ef2060c0c1009903d609281bc81c3152421b8dc081bb05346d48738816f0dcc150409b868a2dfa04bc297062a063c0a8881f14c620f2049c93b012624ba04ac25916fd024e13d87dd0e12443a042c4eb0941000e0018c7c8107000c53f405780062ed202ac003177501060018c608063000c5d8400d800631e2005cb0f0007000c070800b016e002c006805500620ffc0208005000630bc04283cf17a100c602a8057001600340018c2f0062020c73a809a810b0ffc0018007012d0036005804107fe0014001803100aa021418680dd001a0254049400d801a0ffc020800501fa464a049c3ff000630bc0038041000a263400b8093205e0db2006c3ff000630bc00640858016021204ad195139502161ff8041000a343c4e54057801603d202ac3ff00160214091804080630254005c6db00aa0ffc001800b026e03e2005c05707fe000c14e80070082001400580fb0062005c0498dd507a60b7c1b64137a32a266207dc055010a285485889f480af0fbc02b8f15026d015e09f80fb00ae021423d8002827f03ec02b80850006013c30c90b1169904de02b89a681f7002c5f480578082015c12d80fa8107000c00d804107fe0014041830a81f7000c0208261010a002c2b7804f216221ea07cc085141d015e0018c2f00ae02161ff8041000a) (ReplayFast.packedGroup 6 0x314824817700d6061c1dc880704be052a0bbc0c5003e06fc06c904900b2089457b40c58b4601bc00f83bf01f62adc24680c4800b001427c81de82eb2c2c8688b1e82cf167c66e4165800e2f120b0c05500df001c0374159803e300c5468bfd043a30120a7c8c920c60ff464d4143957a4344555414187962f0a09ec59f0b9d04ce7c0882318d9045603086f50ede43445f48113877e2fd2088c5a3045d03060608bc680ef05a403b8869024a0e2c09981b68213011c7918f770fa6211c44d8f8481b7036c5b240f9821203e4003806f003e0f3408885a304be082c5c690450226019c37a8cc9063a2f02089c937041a23e2088c007193224ec5b58b21005a3a6438286f1013633a464f409b800e026c0374109990e001c0378345139103e6003825b178903ae5a6891f17ea1c4460040e396ce380c53640db96ce2b6c0fd8908817716bc32d8db3192902561fd815b048641da036caef17ea3a5c546405995de247c5ff81fb17f9001e0038059003e02540188b3d122a018c37c86f1077e0f2c5d38e8d1785001e02c801f01b602ec06d806d003e0f3400340db80da007c014805900d6025406d8031177e0f2c1df87fb1b9e2e9c5e0828103922a0206dc06d019b28dc01840c1879a007a036c05900da025400f80bb80620f2c5e1891504262dfa04ac01f079a00c2036c01f006201641e6806d15c62efc48a81fb1e962f0437a83bf01f22e9c0c680cc80db0164018801f079a16bc0358ae3122a00b40368bc100e30efc038406d803e0fec0ad8e95021e199454040598b5e007c02c806d00622664011813d00d2373c691814f079605840bb87fb079a0854205870f0366231c5e4406d80b2007c018899915c62cf40368bbf012a0f345bf8915006e026e1e5801e812b007c1e689150796102c0168bc304ba134c0c08b8c80db007c2d783450fe9016607b805900622664571801f00da025412c806b077e2e9c0578bc906f205fc131819f10b501b604a8ae317820a6c28640358b46222200fcb99006a007c0da8140803f007c06d806f078e01b41e2809b018202ec06c80e31f5a33241098bff1f8a2a32071c93711f246a449a40d99272325c55e8115191d02ee060809b003e036c037803502820f1403685a300d6102c06c84d3021a02ec0d38efd0b8a096c32a8b6521e229b2060c01f01b601bc01a8141078a049406c809b01c603ac72c821301822d32075c0e3003e036c03780350282049404d83c7018239d448440e3803e036c03783c51785036606c840a8137007c06d806f006a05041e283c71a3623ac4e289c7013625a40ae83fb1cb23d144c4822504b6269a04dc03501b601bc68d801f02820f144e383c711d60494060809a81b303ac07140c199ce11ac236808b0b46009488f90091caa171430b8b0480db036c0378a37006b00d406c80c100da3a4c824805f0dca14840fa881680db00d403680c101b601bc00f8b2119223d2c37c86f1078a0422060c0d9006a036c037801f09d611741e280c1198e1bbc07d81099276327c5598fb3044a300a06cc03501b601bc00f806d01b2041c08488ff163a2c6c1e28b1f1cb2454456d812104ca2bd2084c0db006a01b406c81070212007c06d806f078a044464b8c8d1cb204745b38af704b608945ff41119ce641da084c93703ca24d2083cb21127632640fd8c9081b300d403680db00de01ac083818701b2168c08880630dea332408480fb0d62123c1f4411191fe2c74016811082132aec83b88f881b32c8464c91af157d01b606d80c0806b036c0848035018203640898d0f028205d41348ae3178624541128fb30dde1bb46de8cc915020544768806d04ea436c5df8b8d0f522f220a0c0db1789044e4e4897b1d2603ec4b481d502a220a206cc0db021203040378999068a300c48f8c011cb2099c5a640358212036c0358113018205040a1803504d2343c1dc80d911fe2c7458f83fb154503660ab815901b2089472c875f04ce2d9a06ccc97157a03646124159991e30746464157926e23e449280d91269050e590893b1932307464f414192f623ac4e28c1d138d0306060806e8227036c00f806b0282050c4d38c0315de247c5ff803504d2343c0ad802d20ee0fec6738a8d171a05643818707089e044c0b284d91b7a1ca481384848287007c06d8141021201bc1a289c912f623ac4e289c70ebe088412d898882830f1c037410981b6042403740db81b62dfc0b7829901b700c406d8109043e2452084c3c5003d036e01880c1878e007a04dce591311007e5cc8ba701822e9c06d809b003e063c1fb80630dea24546648e5f17b2449206dc09b0062382c3b840c1813609e45e2409b81ee007e04d801f174e2b8c74b8a808137026c7498bc515c62e9c00f803101362e64035810708d2022c08480db00c6030437e814d0eb242dc6d08303021a2efc0e98b8c81b711a4084803907ee3a4c5c6811b00ce3a5437e814d0eb242dc18182350cbe0c9c0cc80da821300e41fb878f029a2c5c74a409b803e026c0848b2104f22c2a088ce730281042600f8109047601ac1dc80c08213026c00f803100d6041c084827900720fdc64c8bdf1921041e3d5810681372b8c035809b0772007c11d8ef10e061bdc7ea8a808137026c571410998d2079463340c19ce63bc204dc0310b5e01ac083801f177e026c0f28c688137)))) (q (q (q (ReplayFast.packedGroup 6 0x2540038c6880af00340b28269003e04fc0358027031e0684018834508e2055c48f400782ca00c42d18027031e00341a2801f00d606841dc82530ab2178413a8e6b0e760fa4238884707960efc8d98685089e09a4003809518462ffc68180b680030034018834516fe009c000837300ae09ec07985c700d6025a000c00d00a6015c01380011789015e006902f1501014e1348b8c800f001c006404d8bea119c02082e30991010623391a2807317dc2d6884c800f099c006826304b22f140038027178a2f1c5c6811916fd005e00b8914805b1dc448a4027804e2b8a014c3bf174d009e68d800c800b346400240218b923fa2006c0031331001629388cc8003115c2cf83fd02be1e04000871d1611000e018800d1502000c01480050ff60134016804107fa11a40458ae3023a3d2c74a86fd0df605343ac87290fbe1e3c2788b8d014a2f22006c003005200143fd80f3009a010402b8e0e80072efc014891500520014001800d0e061bdc88c81a5171a362c540400d805200140018041034a1fec02940038042009c601800315663122001c027005224ec016800d000a000c275804116ee0efc18383cb164231b455f8c9f208205ca013c0310082167c0068029000a009c6bf84330a4215143e18655021a3622013c02100a22dfa010cbc500820ff413d8633053a0194031400d8062003401487fb000900360208029001a01645718021126a32f45fe4021808200a4010893b02e2300a010c041004e2fa40108f4a804f01042cf811d07fa00a40028f4b0dfa1bd437c875919921cb43788d152046113c032802d1c36384c3f58ff719f205340ac827d216e1e3c1818b8d0072197c0134065808200a4010891e80b30034028cab31731009e193832906e202e469b80510e6a07440fb400d874200a40208027077e0f2c00681cd00b2019449c8b1f0e8e3d2c6474065808200a4380809280b3247c5778bfd1802047408a400d805203ac020800d04f62dac5b48db516b5009e02683bf004d015e37a8cc900a72a040b98ae2809b00a448a40278796009c824802d00820ff40308e950dea1dbc0ba81510285009e0138029000a01041fe85c7011611a466f859d009a2e3402b80630dea33243b788c902ea053408d90b71b42040c02984f1099603446e0852100c9015e0208c91193e2bf409940538176361a026c04104ae0132020c029000a01ac0b08bc7000e007c02087fb00a624ec590802d00e232441df811d1e9631b437a83f71d2e332474a87eb157e053413a8469216e1e3c1e58c810c9e0c3c0f585e480a72f1c00f8161077e2e9c5e38029000a3a4c5408e97005200140b087fb15c501065e3801f000e0584014800500a601046018e93077e01b2020cbc7000e2f1402b802900a600140b08bc7003e0f2c07d8e93077e13ac0208225163e31ac74b8abc80832f1c01480051d2604440208c6680af00a40298005178e001c47f893b01f60754749882902a223e2029c029122a014c0b08bc7003e0f2c02b83bf00b2323c5fe8c67044a044202cc029000a2f1c5bb801e80af2f1c00f8007005200145bb8c9080a72f1c0038bc5178e05840148005003e04a41e585a3077e01040298c6b06ce2af2029cbc70b4608944138bf480832f1c57b811114a900e66628166805300a40608160805300c41e880290072018c37a876f1b6e2f0a014c1bb174d003603191690dea12a4635400b87ce0d2a002c915000a171c014800b001a01046bf852100a612b464c405387fa00b403191250dea1be466486f11d322f647d94041805a311403186f51992053c7208440801b00a45cc800b000a2f1401685c711a6018c37e86f51aea33240a7814d1782390474c800d00822ae41958c6718163832020c59f07ca41b4638804117ea2aac58584fd072603d2006c3bf0061002e002802900162e641e583c11e82015c020800d07fa018c31986f50ede41b42e5901a8017002c0148b98801700140058031178200b41fe85c7077e01645b4855b16b6434471282530eee056c379870b00a501660028031006b0efc01a404d967a00d65e18dd7174d002e00280e1004e00b41fe8e8f006a015c006805907b62f7c045905f0016023c72a847f046100d6002825b178600d43808112806b460c5bf4029800a0ff401a8b7f178200a40268bbf23522a0202cc00d2352020a026c059009a00a40928bbf04be2e34090881680b300a40028bbf005a0ff45ef8ae2809b013401f8bc4809b00a45e08ae303f62efa014c029178100d613d86328053071c0a6815d01ba36a451b8082800b24545e3801f0052059401a804d157600146468e0f08ae1bd4037801f077e085c634404d82ca168c1f48165003e01bc1e580350b4600b402684711c06036442383bf23662aac326822f135e088471c80e2809b00a40b2801f00de0f2c01a800501b22ae47e287050de201341df8c66809b1c5c7468bfd04b62d9201ac01f00de00a40b285a300d600d42e2804d081500a6003802916423264083809b01f2327c60e8c02805301bc00f806b0b4603140a583e908da05dc1df80fb0a0601640148e390a9a3d4c2e2808b046245f4361820503c2178a02cc177018a01640168e5b01b505de2d1801f02960fa422780c504be2e3401a85c50caa05dc37a86fb199233c41958121090e108c6e04177a072369458d414b80be) (ReplayFast.packedGroup 6 0x1d841a2810719322c8465289c90d0e2014098881d0236066c613838510c1041e08190ad138a05bc6224103939605bc62540f580220f2c00580e1989a329c1a2816f139901de000806f003a04dc16c401d8002010c0bc80788023000461780110fa601e400780090816007403b8d2b07b2125c1d640778002004403c840b003a002404d81370fa615ec2818ead075a01f4838818f05561614070401d8002002c0088079001e007404d840b041601dc28140e1801603e200ec3e70a2a42440854011800200440b481790136002c09b8c2f013a082c3328eb50c7200743248f3b0891029e26b8b1c813b140c2054011800205e46178137013605a469280110816140c1d48d7e811b16146514011800200743ae857700210076000820b07b23224873400b84be002a008c3d91d5a0ef2005c0010816026c0088169001604ec281400b800200440b4806f003a102c26980fd026e30bc55b800b07b23ab47bb808d07d2113c080889b04c20ef44df85c505561954366809d014e03845c6811b03e62742070c11f1719029e1288bc2813b2b944bd81e9171902360008c2f00de007400583d91d5a02f40088179013603f409b83e719120ef46b784490702371c12d80011d5a04dc04680a7171a01d62e081268017000455b801102d2019403a80e1085e002c7e78ea8801700040378075003a03f409b83bf0af60ea404583ab081630bc00585c504b61b3407a85851f323d7405640758022026c1df8ec71b82048c0b14011800201bc00e840b01fa04dc61787d300f215ec00780090022097c05e810b07b2038404e848b00e9027608583e70a3e18fa03aced5075901be000828902f601f200ec00104b601d403c81791f22026c20584d301fa04dc16c823304be02f413081a50a060e043168b8d0a2e35ac00e8301013a0d2c227846d00de040c36b401d857e029c1a5800b003a113c29a85c5020719544cc81e9177d01d60008043001e102c09b82d90466097c08180bd00ea373c0b4838f021604141f3846b08da06c46a185c51a7a19f4305830080eb0004021813705b208cc12f80bd001e102c081809b0a060e04158807502160f9c236846b1a86171432a8105021a113c2698c871f4e0004021813705b208cc5df81038002097c05e800f01360f1415b840b026e082c2318f47017e042c24b807502460ac4794916681f3000407c8077164103e607c8b1f07962c0c0b7834512f503e60a080011ba6266401fc03f173103d60a0803081d730dc00040cb8136032c3918000819703ac00080f5052211a40be80f90196042c807830f0bea3be422540f9800203d4234817d12ba134207ac00102fa01f204dc00102fa03d4234800f01363ac4085812f045103d6863800081d73c2c00040e3891a171206fc3c7122903767628e2c81b70f1401840d99e96047486940a3a176028a039c0d902d2049403988e2814b09c44718f7f14ae029206cc9ad1f2205a489d40c7818e0f62068cdc5026e0a34205807d20d612fc2ff40c788160efc09b8ab7051a270403e8009086241ac7d783ac818b04ac18940c190b20cec408409989ee19bc04c40bf8b4608fa05ec22902f60d6c03e4039881604dc01c404d816e2b8a01cc0470fa612f425d83bd19120fa2001c45d0006013401c844b03220b5434d40bb8df2345437a83f51e0e0e9205cd0dd076a336438b83a5074e07e48d040b78ff600c2046c5f7011a02fa057c48d01dd02ae7f68f5a814b0e1c09c87fd014a13f40e040a5870e04e43fe82bb118a0704058801f04aa01ec33c905081430b5c02183ea8137060c875409980c61e4437c83e71a2a399c2e24097a2820d14136406d8d36060c03640959e9633cc05e409392fa09da032c0311b2601947ef802300d2014c18a8d0f085e024c2d185c50c8a126c6e281bc8127008c000806900ca3f7c055842f01c2346c029831502da0f2c1df8261012601c400880450af6016485e83570bf21914093409380ca3f7c011800100d2026405080ab01c2346c1e583bf079a099c1308053062a102c77c841501be093c278839b0c5e2bcc18085c5012601ec03e80451d71024e2ed818300ea3e0a032c3cb04c20f34133824f00a60c542e18d1b205e05b45bf80651b8a0e6c04a4065812e00048178d1b0b7e0fa4205848b004601a42478549079a099c1308053062a140c0388093001e011403e805923620b34032409780a60c54817816d0b7e0fa420585c307960efc13083cd04ce093c62c881b16fe02560a288ab105e0c6441c40938002371455b8dcf079a008c03483cb04ce0984047886700f20a548b0800f059a3a8c1b18d9301c20b1c31a80b30dae10bc2e081bc811f3b7c03a876b07d603fc101801481070d8c387406b8b46339c52b8149091a01aa038c0c700f501be7b086a100db0d8c03e406b9f5e1712032c2c7016501661f580430312160202bc52722e633e2025c79f21c1009e14689c100fa3d5c021817b046d00060008a0e803f003c00480ac801b109421386ea800700341f440018002000c025400180022efa006c2e500821322003c5af053a063c238867f073617a44bc8282800300045e3800d006211c400f81650b4609a40038c81004e23647ef85c5015e389a013c0310052007a003c00d006205942d183e9089e007c1e5806b004e063c0d08471108e0efc8d9868500ae)) (q (ReplayFast.packedGroup 6 0x2f605e816c812f025c0184085810a00c20a4c49103d905166d8803082871c5c004405d8076017202ac055000a312a0a0c02503e201b6160803880830104036413f897212fc4ae807c81b33d2c37d8cf10dea0364120906c827b0f9c7308e6e818b00140184085828e19cc04240a599ce04e2051c0c5068502262d4848080cb2064311880a8017044c17c80d0800b002c00289988017450400580650145002e00289990796002a002c005001100a60078089024900161e689150282391c014400180020014052413b9f82000202cc00500b20002047c005011e0002038c00500e2000205ec0bd000101b60368000818300140604139800a0fac000406b80d6000209bc2b7000104ce0029160826300140fe412b800a3a02094c001000a0c2a092c76b0001048e00285e88243001466a411b800a180208cc0051bf10456002833682270d5c00041119f220002087c8670001042e87e8000821342ec0004107800a4452082c4530001040e75d800081ff00147ce800081fb3ab400040f99ba6000207ac005067503c63e9800081d7295c00040e3800a300a070c00505290376147800081a300141ca40c7800a0e6a059c005073902ae002826a8147001413640a1800a093204fc005049500ee01d800081370014127407d80fa000203cc079000101ee03d8000811b05a40004077800a08945bf40739c8e0022005c263001501be002839b12fe065a02dc001003e02b48a7807880af089418f405181460002023c001000a07c415c81c507d5011600080050141010e000804503fe01ea01fc005059e0b4c1ce403d800200f4041807c807300141384035800a02aa013c5a9124d008e002807300010086002826e80172f0c1338d0f178a2e345df80570cbe2e6402d887e80132dfc002c021009a0084571800b04be00d4013803900020014018800b146e03f41c782450562008c6e7806f026e1ff40048bbf00620f2c1438b99007e04845c6403f850e1b946a485210846220c2cd400980020014018800b146e03f41c782450562008c1e58dcf00de102c143810d035201e40078009007e18142cd85210b861b9410c8ba4807f00c41e5840b09a60a1c00280b30846352462182c914f500e671a8000806b000403781370f7a00040138035185e002c01883d91b9e28dc205800500720fa48df8847007e122c1538f52807f00040058031185e0f646e7806f1b82170c10c8bc8807300040058027006a30bc1ec85a50b4e16fc4b04035800200c409b800b000a28dc6e7806f081603f402383bf078a43a48028f770fa60424168838f00ee06b41f483bd0b4a169c69284490be215543178153016219f473b82190119009e12d800a8043002c12d8b3d0002063c01881370016102c07e8005185e008401a83a1004d00d60008021185e2454005803101fa2e6401a8bc6804300c401087bf1b8a00c4005840b09a60a1c0028a8117922efc22b809f04be2e32010c031078a0a1c0028a811faa1bd43b7877b000200c4005840b09a603f40028c2f122a2a045e38bc1174e031c1fc802122ad009e1ec80390135002e018800b178a009c01f82868017009c0058bc7077e2e9c1e58bc3004e02dc6e78bc5000230bc48a8dd9000a2f0422d813d1585009e0008bc5000a30bc48a805107960efc0218a5d004e2c7c5858dd908ae116c58d80cf8f7e2c72013c04300a2009c591404380a2033c5e38027877e0f2c0218026819f01441df8ba7000a2a040008c2f122a0a1c1e5810f00c21bd43b790d1178501460288286818f031c14340278016009a063c10f01b9026e00080470fa63ddc3b58077019e32ea03bc9bf1912038c011406f839e0002005c0011efe394c05b840b1b9e002a021c001204a0342013c001026e001414689c100fa010c360402391ba1464493401585a23aaa008c6a10c961572002c0050061002e0008137204a0a3403e906b0af217cc2d4908e800b002c5e28011156e2efc1428001002a008c6178915000a00cc008809b1e961bd437c876f0de24344674806f1936009c5b3406f80021dbc617891507e641b47f4859d178e1564075401597860f2c5cc816f05090016002822b18d60efc623816f068a271a002c011156e026c03b8015000a01bc633845118d101be000809b002201dc00a800507be167c55b8047077e3ddc0378275077a2f042ac84510ba21f046214077800240945d340058b8e001200acc6f077e0d1408140058002026c5e08005008e2e9a002c00100f609d42cf8011156e0fe40028c6700de1ec41de40058002167c011813700ee097412c8b8d002a197c0028b9880ef000403d827500f205341fc874b0f461cb42ac843b0dea0ef47a589b8804700446e78ae2802b000403c8d210046040407f80151dae0fa2037c01d0016026c22483b70be217dc03b816a8023000404d8011051a01f40b480c700020a3400e813700de0b64214807d00160d14205827320d6163c11640c78002409461780c7013901de00080471df60ef2008c06f01361a7c0058011079601dc0708001013600740378c2f081608e407885031f2205a40d8800f00fa041400081370d120dac46340f1800230bc00e840b0472026c03787611ae603c475a82b105fe1a2410c407781ea00442bf809b001601dc07c818f0a3a140c4384077800203d40088077079601bc04d869f0016) (ReplayFast.packedGroup 6 0x2e3203ec0031922352421190c30c122afa035c0950b6241b2016c06b003e000c64a801f031e3d2c08e86f9194e31c43788d151d0e015c016407b803e2f2202bc057074e42240aa83a480e721cc421801f0c46062c2bf81cd013501c6336861e809300ec024813880d7007c035400180023132037c01f189901ae0028c4c80d32b8c014c0310006001401440599d0e2f0a007c00f0061015e0498cd8809b0b4c166804e80973d2c37c8d150096109472280d9074d01060018502807b000c5cd403980062efa015c0bf0b35007e0018031000a007c014c0011731008e04b8038803f000c01886a30046007c8a0802b005200f4322867d0c1601fa01ec03100561a8c01481aa8057000c01886a30139007e00180230d46007c01585030082002401e88588083000c28e80a70006147458d403d8d46048c1ba8af48057032c00186a3001201bc026401f8046007c02680231562002200fc03d00061a8c2818031000a039c015860b1ab2398c66b8341066a0b44058801f024a106421c403d8d4600f2015c02b10c2217c3538858805700ac44386b510ed00ae35486af10e9008e35180f5018e008c17b91410012044c08a801f00f609d41b482a50e7a1bdc03189988053010409f840a8007000c0a38058801f0014581400380ae00ac0668031021646f417882cd0282343c007805900422144012800300d21f0c01480b480d310d46f883e904161244051400380560334018810b237a0bec16682cf001e038407f8139020a01f40018c350416145418440599a1e003c01c4057801e343c01c80571a1e0334007805908ba22540a24059805240fc0104057801e343c01c8d0f001e008401880cd0c7a0b0400f87bf00e100ae06680311ffe00ac01d8109013e1efc2058ab70106341408d807f179101261018d6a805700ec084809f001e025c015811900ba006c010402b881613ac01d8079001e025c010802b003600fe0648124805700ec084800f012e0084075801b01f5009e06191bc800f001c018401180320172007c00f1f460042007c02b00ae00243518031002219dc3df840b007a003c2d18ce71eb60dec2f585df015e04c48aa8048801f00ac01f80310f7e002451b80110cee01140138139001e01a4089813500b101a635187bf007a231c16e8e63020e051c1a1403f80621a8c3df803d146e004433b82cf021e00fc1a788c70c1e4262013c0310f7e1a8c51b80110cee009a02bc6a3006228dc00886771ffe027c3df80df00d201ac01f8132804f009c01f8068805700ac023c12d006100ae018809917910046018802b002201cc7b5401180ae0044091818f018e216a013c00501fa049423180a48023343c01584f7004e1b5416280110bf602aa013c02b004e343c05584f70bf603bc1f4808d0b4e011a046c0ef11c21272013c02700ae063c55b800b0246216a02bc03100ae28dc06740738d92151202bc02b00e6015c46a83e880af00c4039802f09ee0dec0138e6300ae28dc063859d07ce023413a814b08e604340598091015502ce02980bd00e9024613389991646019c3e88c62811b00c40398009005e13dc0138a37018e0b72039c057006228dc01784f7018e129c0158069800a00f407e88c700f617ac0a5863680af00bc01884f7146e2c92023c2cd05f238ea015c0310056102a017c40b0061009e0188ab70816009c015c5c10919009e1bd84eb146e031c09d88c7185602f40dc401780f601e400b8069011e032467381010249008e08980b2800f28dc000c001000e14840c78023004e03e4088802f005601dc3b9402781ee2efc00385210dca045c5404023803200ec05b81111ffe373c01e80df0046027c084811901d20172011c5a3004e46ca003c0070002373c5e48d1b031e008c017857f006d008e06f8dcf016e00f401d809f003203a47ff810900f201746a68043025604640468a2e800f009468d80230002099405b8dcf000e04a4022818f008e042403d813902960464104820300a21f2c048805d00ae00ba023c999031e00ac01d802f00e601dc63380d30c21001e2d18f5b04ca070a000cbc502b22f0c1e28ba70b5e055c003899902b22f0c7ff80630df234540028e5f074e083c2908001008d05662d78527000e33dc4cc41578b5e41ec0038998805f002402689991b9e00f40ab8bc3078a04dc440886b178e088c517887d0b2a163c41a8f5b10f2089c031884f0df20d340f786f1005e11620abcdcf007a22045e086871791055610780d508f1054e4cc80978062001e5e28d1b0012081c04b8d0f2282001c0638ab117a504b60028b98812f081c6e28bc502ae025c5e080092392098c0a98155025a2a0209ac32d0269055e55b8bbe82a70a4c5e0415181da03ee07d805c810b00ec076805080070214001414f85de078c027413183ce164404d40c985a203240618e1d00ba0764098408d8d4645ac2ec91b301ce231c24685f70a0602340de40eb803a03ac16c414185ee46f2023c02502820774023414b859e0b34070409f807601ea027c04f013d026e027809a80bb017448a40e581ca2452076c0ed122903ee11e891481d303a448a40198032245200dc01b122900ee01d89148003000401840b99c8a02e206cc11d01b101ae03580fa80df063c037400389d6000a02bc0570011025608e8094806f00dc0044029811600a2020c0410421))) (q (q (ReplayFast.packedGroup 5 0x2662006c0db011a009400085af012e266400085af012e00340368082801b00040048ce50069002e00085af012d00065e28001007201a44cc804700a60c5405e8267031e0024018801f005e2cf410d8f01001a1484295811300161b440688bc30b8a0b3c17a80db0055003600480210afe019410d8f0100b614c429285990086013c0a7804d00be0b6c03a81270c4e0fa447480870fc2017403786410019007e08f818f0082007c26c8090806301fc03d402d805a00c2002c00514b5024600280c0803f007c64e408f9ffe00c2043c0c50291021606281208103373c018407f9b8a00c203bc00521e9000e001904880e700140d1406f800a215a032c0051095017e002885c80bb0014430405b800a20c202cc0031841012e0628c3c809303146224045818a01ba01fc005054900f600f8b0c806f007c5d7403580062d92019c01f16dd009e2788030804b031401e4001807200c4000802500ee08ac5e14025805200140048a3904ed0006001801f018a00c40128dcf00010096001801f001200cc02f8bc500722b8c7a586f50df21dbc3788d150286011c722908901720e9c1d280d501ae103429086070846012c66087950f261eb4299850f0a161b8c80d8081010e03cc1008b6d006a2dba010c005013645544184005800a00c2009c01300b618740ed4015803203940424005800a01fc0044005804a001401b801f000a0c5403d857f002a00843388027108a188c43e8629007d009e0028069031e0aec19e88170326066c4148027100100fe1e2807b1b8a04dc1b48069001206bc0c7862d0446165c02285c5237a04f4400819b032a205c41480a9011d005600f857f00d20014012831500f6063c021804f0c5a0aec17d803f0c461ffc0ce819b032a01cc0328015104100fe00280250086013c17d82bb00d20c5403d818f100606740cd819500e62064415801589e204bc00a4021804a450401040059ffe00ec03c81090032009403d8069031e00fc002812f0092024402e4049807601e40218049014100fe04f82bb007e016400880430141016601d807902120242002c00300b200ec03c81090032027c03d800500d2063c31580ed007e02466e28c34807f006401f405980320b0c02c808b025e007404280ac80b301ec01d8079003201a40c780c91b8a0492012d141004a2662024cdc5002900fe01d81090091009603d802500d2016401d809f02a2042401f804981d6012201fc0251ffe371401d8079031e00fa03ec003192101660968069058209940418039023a2e9c1e280f100b22f0c0a6807700f902360018c668107018c37c8d150de2422472f83a502aa33da03fc06906e6) (ReplayFast.packedGroup 4 0x1bf439f803e8007008402380070a4e000c37240219332025c00bc00500f60004047807f0102005c4cc807b001601a401784d30102008408e82770047350403940218002002c0108069011e00bc2698e710e4e01dc5e180591cea099401a4021804a002c034802f09a60474039827f0e4d002e0a6800a803f09d4004400d800a0422005c00500f10026000809e800b00ec000c021000a00dc002801f001200047228032800300042d78023000a0b0400580450042007c0028007010600f2005c005003e0b0401080010b5e00b2002c00b000216bc0a980050011002e00085af012e266403480470016063c004800100c61be468a86f1001a009c0158ef5074e00e45b382c100ad00e600080630dea01ac006402b80422e9a013c0010b5e008a005c0010b5e008c005868f0072009c0448047000216bc04b899900c61be468a802b020613341f383a519ee3bac4c884230a42164c1618070807315b406e85e4805718b41c4400b80fe002c4cc80210002018c37a800d0056015402585a1009100ae00080630df234540068cef1a8e33dc212802b0042000403186f5001a31bc7618c688057001c006802b1646036464d402b8002018c37e8d75001a167c05d91488043002406d80010b5e00140a9400d80162664004800d000b00145e1401f8016)) (q (ReplayFast.packedGroup 2 0xc0048001000a006c04581510f2d0016003810d0006007400280010052003401880191ad6022c00a805100223e2c0094007801600840148031000e005c024800f09b2008c0334017804a001e00f8021000e005c01080850dc9007600e80038002023c00b8021003e2f0c001807d157e038c08b800780c2) (ReplayFast.packedGroup 0 0xd003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25780 : (runProg 6 (evenMask 217) (s25780,get4 s25780 0) p25780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h44 h56 h72 h74 h85 h86 h102 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s25780 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z7093,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7669 u44 44) u108 108),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 Z2950 57)⟩,⟨⟨Z406,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),Z406,Z406⟩,⟨Z1173,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z1173,Z1173⟩,⟨(R Z2350 u38 38),(R (R Z7802 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3209⟩,⟨⟨Z648,Z6789,Z648,Z648⟩,⟨Z1446,Z7445,Z1446,Z1446⟩,(R Z2483 u108 108),Z3382⟩,⟨⟨Z768,Z6942,Z768,Z768⟩,⟨Z1641,(R (R Z7572 u21 21) u85 85),Z1641,Z1641⟩,Z2649,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4771 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z7121 u44 44) u108 108),Z1005,Z1005⟩,⟨(R Z2112 u97 97),(R (R Z7712 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3052⟩,⟨⟨(R u74 Z498 74),(R (R Z5187 u56 56) u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z7355 u44 44) u108 108),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2379 u102 102),(R (R Z7828 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3263 u123 123)⟩,⟨⟨Z691,Z6823,Z691,Z691⟩,⟨Z1512,(R (R Z7471 u44 44) u108 108),Z1512,Z1512⟩,Z2541,Z3463⟩,⟨⟨(R Z799 u8 8),(R (R Z6968 u21 21) u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1712,(R (R Z7594 u21 21) u85 85),Z1712,Z1712⟩,(R u37 Z2714 37),Z3750⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4827 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z7155 u44 44) u108 108),Z1031,Z1031⟩,⟨(R (R Z2193 u44 44) u59 59),Z7742,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z541 91),Z5736,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u74 Z1350 74),(R (R Z7381 u44 44) u108 108),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2420,Z3291⟩,⟨⟨Z713,Z6870,Z713,Z713⟩,⟨(R u86 Z1546 86),(R (R Z7496 u21 21) u85 85),(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2579,Z3551⟩,⟨⟨(R Z829 u72 72),Z7014,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u100 Z1847 100),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u86 Z2788 86),Z3813⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R Z4858 u8 8) u72 72),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u86 Z1137 86),Z7303,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z2310 101),(R (R Z7769 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3180⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z5870 u56 56) u120 120),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1397 27),(R (R Z7413 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2449,Z3319⟩,⟨⟨Z744,(R (R Z6919 u21 21) u85 85),Z744,Z744⟩,⟨(R u91 Z1596 91),Z7542,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2613,Z3620⟩,⟨⟨Z918,Z7058,Z918,Z918⟩,⟨(R u37 Z1880 37),(R (R Z7631 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2855 u103 103) u120 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4752 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R (R Z7097 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7673,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5065,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1182,(R (R Z7330 u21 21) u85 85),Z1182,Z1182⟩,⟨(R Z2355 u38 38),Z7811,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z669 u69 69),(R (R Z6799 u44 44) u108 108),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1483,Z7453,Z1483,Z1483⟩,(R Z2487 u108 108),Z3388⟩,⟨⟨Z773,(R (R Z6952 u44 44) u108 108),Z773,Z773⟩,⟨Z1645,(R (R Z7578 u21 21) u85 85),Z1645,Z1645⟩,(R (R Z2670 u36 36) u56 56),Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1011,Z7132,Z1011,Z1011⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7716 u44 44) u108 108),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3089⟩,⟨⟨(R u74 Z503 74),Z5366,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z7359,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2388,(R (R Z7832 u44 44) u108 108),Z2388,Z2388⟩,Z3268⟩,⟨⟨Z700,Z6835,Z700,Z700⟩,⟨(R Z1525 u22 22),Z7475,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2554,Z3472⟩,⟨⟨Z807,Z6978,Z807,Z807⟩,⟨(R u100 Z1752 100),(R (R Z7599 u21 21) u85 85),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u101 Z2738 101),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4836 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z7159,Z1035,Z1035⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7751 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z5748 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1365 27),Z7385,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2429 u103 103),Z3297⟩,⟨⟨Z717,Z6874,Z717,Z717⟩,⟨(R u27 Z1559 27),Z7502,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2584,Z3572⟩,⟨⟨(R u65 Z872 65),(R (R Z7019 u44 44) u108 108),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u100 Z1854 100),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2817,Z3818⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4876 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u86 Z1141 86),Z7309,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z2317 101),(R (R Z7777 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3195⟩,⟨⟨(R u74 Z602 74),Z6719,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1401 27),(R (R Z7421 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2458 u44 44),Z3339⟩,⟨⟨Z752,(R (R Z6925 u44 44) u108 108),Z752,Z752⟩,⟨Z1606,(R (R Z7548 u44 44) u108 108),Z1606,Z1606⟩,Z2623,Z3637⟩,⟨⟨Z924,(R (R Z7069 u21 21) u85 85),Z924,Z924⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z7645 u44 44) u108 108),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u57 Z2926 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4761 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R (R Z7101 u21 21) u85 85),Z990,Z990⟩,⟨(R u57 Z2074 57),(R (R Z7690 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z5111 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1194,Z7340,Z1194,Z1194⟩,⟨Z2361,(R (R Z7820 u44 44) u108 108),Z2361,Z2361⟩,Z3246⟩,⟨⟨Z674,(R (R Z6809 u21 21) u85 85),Z674,Z674⟩,⟨(R (R Z1498 u85 85) u89 89),Z7462,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u57 Z2499 57),Z3433⟩,⟨⟨Z778,(R (R Z6960 u21 21) u85 85),Z778,Z778⟩,⟨Z1650,(R (R Z7584 u21 21) u85 85),Z1650,Z1650⟩,Z2677,Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4788 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,(R (R Z7138 u44 44) u108 108),Z1021,Z1021⟩,⟨Z2160,Z7720,Z2160,Z2160⟩,(R Z3100 u123 123)⟩,⟨⟨(R u74 Z508 74),(R (R Z5404 u56 56) u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7371,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2403,Z7836,Z2403,Z2403⟩,Z3276⟩,⟨⟨(R u74 Z704 74),(R (R Z6856 u44 44) u108 108),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u86 Z1531 86),Z7481,(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2561,Z3491⟩,⟨⟨Z816,Z6988,Z816,Z816⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2758,Z3783⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R (R Z4846 u8 8) u72 72),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1039,Z7165,Z1039,Z1039⟩,⟨(R u37 Z2278 37),Z7755,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z558 91),Z5850,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z7390,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2434 u103 103),Z3306⟩,⟨⟨Z726,Z6893,Z726,Z726⟩,⟨(R u27 Z1572 27),Z7507,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2589,Z3578⟩,⟨⟨Z898,Z7023,Z898,Z898⟩,⟨(R u100 Z1863 100),(R (R Z7621 u21 21) u85 85),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R Z2829 u56 56),Z3825⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u86 (R Z1145 u85 85) 86),Z7315,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨Z2329,(R (R Z7781 u44 44) u108 108),Z2329,Z2329⟩,Z3199⟩,⟨⟨(R Z616 u108 108),(R (R Z6741 u44 44) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),Z7430,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2469,Z3353⟩,⟨⟨Z757,Z6931,Z757,Z757⟩,⟨Z1618,Z7552,Z1618,Z1618⟩,Z2632,Z3644⟩,⟨⟨Z933,Z7077,Z933,Z933⟩,⟨(R u37 Z1962 37),Z7649,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2933 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4765 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1000,(R (R Z7106 u21 21) u85 85),Z1000,Z1000⟩,⟨(R u121 Z2100 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z492 74),Z5171,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1198 u85 85),(R (R Z7346 u44 44) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2371,(R (R Z7824 u44 44) u108 108),Z2371,Z2371⟩,(R Z3258 u123 123)⟩,⟨⟨Z681,(R (R Z6814 u21 21) u85 85),Z681,Z681⟩,⟨Z1504,Z7467,Z1504,Z1504⟩,(R u121 Z2525 121),Z3443⟩,⟨⟨Z787,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z787,Z787⟩,⟨Z1655,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z1655,Z1655⟩,(R u100 Z2693 100),Z3724⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4797 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,Z7150,Z1027,Z1027⟩,⟨(R Z2164 u108 108),Z7726,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z5582 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z7377 u44 44) u108 108),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,Z2411,(R Z3286 u56 56)⟩,⟨⟨(R u74 Z709 74),(R (R Z6865 u44 44) u108 108),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1539,(R (R Z7492 u21 21) u85 85),Z1539,Z1539⟩,Z2573,Z3542⟩,⟨⟨(R Z825 u72 72),(R (R Z7002 u44 44) u108 108),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u100 Z1800 100),(R (R Z7609 u21 21) u85 85),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z2778 u22 22) u38 38),Z3792⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4852 u8 8) u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u86 Z1133 86),Z7297,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z2290 37),Z7762,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3172⟩,⟨⟨Z582,(R (R Z5857 u56 56) u120 120),Z582,Z582⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7400,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2439,(R Z3314 u120 120)⟩,⟨⟨Z732,Z6899,Z732,Z732⟩,⟨(R u91 Z1586 91),Z7526,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2594,Z3603⟩,⟨⟨(R u86 Z910 86),Z7036,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7625 u21 21) u85 85),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2845,Z3839⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1156,(R (R Z7321 u21 21) u85 85),Z1156,Z1156⟩,⟨Z2341,(R (R Z7797 u44 44) u108 108),Z2341,Z2341⟩,Z3205⟩,⟨⟨(R Z640 u5 5),(R (R Z6772 u44 44) u108 108),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1427 91),Z7439,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2476,Z3375⟩,⟨⟨Z761,Z6938,Z761,Z761⟩,⟨Z1626,(R (R Z7568 u21 21) u85 85),Z1626,Z1626⟩,(R Z2644 u123 123),Z3661⟩,⟨⟨(R u27 Z945 27),Z7084,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),(R (R Z7660 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4748 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),Z7094,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7670 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z417 1),(R (R Z4901 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1174 u21 21),(R (R Z7326 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2351 u38 38),Z7803,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3210⟩,⟨⟨Z650,Z6792,Z650,Z650⟩,⟨Z1447,(R (R Z7446 u44 44) u108 108),Z1447,Z1447⟩,(R Z2484 u108 108),Z3384⟩,⟨⟨Z770,(R (R Z6946 u21 21) u85 85),Z770,Z770⟩,⟨Z1642,(R (R Z7573 u21 21) u85 85),Z1642,Z1642⟩,Z2651,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4775 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,Z7122,Z1006,Z1006⟩,⟨Z2117,(R (R Z7713 u44 44) u108 108),Z2117,Z2117⟩,(R Z3074 u59 59)⟩,⟨⟨(R u74 Z499 74),(R (R Z5188 u56 56) u120 120),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z7356,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R Z2380 u102 102),(R (R Z7829 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3264⟩,⟨⟨Z695,Z6829,Z695,Z695⟩,⟨Z1513,(R (R Z7472 u44 44) u108 108),Z1513,Z1513⟩,Z2547,Z3465⟩,⟨⟨(R Z801 u8 8),(R (R Z6969 u21 21) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z7595 u21 21) u85 85),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R u101 Z2729 101),Z3752⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4831 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,(R (R Z7156 u44 44) u108 108),Z1032,Z1032⟩,⟨Z2207,(R (R Z7748 u44 44) u108 108),Z2207,Z2207⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),Z5737,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1352 74),(R (R Z7382 u44 44) u108 108),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2421,Z3293⟩,⟨⟨(R u74 Z714 74),Z6871,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1549,(R (R Z7497 u21 21) u85 85),Z1549,Z1549⟩,Z2580,Z3563⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z7016 u44 44) u108 108),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u100 Z1848 100),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u86 Z2797 86),Z3814⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R Z4869 u8 8) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 Z1138 86),Z7304,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z2311 101),Z7771,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3181⟩,⟨⟨(R u74 Z592 74),(R (R Z5871 u56 56) u120 120),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2450,Z3321⟩,⟨⟨Z747,Z6921,Z747,Z747⟩,⟨(R u91 Z1597 91),Z7544,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2616 u59 59),Z3632⟩,⟨⟨(R u86 Z920 86),(R (R Z7061 u44 44) u108 108),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 Z1885 37),(R (R Z7632 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2856 u103 103) u120 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4755 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),(R (R Z7098 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7674,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5066,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1183,Z7333,Z1183,Z1183⟩,⟨Z2356,Z7816,Z2356,Z2356⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z670 u69 69),Z6800,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1489,(R (R Z7454 u44 44) u108 108),Z1489,Z1489⟩,(R u57 Z2490 57),Z3390⟩,⟨⟨Z774,Z6954,Z774,Z774⟩,⟨Z1646,(R (R Z7579 u21 21) u85 85),Z1646,Z1646⟩,(R (R Z2672 u36 36) u56 56),Z3694⟩⟩,⟨⟨⟨Z88,(R (R Z4781 u8 8) u72 72),Z88,Z88⟩,⟨Z1016,Z7133,Z1016,Z1016⟩,⟨Z2148,(R (R Z7717 u44 44) u108 108),Z2148,Z2148⟩,Z3093⟩,⟨⟨(R u74 Z504 74),(R (R Z5369 u56 56) u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u86 Z1228 86),(R (R Z7363 u44 44) u108 108),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2389,Z7833,Z2389,Z2389⟩,Z3270⟩,⟨⟨Z701,(R (R Z6841 u44 44) u108 108),Z701,Z701⟩,⟨(R Z1526 u22 22),Z7476,(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2557,Z3475⟩,⟨⟨Z809,Z6983,Z809,Z809⟩,⟨(R u100 Z1753 100),(R (R Z7601 u21 21) u85 85),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u101 Z2740 101),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4838 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,Z7160,Z1036,Z1036⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7752 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z5749 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7386,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2430 u103 103),Z3300⟩,⟨⟨Z721,Z6880,Z721,Z721⟩,⟨(R u27 Z1564 27),Z7504,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2585,Z3574⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7020 u44 44) u108 108),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u100 Z1856 100),(R (R Z7618 u21 21) u85 85),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2819,Z3820⟩⟩,⟨⟨⟨Z300,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),Z300,Z300⟩,⟨(R u86 (R Z1142 u85 85) 86),Z7310,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R u101 Z2320 101),(R (R Z7778 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3196⟩,⟨⟨(R u74 Z603 74),(R (R Z6724 u44 44) u108 108),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1402 27),(R (R Z7422 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2463,Z3341⟩,⟨⟨Z753,Z6926,Z753,Z753⟩,⟨Z1608,(R (R Z7549 u44 44) u108 108),Z1608,Z1608⟩,Z2626,Z3639⟩,⟨⟨(R u86 Z926 86),Z7072,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u37 Z1959 37),Z7646,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4762 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R (R Z7102 u21 21) u85 85),Z992,Z992⟩,⟨(R u57 Z2076 57),Z7691,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z486 74),(R (R Z5123 u56 56) u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1195 u85 85),Z7341,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2365,(R (R Z7821 u44 44) u108 108),Z2365,Z2365⟩,Z3251⟩,⟨⟨Z675,(R (R Z6810 u21 21) u85 85),Z675,Z675⟩,⟨(R (R Z1499 u85 85) u89 89),Z7463,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2516 121),Z3434⟩,⟨⟨Z780,(R (R Z6961 u21 21) u85 85),Z780,Z780⟩,⟨Z1652,(R (R Z7586 u21 21) u85 85),Z1652,Z1652⟩,(R u100 Z2681 100),Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4792 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1022,Z7144,Z1022,Z1022⟩,⟨(R u74 Z2161 74),Z7722,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u74 Z509 74),(R (R Z5408 u56 56) u120 120),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1307,Z7372,Z1307,Z1307⟩,⟨Z2404,Z7845,Z2404,Z2404⟩,Z3277⟩,⟨⟨Z706,Z6861,Z706,Z706⟩,⟨Z1533,Z7482,Z1533,Z1533⟩,Z2563,Z3495⟩,⟨⟨Z819,Z6992,Z819,Z819⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7606 u21 21) u85 85),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R (R Z2774 u38 38) u56 56),Z3784⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R (R Z4847 u8 8) u72 72),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1040,Z7168,Z1040,Z1040⟩,⟨(R u37 Z2281 37),Z7756,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z560,Z5851,Z560,Z560⟩,⟨(R u91 Z1387 91),Z7395,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2435,Z3309⟩,⟨⟨Z727,(R (R Z6894 u44 44) u108 108),Z727,Z727⟩,⟨(R u91 Z1580 91),Z7512,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2590,Z3579⟩,⟨⟨(R (R Z904 u2 2) u22 22),Z7029,(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z7622 u21 21) u85 85),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R Z2830 u56 56),Z3830⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4886 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u86 (R Z1146 u85 85) 86),Z7316,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨Z2335,Z7789,Z2335,Z2335⟩,Z3200⟩,⟨⟨Z618,Z6742,Z618,Z618⟩,⟨(R u91 Z1424 91),Z7434,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2470,Z3359⟩,⟨⟨Z758,Z6932,Z758,Z758⟩,⟨Z1620,Z7557,Z1620,Z1620⟩,Z2636,Z3645⟩,⟨⟨Z936,Z7078,Z936,Z936⟩,⟨(R u37 Z1969 37),Z7650,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2939 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4766 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R (R Z7111 u44 44) u108 108),Z1001,Z1001⟩,⟨(R u121 Z2102 121),Z7699,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z495 74),(R (R Z5174 u56 56) u120 120),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1199,Z7347,Z1199,Z1199⟩,⟨Z2374,(R (R Z7825 u44 44) u108 108),Z2374,Z2374⟩,(R Z3259 u123 123)⟩,⟨⟨Z685,(R (R Z6815 u21 21) u85 85),Z685,Z685⟩,⟨Z1506,(R (R Z7468 u44 44) u108 108),Z1506,Z1506⟩,(R u121 Z2529 121),Z3446⟩,⟨⟨Z789,(R (R Z6965 u21 21) u85 85),Z789,Z789⟩,⟨Z1656,(R (R Z7591 u21 21) u85 85),Z1656,Z1656⟩,(R Z2695 u120 120),Z3743⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4798 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R (R Z7152 u44 44) u108 108),Z1028,Z1028⟩,⟨Z2170,Z7728,Z2170,Z2170⟩,(R u57 Z3110 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z5583 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1345 74),(R (R Z7378 u44 44) u108 108),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2412,(R Z3288 u56 56)⟩,⟨⟨(R u74 Z710 74),(R (R Z6866 u44 44) u108 108),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u86 Z1540 86),(R (R Z7493 u21 21) u85 85),(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2574,Z3545⟩,⟨⟨Z826,Z7007,Z826,Z826⟩,⟨(R u100 Z1801 100),(R (R Z7610 u21 21) u85 85),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3799⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u86 Z1134 86),Z7299,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z2291 37),Z7765,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3173⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z5859 u56 56) u120 120),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1394,(R (R Z7404 u44 44) u108 108),Z1394,Z1394⟩,Z2443,(R Z3315 u120 120)⟩,⟨⟨Z733,Z6900,Z733,Z733⟩,⟨(R u91 Z1590 91),(R (R Z7532 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2600,Z3613⟩,⟨⟨Z911,Z7054,Z911,Z911⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z7627 u21 21) u85 85),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,Z2847,Z3840⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4891 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1158,(R (R Z7322 u21 21) u85 85),Z1158,Z1158⟩,⟨Z2342,(R (R Z7798 u44 44) u108 108),Z2342,Z2342⟩,Z3206⟩,⟨⟨(R Z642 u5 5),Z6773,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1428 91),Z7440,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2477,Z3376⟩,⟨⟨Z764,(R (R Z6939 u44 44) u108 108),Z764,Z764⟩,⟨Z1628,(R (R Z7569 u21 21) u85 85),Z1628,Z1628⟩,(R Z2645 u123 123),Z3663⟩,⟨⟨(R u27 Z954 27),Z7085,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1973 37),Z7663,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2947 57),Z3888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4750 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R (R Z7095 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7671 u44 44) u108 108),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z424 1),(R (R Z4902 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1180,(R (R Z7328 u21 21) u85 85),Z1180,Z1180⟩,⟨(R Z2353 u38 38),Z7807,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3211⟩,⟨⟨(R Z665 u69 69),(R (R Z6793 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7447,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2485,Z3385⟩,⟨⟨Z771,Z6947,Z771,Z771⟩,⟨Z1643,(R (R Z7574 u21 21) u85 85),Z1643,Z1643⟩,Z2656,Z3690⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4776 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1008,Z7128,Z1008,Z1008⟩,⟨Z2122,(R (R Z7714 u44 44) u108 108),Z2122,Z2122⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R u74 Z501 74),(R (R Z5189 u56 56) u120 120),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z7357,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R Z2381 u102 102),(R (R Z7830 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3265⟩,⟨⟨(R u74 Z698 74),(R (R Z6832 u44 44) u108 108),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1522 u22 22),(R (R Z7473 u44 44) u108 108),(R Z1522 u22 22),(R Z1522 u22 22)⟩,Z2551,Z3469⟩,⟨⟨(R Z802 u8 8),(R (R Z6970 u21 21) u85 85),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R Z7596 u21 21) u85 85),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38)⟩,(R u101 Z2732 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1033,(R (R Z7157 u44 44) u108 108),Z1033,Z1033⟩,⟨Z2211,(R (R Z7749 u44 44) u108 108),Z2211,Z2211⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z5739 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u74 Z1353 74),Z7383,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2424,Z3294⟩,⟨⟨(R u74 Z715 74),Z6872,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1554 27),(R (R Z7498 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2582,Z3564⟩,⟨⟨(R u65 Z859 65),(R (R Z7017 u44 44) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u100 Z1850 100),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R (R Z2800 u102 102) u120 120),Z3816⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 Z1139 86),(R (R Z7307 u21 21) u85 85),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z2313 101),Z7774,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3186⟩,⟨⟨(R u74 Z593 74),Z6713,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1399 27),(R (R Z7417 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2451,Z3322⟩,⟨⟨Z749,Z6922,Z749,Z749⟩,⟨(R u91 Z1598 91),(R (R Z7546 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2618 u59 59),Z3633⟩,⟨⟨(R u86 Z921 86),Z7062,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7636 u44 44) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R (R Z2857 u103 103) u120 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4757 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R Z7099 u21 21) u85 85),Z985,Z985⟩,⟨(R u57 Z2067 57),Z7678,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5072,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1184,(R (R Z7336 u44 44) u108 108),Z1184,Z1184⟩,⟨Z2358,(R (R Z7818 u44 44) u108 108),Z2358,Z2358⟩,Z3239⟩,⟨⟨Z671,(R (R Z6806 u21 21) u85 85),Z671,Z671⟩,⟨(R (R Z1494 u85 85) u89 89),Z7460,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u57 Z2493 57),Z3403⟩,⟨⟨Z775,Z6957,Z775,Z775⟩,⟨Z1648,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z1648,Z1648⟩,(R (R Z2673 u36 36) u56 56),Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4783 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z7135,Z1018,Z1018⟩,⟨(R u74 Z2150 74),Z7718,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3096⟩,⟨⟨(R u74 Z506 74),Z5401,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u86 Z1229 86),Z7366,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2392,Z7834,Z2392,Z2392⟩,Z3271⟩,⟨⟨(R u74 Z702 74),Z6843,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u86 Z1528 86),Z7478,(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2558,Z3477⟩,⟨⟨Z810,Z6986,Z810,Z810⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7603 u21 21) u85 85),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R Z2748 u85 85),Z3776⟩⟩,⟨⟨⟨Z139,(R (R Z4842 u8 8) u72 72),Z139,Z139⟩,⟨Z1037,Z7161,Z1037,Z1037⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7753 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z5839 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z7388,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2432 u103 103),Z3302⟩,⟨⟨Z724,(R (R Z6888 u21 21) u85 85),Z724,Z724⟩,⟨(R u27 Z1566 27),(R (R Z7505 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2586,Z3575⟩,⟨⟨Z883,(R (R Z7021 u44 44) u108 108),Z883,Z883⟩,⟨(R u100 Z1857 100),(R (R Z7619 u21 21) u85 85),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2824,Z3823⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4882 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u86 (R Z1143 u85 85) 86),(R (R Z7313 u44 44) u108 108),(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨(R u101 Z2322 101),(R (R Z7779 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3197⟩,⟨⟨(R u74 Z605 74),Z6728,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1421 91),Z7426,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2464,Z3351⟩,⟨⟨Z754,Z6927,Z754,Z754⟩,⟨Z1614,(R (R Z7550 u44 44) u108 108),Z1614,Z1614⟩,Z2627,Z3641⟩,⟨⟨(R u86 Z927 86),Z7074,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u37 Z1960 37),Z7647,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2931 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4763 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z995,(R (R Z7103 u21 21) u85 85),Z995,Z995⟩,⟨(R u121 Z2093 121),Z7693,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z5144 u56 56) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1196 u85 85),Z7343,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2367,(R (R Z7822 u44 44) u108 108),Z2367,Z2367⟩,Z3252⟩,⟨⟨Z679,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z679,Z679⟩,⟨Z1500,Z7464,Z1500,Z1500⟩,(R u121 Z2519 121),Z3439⟩,⟨⟨Z783,(R (R Z6962 u21 21) u85 85),Z783,Z783⟩,⟨Z1653,(R (R Z7588 u21 21) u85 85),Z1653,Z1653⟩,(R u100 Z2683 100),Z3721⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,(R (R Z7145 u44 44) u108 108),Z1025,Z1025⟩,⟨(R u74 Z2162 74),Z7723,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u74 Z510 74),(R (R Z5412 u56 56) u120 120),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1329 u25 25),Z7375,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2406,Z7846,Z2406,Z2406⟩,Z3280⟩,⟨⟨Z707,(R (R Z6863 u44 44) u108 108),Z707,Z707⟩,⟨(R u86 Z1535 86),(R (R Z7489 u21 21) u85 85),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2568,Z3508⟩,⟨⟨Z822,(R (R Z6994 u44 44) u108 108),Z822,Z822⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7607 u21 21) u85 85),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3786⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R Z4848 u8 8) u72 72),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1041,Z7170,Z1041,Z1041⟩,⟨(R u37 Z2284 37),Z7759,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158⟩,⟨⟨Z565,Z5852,Z565,Z565⟩,⟨(R u91 Z1388 91),Z7396,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2437,(R Z3311 u120 120)⟩,⟨⟨Z728,Z6896,Z728,Z728⟩,⟨(R u91 Z1584 91),(R (R Z7524 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2591,Z3596⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z7030,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7623 u21 21) u85 85),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R Z2831 u56 56),Z3833⟩⟩,⟨⟨⟨Z343,(R (R Z4887 u8 8) u72 72),Z343,Z343⟩,⟨Z1148,Z7319,Z1148,Z1148⟩,⟨Z2336,Z7790,Z2336,Z2336⟩,Z3201⟩,⟨⟨Z621,Z6768,Z621,Z621⟩,⟨(R u91 Z1425 91),(R (R Z7437 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2471,Z3372⟩,⟨⟨Z759,(R (R Z6933 u21 21) u85 85),Z759,Z759⟩,⟨Z1621,Z7560,Z1621,Z1621⟩,Z2639,Z3649⟩,⟨⟨(R u27 Z938 27),(R (R Z7082 u21 21) u85 85),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1970 37),(R (R Z7653 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2940 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4767 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z7113,Z1002,Z1002⟩,⟨(R u121 Z2106 121),Z7700,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z496 74),Z5177,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1201,Z7348,Z1201,Z1201⟩,⟨(R Z2376 u102 102),(R (R Z7826 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3260 u123 123)⟩,⟨⟨Z686,Z6819,Z686,Z686⟩,⟨Z1507,(R (R Z7469 u44 44) u108 108),Z1507,Z1507⟩,(R u121 Z2532 121),Z3449⟩,⟨⟨Z796,(R (R Z6966 u21 21) u85 85),Z796,Z796⟩,⟨Z1657,(R (R Z7592 u21 21) u85 85),Z1657,Z1657⟩,Z2700,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4815 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,(R (R Z7153 u44 44) u108 108),Z1029,Z1029⟩,⟨Z2181,(R (R Z7734 u44 44) u108 108),Z2181,Z2181⟩,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z524 27),(R (R Z5594 u56 56) u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u74 Z1347 74),(R (R Z7379 u44 44) u108 108),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2415,(R Z3289 u56 56)⟩,⟨⟨Z711,(R (R Z6867 u44 44) u108 108),Z711,Z711⟩,⟨(R u86 Z1543 86),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u86 Z1543 86),(R u86 Z1543 86)⟩,Z2577,Z3546⟩,⟨⟨(R Z827 u72 72),Z7008,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7611 u21 21) u85 85),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2784,Z3810⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4856 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u86 Z1135 86),(R (R Z7300 u44 44) u108 108),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z2304 101),Z7766,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3174⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z5863 u56 56) u120 120),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z7406,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2444,(R Z3316 u120 120)⟩,⟨⟨Z739,Z6917,Z739,Z739⟩,⟨(R u91 Z1591 91),Z7537,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2604,Z3615⟩,⟨⟨(R u86 Z914 86),(R (R Z7055 u21 21) u85 85),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z7628 u21 21) u85 85),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,Z2850,Z3841⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1167,(R (R Z7323 u21 21) u85 85),Z1167,Z1167⟩,⟨Z2345,(R (R Z7800 u44 44) u108 108),Z2345,Z2345⟩,Z3207⟩,⟨⟨(R Z643 u5 5),Z6785,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1429 91),Z7441,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2481,Z3378⟩,⟨⟨Z765,Z6940,Z765,Z765⟩,⟨Z1629,(R (R Z7570 u21 21) u85 85),Z1629,Z1629⟩,(R Z2646 u123 123),Z3665⟩,⟨⟨(R u91 Z964 91),(R (R Z7088 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1974 37),(R (R Z7667 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2948 57),Z3891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z4751 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u91 Z979 91),(R (R Z7096 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7672 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4903 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1181,(R (R Z7329 u21 21) u85 85),Z1181,Z1181⟩,⟨(R Z2354 u38 38),Z7810,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3219⟩,⟨⟨(R Z666 u69 69),Z6795,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1476,Z7452,Z1476,Z1476⟩,(R Z2486 u108 108),Z3386⟩,⟨⟨Z772,Z6948,Z772,Z772⟩,⟨Z1644,(R (R Z7575 u21 21) u85 85),Z1644,Z1644⟩,Z2662,Z3691⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4777 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1009,(R (R Z7130 u44 44) u108 108),Z1009,Z1009⟩,⟨Z2134,(R (R Z7715 u44 44) u108 108),Z2134,Z2134⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u74 Z502 74),Z5261,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7358,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2382,(R (R Z7831 u44 44) u108 108),Z2382,Z2382⟩,Z3267⟩,⟨⟨Z699,Z6833,Z699,Z699⟩,⟨(R Z1524 u22 22),Z7474,(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2553,Z3470⟩,⟨⟨(R Z803 u8 8),(R (R Z6975 u44 44) u108 108),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38)⟩,(R u101 Z2734 101),Z3757⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4835 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,Z7158,Z1034,Z1034⟩,⟨Z2214,(R (R Z7750 u44 44) u108 108),Z2214,Z2214⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z5747 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1355 u89 89),Z7384,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2427,Z3296⟩,⟨⟨(R u74 Z716 74),Z6873,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1558 27),(R (R Z7499 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2583,Z3570⟩,⟨⟨(R u65 Z866 65),(R (R Z7018 u44 44) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u100 Z1851 100),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2806,Z3817⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R Z4874 u8 8) u72 72),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u86 Z1140 86),Z7308,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z2316 101),(R (R Z7776 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3192⟩,⟨⟨Z596,(R (R Z6718 u21 21) u85 85),Z596,Z596⟩,⟨(R u27 Z1400 27),(R (R Z7419 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2455,Z3326⟩,⟨⟨Z751,Z6923,Z751,Z751⟩,⟨Z1603,(R (R Z7547 u44 44) u108 108),Z1603,Z1603⟩,Z2621,Z3635⟩,⟨⟨(R u86 Z922 86),Z7068,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 Z1901 101),Z7643,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2858 u103 103),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4759 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z989,Z989⟩,⟨(R u57 Z2070 57),Z7680,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z5084 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z7337,Z1193,Z1193⟩,⟨Z2359,(R (R Z7819 u44 44) u108 108),Z2359,Z2359⟩,Z3245⟩,⟨⟨Z673,(R (R Z6807 u21 21) u85 85),Z673,Z673⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7461 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u57 Z2497 57),Z3432⟩,⟨⟨Z777,(R (R Z6959 u21 21) u85 85),Z777,Z777⟩,⟨Z1649,(R (R Z7582 u21 21) u85 85),Z1649,Z1649⟩,(R u100 Z2676 100),Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4787 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,Z7136,Z1019,Z1019⟩,⟨(R u74 Z2152 74),Z7719,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u74 Z507 74),Z5402,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u86 Z1238 86),(R (R Z7370 u44 44) u108 108),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2401,Z7835,Z2401,Z2401⟩,Z3274⟩,⟨⟨(R u74 Z703 74),(R (R Z6849 u44 44) u108 108),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1530,Z7480,Z1530,Z1530⟩,Z2560,Z3489⟩,⟨⟨Z815,Z6987,Z815,Z815⟩,⟨Z1765,(R (R Z7604 u21 21) u85 85),Z1765,Z1765⟩,Z2753,Z3780⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),Z141,Z141⟩,⟨Z1038,Z7163,Z1038,Z1038⟩,⟨Z2276,Z7754,Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z5849 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z7389,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2433 u103 103),Z3303⟩,⟨⟨Z725,Z6891,Z725,Z725⟩,⟨(R u27 Z1570 27),Z7506,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2587,Z3577⟩,⟨⟨Z887,Z7022,Z887,Z887⟩,⟨(R u100 Z1860 100),(R (R Z7620 u21 21) u85 85),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2827 u56 56),Z3824⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4883 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z7314,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨Z2325,(R (R Z7780 u44 44) u108 108),Z2325,Z2325⟩,Z3198⟩,⟨⟨Z608,(R (R Z6735 u21 21) u85 85),Z608,Z608⟩,⟨(R u91 Z1422 91),(R (R Z7427 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2465,Z3352⟩,⟨⟨Z755,Z6928,Z755,Z755⟩,⟨Z1615,(R (R Z7551 u44 44) u108 108),Z1615,Z1615⟩,Z2630,Z3642⟩,⟨⟨Z929,(R (R Z7075 u44 44) u108 108),Z929,Z929⟩,⟨(R u37 Z1961 37),Z7648,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2932 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R (R Z7104 u21 21) u85 85),Z999,Z999⟩,⟨(R u121 Z2096 121),Z7695,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z489 74),Z5165,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1197 u85 85),Z7344,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2368,(R (R Z7823 u44 44) u108 108),Z2368,Z2368⟩,Z3257⟩,⟨⟨Z680,(R (R Z6812 u21 21) u85 85),Z680,Z680⟩,⟨Z1501,Z7466,Z1501,Z1501⟩,(R u121 Z2523 121),Z3441⟩,⟨⟨Z784,(R (R Z6963 u21 21) u85 85),Z784,Z784⟩,⟨Z1654,(R (R Z7589 u21 21) u85 85),Z1654,Z1654⟩,(R u100 Z2687 100),Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4796 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1026,Z7147,Z1026,Z1026⟩,⟨(R u74 Z2163 74),Z7725,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u74 Z511 74),(R (R Z5538 u56 56) u120 120),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R Z1330 u10 10) u25 25),Z7376,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2407,Z7848,Z2407,Z2407⟩,Z3283⟩,⟨⟨(R u74 Z708 74),(R (R Z6864 u44 44) u108 108),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u86 Z1537 86),(R (R Z7490 u21 21) u85 85),(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2571,Z3539⟩,⟨⟨(R Z824 u72 72),Z6996,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u100 Z1799 100),(R (R Z7608 u21 21) u85 85),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3789⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R (R Z4850 u8 8) u72 72),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u86 Z1132 86),Z7296,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u37 Z2285 37),Z7761,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3160⟩,⟨⟨Z570,(R (R Z5853 u56 56) u120 120),Z570,Z570⟩,⟨(R u91 Z1390 91),(R (R Z7398 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2438,(R Z3312 u120 120)⟩,⟨⟨Z729,Z6897,Z729,Z729⟩,⟨(R u91 Z1585 91),Z7525,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2593,Z3602⟩,⟨⟨(R (R Z909 u2 2) u22 22),Z7033,(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨(R u100 Z1867 100),(R (R Z7624 u21 21) u85 85),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2843,Z3835⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4888 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1154,(R (R Z7320 u21 21) u85 85),Z1154,Z1154⟩,⟨Z2339,Z7794,Z2339,Z2339⟩,Z3204⟩,⟨⟨(R Z639 u5 5),Z6771,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1426 91),Z7438,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2475,Z3373⟩,⟨⟨Z760,Z6935,Z760,Z760⟩,⟨Z1622,Z7562,Z1622,Z1622⟩,(R Z2642 u123 123),Z3651⟩,⟨⟨(R u27 Z941 27),Z7083,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1971 37),Z7656,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2942 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4770 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1003,Z7114,Z1003,Z1003⟩,⟨(R u121 Z2109 121),(R (R Z7705 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2998⟩,⟨⟨(R u74 Z497 74),(R (R Z5179 u56 56) u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1206,Z7349,Z1206,Z1206⟩,⟨(R Z2377 u102 102),(R (R Z7827 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3262 u123 123)⟩,⟨⟨Z687,(R (R Z6822 u44 44) u108 108),Z687,Z687⟩,⟨Z1510,(R (R Z7470 u44 44) u108 108),Z1510,Z1510⟩,(R Z2537 u97 97),Z3452⟩,⟨⟨(R Z798 u8 8),(R (R Z6967 u21 21) u85 85),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1658,(R (R Z7593 u21 21) u85 85),Z1658,Z1658⟩,(R u37 Z2703 37),Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,(R (R Z7154 u44 44) u108 108),Z1030,Z1030⟩,⟨Z2188,Z7737,Z2188,Z2188⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z531 27),(R (R Z5734 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u74 Z1349 74),(R (R Z7380 u44 44) u108 108),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2418,(R Z3290 u56 56)⟩,⟨⟨Z712,(R (R Z6868 u44 44) u108 108),Z712,Z712⟩,⟨(R u86 Z1544 86),(R (R Z7495 u21 21) u85 85),(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2578,Z3550⟩,⟨⟨(R Z828 u72 72),Z7011,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u100 Z1845 100),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u86 Z2786 86),Z3811⟩⟩,⟨⟨⟨Z247,(R (R Z4857 u8 8) u72 72),Z247,Z247⟩,⟨(R u86 Z1136 86),Z7301,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z2307 101),Z7768,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3178⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z5869 u56 56) u120 120),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1396 27),Z7410,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2445,Z3317⟩,⟨⟨Z742,Z6918,Z742,Z742⟩,⟨(R u91 Z1592 91),(R (R Z7539 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2606,Z3616⟩,⟨⟨(R u86 Z916 86),Z7057,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u37 Z1879 37),(R (R Z7629 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2853 u103 103) u120 120),Z3854⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1170 u21 21),(R (R Z7324 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2348,(R (R Z7801 u44 44) u108 108),Z2348,Z2348⟩,Z3208⟩,⟨⟨Z645,(R (R Z6786 u44 44) u108 108),Z645,Z645⟩,⟨(R u91 Z1430 91),Z7443,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2482 u108 108),Z3380⟩,⟨⟨Z766,Z6941,Z766,Z766⟩,⟨Z1640,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1640,Z1640⟩,Z2647,Z3668⟩,⟨⟨(R u91 Z967 91),Z7090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2011,(R (R Z7668 u44 44) u108 108),Z2011,Z2011⟩,(R u57 Z2949 57),(R (R Z4738 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25780 ok25780)
