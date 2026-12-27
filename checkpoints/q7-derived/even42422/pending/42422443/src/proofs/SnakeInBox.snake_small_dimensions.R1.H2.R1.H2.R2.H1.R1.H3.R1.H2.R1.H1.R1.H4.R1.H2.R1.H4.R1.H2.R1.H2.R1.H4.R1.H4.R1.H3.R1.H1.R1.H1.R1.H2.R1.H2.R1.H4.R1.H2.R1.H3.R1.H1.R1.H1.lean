import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s38419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 57349) (lf 57349)) (node (lf 34636831121423) (lf 8855139800492854706200) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126004373065261234) (lf 1071977665580089436) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 119861130412190) (lf 8781641085360360095824) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517413499013) (lf 9297996775047603634216) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356260913) (lf 6936642381429482881036) (lf 35738356260913) (lf 35738356260913)) (lf 13503521126143398363182)) (node (node (lf 86321931657363) (lf 12886040640) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 882803942651101196) (lf 3288719399) (lf 3288719399)) (node (lf 1679499) (lf 103363622961166) (lf 1679499) (lf 1679499)) (lf 2089207)) (node (node (lf 10404368998033204142098) (lf 116558702215196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 936836691409895456) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482325) (lf 114359544709146) (lf 16443482325) (lf 16443482325)) (lf 3318163))) (node (node (node (lf 1138823) (lf 3277117) (lf 1138823) (lf 1138823)) (node (lf 10671579279) (lf 837764099160358940) (lf 10671579279) (lf 10671579279)) (node (lf 11658900734477227950108) (lf 5682263782215928414216) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 6778806341)) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 1026919682630516788) (lf 11745419427) (lf 11745419427)) (node (lf 12953559225) (lf 8117288045344570212364) (lf 12953559225) (lf 12953559225)) (lf 1657386792661942320)) (node (node (lf 7822230220957683957892) (lf 1597560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131404458762415) (lf 9529876494) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 8117261028144852451348) (lf 14832738445) (lf 14832738445)) (lf 17114816747)) (node (node (lf 51129505521691) (lf 95668786282536) (lf 51129505521691) (lf 51129505521691)) (node (lf 93696104730989123072213014) (lf 1071955128611618852) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 8117414157129253093408) (lf 14430150857) (lf 14430150857)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910173) (lf 963856090218020892) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 6493974564656153624584) (lf 103915996946589) (lf 103915996946589)) (lf 16040911075)) (node (node (lf 1216014783430770703) (lf 3506553) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318121824421) (lf 954865383637680186) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042054213) (lf 130851279847436) (lf 55531042054213) (lf 55531042054213)) (lf 2007267)) (node (node (lf 18143619768341) (lf 954870333855924252) (lf 18143619768341) (lf 18143619768341)) (node (lf 1369155862660497448) (lf 12013699092) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 62128917192777) (lf 8781496937186935144468) (lf 62128917192777) (lf 62128917192777)) (lf 16980549821)) (node (node (lf 51131384569869) (lf 16912842876) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515577) (lf 16577429564) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 114360215797796) (lf 14832853203) (lf 14832853203)) (lf 3244315))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 15235063971) (lf 864785697729937448) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 8781496930589865377800) (lf 8523341883) (lf 8523341883)) (lf 131956697792680)) (node (node (lf 14161240211) (lf 10201096216) (lf 14161240211) (lf 14161240211)) (node (lf 6789194545579406164104) (lf 936847137911209992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 8117261024846317568014) (lf 114912455598217) (lf 114912455598217)) (lf 8121131061)) (node (node (lf 101715631349909) (lf 138551552344184) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080969475564880040) (lf 16577151002) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916691) (lf 7231862351899992031258) (lf 14295916691) (lf 14295916691)) (lf 17114718399)) (node (node (lf 121508719763613) (lf 12483231802) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416524441) (lf 16577593424) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 8781641067768174051376) (lf 68725718556701) (lf 68725718556701)) (lf 3326245)))) (node (node (node (node (lf 155655) (lf 3473717) (lf 155655) (lf 155655)) (node (lf 88521357615255) (lf 6862900449926877265948) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 8117197971152999383048) (lf 1548349) (lf 1548349)) (lf 1144034166482518174)) (node (node (lf 92919001325703) (lf 3408231) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113757855906) (lf 9371810772940340330536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779568160) (lf 5903651734897633214476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 131407411994799)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (node (lf 61026184060967) (lf 9396215820) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695883) (lf 8781532962685419290638) (lf 1695883) (lf 1695883)) (lf 1693419988264583224)) (node (node (lf 87421711769747) (lf 138548935098396) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 846775147242684452) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416725) (lf 8781587012478017601562) (lf 16443416725) (lf 16443416725)) (lf 3178761))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 7010483411371519295630) (lf 94568469954588) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187741) (lf 7674512142180183867400) (lf 106115557187741) (lf 106115557187741)) (lf 13134604253569890156580)) (node (node (lf 147336437276676) (lf 3359091) (lf 147336437276676) (lf 147336437276676)) (node (lf 15503515783) (lf 1080969475228827712) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 96766418878476) (lf 106115288670369) (lf 106115288670369)) (lf 16175194321)) (node (node (lf 2080563219) (lf 17047249022) (lf 2080563219) (lf 2080563219)) (node (lf 855780697969049742) (lf 936826793187762190) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465167) (lf 87970862596116) (lf 5436465167) (lf 5436465167)) (lf 9372081034554964132026)) (node (node (lf 33537051025421) (lf 138549740404776) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 11812134960) (lf 1515671) (lf 1515671)) (node (lf 14363033800) (lf 114359947362336) (lf 14363033800) (lf 14363033800)) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 88521290514584) (lf 1035913684256079900) (lf 88521290514584) (lf 88521290514584)) (node (lf 7084401006900703232156) (lf 7674566185375712411656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15504023753)) (node (node (lf 927828394254614662) (lf 3375485) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879653543) (lf 806222407751811080) (lf 11879653543) (lf 11879653543)) (node (lf 11953940565910645915652) (lf 6051198666989325418510) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023651)) (node (node (lf 31338296188949) (lf 85771236081692) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783085) (lf 1112503467102568468) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513271053890756686) (lf 120956211920916) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2089087)) (node (node (lf 121506840682651) (lf 131953073193006) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 13153894451) (lf 8120639541) (lf 8120639541)) (node (lf 2056411) (lf 8781587017975575740452) (lf 2056411) (lf 2056411)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3440987) (lf 2617368583) (lf 2617368583)) (node (lf 10773132748219717271556) (lf 7084333443002902364200) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575611) (lf 114358336749576) (lf 12953575611) (lf 12953575611)) (lf 8389533797)) (node (node (lf 46730922074131) (lf 13087506460) (lf 46730922074131) (lf 46730922074131)) (node (lf 19998916642) (lf 1071955126732570632) (lf 19998916642) (lf 19998916642)) (node (lf 1712329) (lf 8117288046444081840142) (lf 1712329) (lf 1712329)) (lf 7852564565)) (node (node (lf 12416393365) (lf 95667712540696) (lf 12416393365) (lf 12416393365)) (node (lf 483379) (lf 1071955127940530202) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 8781388854094412939290) (lf 46734814781461) (lf 46734814781461)) (lf 16980517057)) (node (node (lf 121508719730829) (lf 14227865684) (lf 121508719730829) (lf 121508719730829)) (node (lf 34638710399003) (lf 16577691740) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839492374438441811996) (lf 120958896275516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 88521357582479) (lf 6641584557038233780252) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504349) (lf 5903597689503081414664) (lf 33539064504349) (lf 33539064504349)) (lf 193520556703776)) (node (node (lf 900803497552822404) (lf 3195245) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8412526040113757855876) (lf 9372080988917983051816) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421873) (lf 7674539165976971395084) (lf 106115691421873) (lf 106115691421873)) (lf 9372026984762365821102)) (node (node (lf 99516071190661) (lf 1138784) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468967) (lf 1112510063635562508) (lf 7449468967) (lf 7449468967)) (node (lf 1794187) (lf 8117504219226196017166) (lf 1794187) (lf 1794187)) (lf 8389615707)) (node (node (lf 8043492070650799079562) (lf 95668115193886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002857885867424759972) (lf 12013830180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 8117306070738196004896) (lf 134704470204565) (lf 134704470204565)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 53328528793625) (lf 8855220867485170778140) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 6493947543058389352456) (lf 139100906021037) (lf 139100906021037)) (lf 16443547845)) (node (node (lf 918828891447050372) (lf 3506547) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26940786663433) (lf 1080989266438127716) (lf 26940786663433) (lf 26940786663433)) (node (lf 7121298999747529801888) (lf 103363488743436) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1974449)) (node (node (lf 10268893319) (lf 878294296783290396) (lf 10268893319) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 990869989521514510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 90169885884436) (lf 14027448463) (lf 14027448463)) (lf 8389566557)) (node (node (lf 33537319477269) (lf 12886310976) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466519) (lf 990890336124108848) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 7231916400593078714404) (lf 1794139) (lf 1794139)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (node (lf 105563922071704) (lf 1144000075715772444) (lf 105563922071704) (lf 105563922071704)) (node (lf 9298023808193998979228) (lf 8117306057544056471560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16175112361)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 11879653541) (lf 1112479277041090568) (lf 11879653541) (lf 11879653541)) (node (lf 8412634141899923931268) (lf 7674512145478718750734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859795)) (node (node (lf 10330428900450345582600) (lf 138550008840259) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607919) (lf 806241100657721370) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360118984) (lf 8781641052375011262484) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1720444884563640382)) (node (node (lf 103914386186381) (lf 12080382004) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825541145) (lf 936856486645727300) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 107763951239216) (lf 1810525) (lf 1810525)) (lf 3211553))) (node (node (node (lf 10134610055) (lf 3244381) (lf 10134610055) (lf 10134610055)) (node (lf 95119098552483) (lf 810740298346299432) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325103) (lf 8781587002582412951560) (lf 12819325103) (lf 12819325103)) (lf 24428642404)) (node (node (lf 29138736029701) (lf 13087604776) (lf 29138736029701) (lf 29138736029701)) (node (lf 103915728511117) (lf 720652909616037900) (lf 103915728511117) (lf 103915728511117)) (node (lf 647235) (lf 90169483231246) (lf 647235) (lf 647235)) (lf 16980549813)) (node (node (lf 12416393353) (lf 86871887822876) (lf 12416393353) (lf 12416393353)) (node (lf 1532083) (lf 882803943993278496) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879316) (lf 8117360110635189665818) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139654890127552)) (node (node (lf 8117414157133615939724) (lf 16912449632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341787) (lf 16577839214) (lf 4228341787) (lf 4228341787)) (node (lf 1135028616763703500) (lf 120959433146436) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 12819112095) (lf 756690507358601244) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311925) (lf 78074452492296) (lf 68723839311925) (lf 68723839311925)) (lf 15369789603)) (node (node (lf 900812294652502148) (lf 3342701) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11342766243) (lf 954858790057574446) (lf 11342766243) (lf 11342766243)) (node (lf 12953575601) (lf 6936696424625011425292) (lf 12953575601) (lf 12953575601)) (lf 7584211025)) (node (node (lf 6641530511650192507012) (lf 15436636262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61027123585039) (lf 806229005224329230) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832771277) (lf 6051225691885624573972) (lf 14832771277) (lf 14832771277)) (lf 17114833147)) (node (node (lf 1286173) (lf 131951999451166) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 1112503468176310308) (lf 516153) (lf 516153)) (node (lf 1540295949585891350) (lf 8117360113933724549152) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 10625612834976808796184) (lf 837755300651417628) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472885) (lf 7674539163777948139528) (lf 139101174472885) (lf 139101174472885)) (lf 1099004218327990436)) (node (node (lf 25840603750407) (lf 3408249) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339370061833) (lf 7084387489496965791790) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 7674728317161321299980) (lf 1614019) (lf 1614019)) (lf 958547)) (node (node (lf 10671546503) (lf 878297595318222876) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688745) (lf 806241100255068180) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 16980599005)) (node (node (lf 51131384602653) (lf 15302230116) (lf 51131384602653) (lf 51131384602653)) (node (lf 1368215) (lf 1112496872717058108) (lf 1368215) (lf 1368215)) (node (lf 6107586587) (lf 7231970443788607258660) (lf 6107586587) (lf 6107586587)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (node (lf 6644080675) (lf 86869472444446) (lf 6644080675) (lf 6644080675)) (node (lf 4362592287) (lf 8117360100739585015816) (lf 4362592287) (lf 4362592287)) (lf 131956832239784)) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 101716705222793) (lf 9127223304) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 6936669404126758780942) (lf 44535120437257) (lf 44535120437257)) (lf 2007157)) (node (node (lf 88520954929289) (lf 1080969471201927232) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 1112496870435356698) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 7674566195271317061658) (lf 5839167571) (lf 5839167571)) (lf 17114718399)) (node (node (lf 103914654638229) (lf 116560715481146) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416622761) (lf 1071964475467087940) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 120958090969136) (lf 68725718605853) (lf 68725718605853)) (lf 3178789))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (node (lf 99517413531813) (lf 7084387486198430908456) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 7674485122781442850828) (lf 17114325167) (lf 17114325167)) (lf 62129856897071)) (node (node (lf 83418980840616371656237074) (lf 13087703092) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103365905588364) (lf 1112479277309526028) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695949) (lf 96766553096206) (lf 1695949) (lf 1695949)) (lf 991351)) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 10738393120) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 8781496940485470027802) (lf 121510330785989) (lf 121510330785989)) (lf 3195139)) (node (node (lf 18144022454295) (lf 17046683768) (lf 18144022454295) (lf 18144022454295)) (node (lf 138001528627387) (lf 1112510068198965328) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298154428528259072156) (lf 8781641078763290329156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 17044242358287) (lf 7379409281792660979736) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 5903588682303826657288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139652608213150)) (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 9371783751342576058408) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010417) (lf 81373255860236) (lf 35738222010417) (lf 35738222010417)) (lf 13503584177088541343790)) (node (node (lf 99516071190675) (lf 12885450816) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 1112496869495832588) (lf 4228259887) (lf 4228259887)) (node (lf 1695939) (lf 8781496933888400261134) (lf 1695939) (lf 1695939)) (lf 2023655)) (node (node (lf 10404369013426501156891) (lf 10469769244) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916265447573) (lf 1112503467907874848) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 120956614574106) (lf 14832803989) (lf 14832803989)) (lf 3326211))) (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 954857689472204828) (lf 12819095707) (lf 12819095707)) (node (lf 11658900736126696718364) (lf 6493920521460625080328) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 6778806309)) (node (node (lf 147336437276676) (lf 3342703) (lf 147336437276676) (lf 147336437276676)) (node (lf 15503515811) (lf 1080962878159061044) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 8781370831999322030092) (lf 106115557105825) (lf 106115557105825)) (lf 1974511)) (node (node (lf 7822230220957885309060) (lf 16912572540) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221903) (lf 12013649934) (lf 131403519221903) (lf 131403519221903)) (node (lf 990906280989720716) (lf 6493974571253223391252) (lf 990906280989720716) (lf 990906280989720716)) (lf 17114816699)) (node (node (lf 15944730714125) (lf 102265856147496) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515699) (lf 882803945067020336) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 8781496943784004911136) (lf 14430150809) (lf 14430150809)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3424585) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910169) (lf 1080949679992864796) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971885) (lf 6936696422425988169736) (lf 139100905971885) (lf 139100905971885)) (lf 16040911015)) (node (node (lf 9961593105864873598982) (lf 3539321) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 92919941079177) (lf 102262635233338) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910847266882) (lf 8117504218126684389388) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 2007251)) (node (node (lf 13745439023113) (lf 1026927927893983260) (lf 13745439023113) (lf 13745439023113)) (node (lf 1369155863667154990) (lf 9933086740) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12396716473473078771784) (lf 107762072190996) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980353213)) (node (node (lf 88521223397525) (lf 17047060606) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543157) (lf 990895284127760444) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 120957285662756) (lf 16846135515) (lf 16846135515)) (lf 3277083))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 1017911383462019235) (lf 1144008874627416104) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 107761266884616) (lf 4228243487) (lf 4228243487)) (lf 16040943843)) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959808035) (lf 1112503466297262088) (lf 3959808035) (lf 3959808035)) (node (lf 1646789) (lf 8781343811501069385742) (lf 1646789) (lf 1646789)) (lf 8389566565)) (node (node (lf 10805780629) (lf 85772107743256) (lf 10805780629) (lf 10805780629)) (node (lf 1080969475564863656) (lf 936847139119169562) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 90170288537626) (lf 14430134419) (lf 14430134419)) (lf 17114833137)) (node (node (lf 103914386137229) (lf 138550948364346) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845361676440) (lf 14764703795) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12839366271999406669852) (lf 107764756545596) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3375401)))) (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 88521357615247) (lf 711654511084814364) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 8781280757807751200776) (lf 35738222026805) (lf 35738222026805)) (lf 53332555735073)) (node (node (lf 110511187370119) (lf 3424615) (lf 110511187370119) (lf 110511187370119)) (node (lf 8412490009117514285188) (lf 92367030583336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779502624) (lf 6493947545257412608012) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 14228217940) (lf 86321931657349) (lf 86321931657349)) (node (lf 61027123601455) (lf 16577036300) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794243) (lf 114358739402766) (lf 1794243) (lf 1794243)) (lf 206716307161144)) (node (node (lf 102815008792731) (lf 139648446742556) (lf 102815008792731) (lf 102815008792731)) (node (lf 134702859460757) (lf 882803944261713956) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 7231862355198526914592) (lf 134705007206597) (lf 134705007206597)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 1135001674567352348) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 8117233999950018412552) (lf 139101174472891) (lf 139101174472891)) (lf 15369789637)) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486285992611741450374) (lf 116559776055380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953526449) (lf 7674638245168773726220) (lf 12953526449) (lf 12953526449)) (lf 16175194289)) (node (node (lf 5838725143) (lf 878287699444989976) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176731410598) (lf 936847138313863182) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731087) (lf 7674566191972782178324) (lf 7449731087) (lf 7449731087)) (lf 2072701)) (node (node (lf 51129237069837) (lf 11678351406) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023609) (lf 16577331248) (lf 2023609) (lf 2023609)) (node (lf 14363033752) (lf 120957017227296) (lf 14363033752) (lf 14363033752)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (node (lf 864779649745649816) (lf 1080949680529866780) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697964) (lf 8117288043145546956808) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15504023721)) (node (node (lf 927837190347636870) (lf 3391869) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11342766217) (lf 806225706286743560) (lf 11342766217) (lf 11342766217)) (node (lf 125908377247941) (lf 6936642382528994508814) (lf 125908377247941) (lf 125908377247941)) (lf 2056419)) (node (node (lf 10330320810210796666888) (lf 107212853674012) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849709) (lf 990890334245060628) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890756680) (lf 130851816718356) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 14093884496544902529086)) (node (node (lf 86322065875085) (lf 11677925422) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543145) (lf 13154803780) (lf 4362543145) (lf 4362543145)) (node (lf 1794203) (lf 8781641061171104284708) (lf 1794203) (lf 1794203)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 9297942731852075089960) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575599) (lf 120955406614536) (lf 12953575599) (lf 12953575599)) (lf 200119438671972)) (node (node (lf 46732801122323) (lf 10604339230) (lf 46732801122323) (lf 46732801122323)) (node (lf 163831125229602) (lf 806222408020246540) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027399305) (lf 6493992582353198022670) (lf 14027399305) (lf 14027399305)) (lf 7852433461)) (node (node (lf 101715631349897) (lf 98966247473176) (lf 101715631349897) (lf 101715631349897)) (node (lf 417827) (lf 806234503990509600) (lf 417827) (lf 417827)) (node (lf 51132995510293) (lf 6936768489915630878746) (lf 51132995510293) (lf 51132995510293)) (lf 17047716080)) (node (node (lf 6936696433977169445004) (lf 138552693194836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124059) (lf 15972810803) (lf 4094124059) (lf 4094124059)) (node (lf 139103053717709) (lf 130854501072956) (lf 139103053717709) (lf 139103053717709)) (lf 3506473)))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 10805829783) (lf 6862945485923151052828) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 6051171642093026263048) (lf 68723570860085) (lf 68723570860085)) (lf 6913040483)) (node (node (lf 900812293645844612) (lf 3244397) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154452519) (lf 810743601981456430) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 8117261023746805940236) (lf 106115691421857) (lf 106115691421857)) (lf 9372026984762097385646)) (node (node (lf 117108257235077) (lf 786499) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243471) (lf 1071955127001006092) (lf 4228243471) (lf 4228243471)) (node (lf 1925259) (lf 8781587005880947834894) (lf 1925259) (lf 1925259)) (lf 8389615675)) (node (node (lf 8043618172539944263818) (lf 98966650126366) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9002857885867424759956) (lf 11006828580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 8781388857392947822624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 9297942725255005323292) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 6936669400828223897608) (lf 139100906021021) (lf 139100906021021)) (lf 16443547813)) (node (node (lf 918828892453707914) (lf 3539315) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339370061861) (lf 126455380901990) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 8117414146134136815628) (lf 565315) (lf 565315)) (lf 16174948529)) (node (node (lf 14429659287) (lf 94568469520412) (lf 14429659287) (lf 14429659287)) (node (lf 1071961176664227982) (lf 1071955127135223822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958095) (lf 7674584206371291693076) (lf 1958095) (lf 1958095)) (lf 8389566525)) (node (node (lf 51129505521685) (lf 13423181896) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564839) (lf 990888683031461936) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 96768029491236) (lf 6241869907) (lf 6241869907)) (lf 3293461))) (node (node (node (lf 10000375941) (lf 3211601) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 6641584558137745408030) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8781388844198808289288) (lf 1564735) (lf 1564735)) (lf 15369576617)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 101716168319113) (lf 806241099449761800) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 8117234003248553295886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1859763)) (node (node (lf 88520954929301) (lf 1080959575597277230) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 846775146571595802) (lf 106114751766697) (lf 106114751766697)) (node (lf 131955422773452) (lf 6493974574551758274586) (lf 131955422773452) (lf 131955422773452)) (lf 17114816751)) (node (node (lf 121506572230797) (lf 131953475846196) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639529) (lf 936856482619195460) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 7674728336952530599984) (lf 53332555817045) (lf 53332555817045)) (lf 3244321))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 99517145063587) (lf 810740299956912168) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325087) (lf 8781641045777941495816) (lf 12819325087) (lf 12819325087)) (lf 200119438671972)) (node (node (lf 46732801155093) (lf 1409163) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915460010125) (lf 720652914179440652) (lf 103915460010125) (lf 103915460010125)) (node (lf 745551) (lf 7674584203072756809742) (lf 745551) (lf 745551)) (lf 16443547861)) (node (node (lf 6789122479188201341064) (lf 92369446043676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466531) (lf 1112496870838009888) (lf 1466531) (lf 1466531)) (node (lf 14832804051) (lf 7231970438291049119770) (lf 14832804051) (lf 14832804051)) (lf 17047617728)) (node (node (lf 8117414155484147122316) (lf 16107110512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8254873627) (lf 990906273405468723) (lf 8254873627) (lf 8254873627)) (node (lf 995415378645057692) (lf 130855037943876) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 9297915703657241051164) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 7674485120582419595272) (lf 68723570810909) (lf 68723570810909)) (lf 15504007331)) (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 11745435815) (lf 1026916384095633454) (lf 11745435815) (lf 11745435815)) (node (lf 12953575585) (lf 7231844329804901122060) (lf 12953575585) (lf 12953575585)) (lf 7584210993)) (node (node (lf 7822122132367603810436) (lf 16107724912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524477583) (lf 1112473779885522958) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432077) (lf 6936669407425293664276) (lf 14027432077) (lf 14027432077)) (lf 16980599019)) (node (node (lf 18143888236565) (lf 10604183582) (lf 18143888236565) (lf 18143888236565)) (node (lf 466967) (lf 990882084149420068) (lf 466967) (lf 466967)) (node (lf 1761491) (lf 8781442900588476366880) (lf 1761491) (lf 1761491)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 10625756950164884652056) (lf 8855301932278463594524) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 8117261021547782684680) (lf 106115557073053) (lf 106115557073053)) (lf 1892455)) (node (node (lf 1215997190170861574) (lf 3424633) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 10920724719606218145828) (lf 8855301942174068244526) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728707) (lf 8781532961585907662860) (lf 1728707) (lf 1728707)) (lf 111830139851395718072385586)) (node (node (lf 14429708439) (lf 878300893853155356) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 846775146168942612) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 7231970434992514236436) (lf 53331750412361) (lf 53331750412361)) (lf 16980598973)) (node (node (lf 33537050976269) (lf 15436447846) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023591) (lf 12616958003) (lf 2023591) (lf 2023591)) (node (lf 8255135771) (lf 103365099356196) (lf 8255135771) (lf 8255135771)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3162451) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 783720904437121064) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 8781442887394336833544) (lf 8523358271) (lf 8523358271)) (lf 1080990369708572840)) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 12416589993) (lf 12013600776) (lf 12416589993) (lf 12416589993)) (node (lf 180324806459400) (lf 7231817309306648477710) (lf 180324806459400) (lf 180324806459400)) (lf 8389599349)) (node (node (lf 10805780631) (lf 1026930679290298440) (lf 10805780631) (lf 10805780631)) (node (lf 8855301943827497320616) (lf 10335182874) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107603027) (lf 8117288053041151606810) (lf 6107603027) (lf 6107603027)) (lf 2089151)) (node (node (lf 121506840682645) (lf 12483035194) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622745) (lf 13959299123) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 130853695766576) (lf 68725987057749) (lf 68725987057749)) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119098552453) (lf 7822257249148155150376) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325151) (lf 8781289767206029213708) (lf 17114325151) (lf 17114325151)) (lf 69826572574767)) (node (node (lf 83418980840614172431630340) (lf 12483387450) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103365704188044) (lf 806241099718197260) (lf 103365704188044) (lf 103365704188044)) (node (lf 1679555) (lf 7674638246268285353998) (lf 1679555) (lf 1679555)) (lf 1040503)) (node (node (lf 50031738740763) (lf 102265050841116) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593337380) (lf 16577200160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785941) (lf 107762474844186) (lf 121510330785941) (lf 121510330785941)) (lf 3227907)) (node (node (lf 18144022454287) (lf 774704908015468568) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 1071971072536854608) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616360984732) (lf 120960238452816) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 34636696870927) (lf 8855220865286147522584) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126003273486450842) (lf 76974940848136) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 139652608147614)) (node (node (lf 9740205152083657170950) (lf 3391845) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125906229436549) (lf 864783495485456424) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738221944865) (lf 7674512144379207122956) (lf 35738221944865) (lf 35738221944865)) (lf 132507192090799)) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719375) (lf 9395658764) (lf 3288719375) (lf 3288719375)) (node (lf 1794255) (lf 107761669537806) (lf 1794255) (lf 1794255)) (lf 2023639)) (node (node (lf 10404369013426366930962) (lf 131951865233436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 101716973625493) (lf 1112510064977739808) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 130852219371546) (lf 16443416773) (lf 16443416773)) (lf 3547567))) (node (node (node (lf 1335431) (lf 3326269) (lf 1335431) (lf 1335431)) (node (lf 10671546511) (lf 94568469757980) (lf 10671546511) (lf 10671546511)) (node (lf 106115557187765) (lf 6936642379230459625480) (lf 106115557187765) (lf 106115557187765)) (lf 7852564549)) (node (node (lf 17985282052) (lf 3457393) (lf 17985282052) (lf 17985282052)) (node (lf 11745419399) (lf 1135006073687605300) (lf 11745419399) (lf 11745419399)) (node (lf 12953559217) (lf 90169349013516) (lf 12953559217) (lf 12953559217)) (lf 16175194321)) (node (node (lf 2080579607) (lf 16913031292) (lf 2080579607) (lf 2080579607)) (node (lf 131403384938639) (lf 9530433550) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 6936696429023057936404) (lf 1695823) (lf 1695823)) (lf 16846250171)) (node (node (lf 33537051025429) (lf 11275075624) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 11811577904) (lf 1564857) (lf 1564857)) (node (lf 14430052505) (lf 107762877497376) (lf 14430052505) (lf 14430052505)) (lf 3260687))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893785) (lf 85769960816668) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971869) (lf 7231844327605877866504) (lf 139100905971869) (lf 139100905971869)) (lf 1108016365720846502)) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (node (lf 11342766245) (lf 1080980466318442580) (lf 11342766245) (lf 11342766245)) (node (lf 11953868501719538221060) (lf 8781587004781436207116) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2007219)) (node (node (lf 18143619768329) (lf 1035935127148740636) (lf 18143619768329) (lf 18143619768329)) (node (lf 1369155863667154984) (lf 16577101844) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1513262256791076936) (lf 7674728321559367811092) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 139104664395965)) (node (node (lf 88521223397517) (lf 98967723868206) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 1112510066856788028) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 130852890460196) (lf 14832853147) (lf 14832853147)) (lf 3293467))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 6641611585233067819048) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 7674728314962298044424) (lf 8523341871) (lf 8523341871)) (lf 16846282987)) (node (node (lf 1220629) (lf 10470121500) (lf 1220629) (lf 1220629)) (node (lf 19998818338) (lf 990890333439754248) (lf 19998818338) (lf 19998818338)) (node (lf 13490495625) (lf 87970459942926) (lf 13490495625) (lf 13490495625)) (lf 8389566549)) (node (node (lf 101715094446217) (lf 92369177608216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466419) (lf 1112503467505221658) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 7674584209669826576410) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833089)) (node (node (lf 121506572181645) (lf 131954281152576) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 14765416540) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 8781532987974186729532) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3408169)))) (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 105014166282395) (lf 774711505353768988) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 5460875831733246869512) (lf 35738222026781) (lf 35738222026781)) (lf 193520556802128)) (node (node (lf 92919001325701) (lf 3457383) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412526037914533249156) (lf 1134999473396580392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238511067168) (lf 6936669403027247153164) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9372026984762366017742)) (node (node (lf 99516339658901) (lf 14228676692) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026184060943) (lf 1112503466565697548) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 120955809267726) (lf 1925315) (lf 1925315)) (lf 2056315)) (node (node (lf 102814874558611) (lf 92369580261406) (lf 102814874558611) (lf 102814874558611)) (node (lf 134702322458773) (lf 1112496871106445348) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 90170691190816) (lf 121510330671253) (lf 121510330671253)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 7084333436405832597532) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 8781316786604770230280) (lf 103916399665325) (lf 103916399665325)) (lf 15369789605)) (node (node (lf 774704907278172292) (lf 3424627) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1384489) (lf 1135023665873649748) (lf 1384489) (lf 1384489)) (node (lf 12953526433) (lf 8117360102938608271372) (lf 12953526433) (lf 12953526433)) (lf 132507191877809)) (node (node (lf 10268893331) (lf 1080947480969371672) (lf 10268893331) (lf 10268893331)) (node (lf 1071953480082833550) (lf 936826795805245454) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712335) (lf 8117288049742616723476) (lf 1712335) (lf 1712335)) (lf 8389615709)) (node (node (lf 51131384569883) (lf 12081004596) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564851) (lf 1112503468981616688) (lf 1564851) (lf 1564851)) (node (lf 14362935448) (lf 130852622024736) (lf 14362935448) (lf 14362935448)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 105563922088092) (lf 9372026939125384740892) (lf 105563922088092) (lf 105563922088092)) (node (lf 9298023808194401697948) (lf 90169080578056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16175128745)) (node (node (lf 927837191354310794) (lf 3416479) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101716705222821) (lf 806229004821676040) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 7231790287708884205582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2056403)) (node (node (lf 10330428900450345598996) (lf 1134999473396146216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783081) (lf 1071955127537877012) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080978823360118984) (lf 8117504222524730900500) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1720444884832141374)) (node (node (lf 103914386186389) (lf 102266661453876) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543129) (lf 13154312260) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 103365904662576) (lf 14698569883) (lf 14698569883)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3178845) (lf 10134560903) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 6862999535715749363752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575583) (lf 130851011411976) (lf 12953575583) (lf 12953575583)) (lf 24428544100)) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915728511141) (lf 806225706555179020) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399305) (lf 6936714440123032567822) (lf 14027399305) (lf 14027399305)) (lf 16980549861)) (node (node (lf 10805780617) (lf 102264782405656) (lf 10805780617) (lf 10805780617)) (node (lf 417811) (lf 1112479278651703328) (lf 417811) (lf 417811)) (node (lf 64327672045589) (lf 96767358402586) (lf 64327672045589) (lf 64327672045589)) (lf 139654890127552)) (node (node (lf 8117288054694580748428) (lf 16107044960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8254890043) (lf 15973376110) (lf 8254890043) (lf 8254890043)) (node (lf 139103053717661) (lf 8781641074365243818044) (lf 139103053717661) (lf 139103053717661)) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105014166282383) (lf 7084306414808068325404) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 6936615357632695353352) (lf 68723570860061) (lf 68723570860061)) (lf 6778806307)) (node (node (lf 7379454317793297612932) (lf 3260781) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6912548903) (lf 837765199745728558) (lf 6912548903) (lf 6912548903)) (node (lf 12953575613) (lf 8781343810401557757964) (lf 12953575613) (lf 12953575613)) (lf 9372022478413690945710)) (node (node (lf 117110136316053) (lf 1597536) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468943) (lf 1112519959240359948) (lf 7449468943) (lf 7449468943)) (node (lf 8634058124478226382986) (lf 8781641049076476379150) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8523833435)) (node (node (lf 8043618171440365453450) (lf 102265185058846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9002839869819446395028) (lf 16577232932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 96767761055776) (lf 1761367) (lf 1761367)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 53330676293661) (lf 6862999529118679597084) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138605) (lf 7231817306008113594376) (lf 106115557138605) (lf 106115557138605)) (lf 15369543845)) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26940786647049) (lf 131952939040880) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 8781496932788888633356) (lf 680003) (lf 680003)) (lf 16174948529)) (node (node (lf 10671546515) (lf 107213927710748) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 806229005626982420) (lf 1450033) (lf 1450033)) (node (lf 1695887) (lf 8781388850795878055956) (lf 1695887) (lf 1695887)) (lf 8389369917)) (node (node (lf 33537319477261) (lf 14228488276) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564823) (lf 1071955129416925232) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 7674638258362913259556) (lf 8255152219) (lf 8255152219)) (lf 3326229))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 7822176178857304195102) (lf 2617548835) (lf 2617548835)) (node (lf 4362592315) (lf 96766150443016) (lf 4362592315) (lf 4362592315)) (lf 16174882985)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 12416524453) (lf 846775145363636232) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 6051225688587089690638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1728691)) (node (node (lf 84122774184073) (lf 107214464286772) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833321) (lf 1112492472388780058) (lf 132503030833321) (lf 132503030833321)) (node (lf 131955422773448) (lf 6936696432321592819738) (lf 131955422773448) (lf 131955422773448)) (lf 2089211)) (node (node (lf 121508719730843) (lf 138550545711156) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639513) (lf 1112503470323793988) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 8117450194722365145136) (lf 68725987057755) (lf 68725987057755)) (lf 3277089))) (node (node (node (lf 747680011046158471) (lf 3293533) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 99517413499043) (lf 9297969753449839362088) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 6493893502061884063756) (lf 17114325179) (lf 17114325179)) (lf 1957999)) (node (node (lf 83417800140907063963435012) (lf 1597612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103365905588388) (lf 1112477078286237708) (lf 103365905588388) (lf 103365905588388)) (node (lf 745539) (lf 8117306060842591354894) (lf 745539) (lf 745539)) (lf 16443547829)) (node (node (lf 1269787) (lf 11544002588) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 10737836064) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 103364428267546) (lf 14295916741) (lf 14295916741)) (lf 16913400000)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 94905178124558541550665754) (lf 990906279244038224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703452) (lf 8117504248913009967172) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 783720903631814684) (lf 10671579287) (lf 10671579287)) (node (lf 11658630518499585720348) (lf 8117206978352254140424) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 8634112179769926238370)) (node (node (lf 1171595) (lf 3211631) (lf 1171595) (lf 1171595)) (node (lf 11342766215) (lf 1080959579624177710) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 87970325725196) (lf 106115557171377) (lf 106115557171377)) (lf 62129856716849)) (node (node (lf 7822230220957885309074) (lf 1138808) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403519221927) (lf 806234502782550030) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 84672327663636) (lf 14832738501) (lf 14832738501)) (lf 16980599003)) (node (node (lf 18143888236557) (lf 138549069316126) (lf 18143888236557) (lf 18143888236557)) (node (lf 516135) (lf 990890335318802468) (lf 516135) (lf 516135)) (node (lf 14430134423) (lf 7231970441589584003104) (lf 14430134423) (lf 14430134423)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 10625756967207516225564) (lf 954848890963263516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 8781343808202534502408) (lf 139101174472877) (lf 139101174472877)) (lf 13208400242012121219110)) (node (node (lf 1216014782356905990) (lf 3449251) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 10920724715757726105608) (lf 1080959575597514798) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1859779) (lf 114358605185036) (lf 1859779) (lf 1859779)) (lf 2023669)) (node (node (lf 7895918115861830975622) (lf 900827138327379996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446953) (lf 882803943187972116) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 103364025614356) (lf 62127843434569) (lf 62127843434569)) (lf 139105067049149)) (node (node (lf 51129237020685) (lf 16107536496) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023575) (lf 12617932860) (lf 2023575) (lf 2023575)) (node (lf 12765696388745191374874) (lf 107763145932836) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 811043) (lf 810742502201393192) (lf 811043) (lf 811043)) (node (lf 4228341807) (lf 103363220307976) (lf 4228341807) (lf 4228341807)) (lf 126459139653800)) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 11879653513) (lf 9127780360) (lf 11879653513) (lf 11879653513)) (node (lf 14027399365) (lf 84671925010446) (lf 14027399365) (lf 14027399365)) (lf 8121131109)) (node (node (lf 10268893321) (lf 125357412778084) (lf 10268893321) (lf 10268893321)) (node (lf 1080961229026328744) (lf 12013748250) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102157552558725185994768402) (lf 8781370839695903424538) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17114816751)) (node (node (lf 103914654638221) (lf 125356808634426) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 13960110160) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 8117504237917893689392) (lf 53332555767837) (lf 53332555767837)) (lf 3260709))) (node (node (node (lf 9740061028098481635332) (lf 3440993) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125905692598437) (lf 837761896110571560) (lf 125905692598437) (lf 125905692598437)) (node (lf 9371810785588751483038) (lf 5682263784414951669772) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 69826438291503)) (node (node (lf 83418980840616371454885892) (lf 12482797626) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846773498580074636) (lf 846775145632071692) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794253) (lf 8781442890692871716878) (lf 1794253) (lf 1794253)) (lf 974951)) (node (node (lf 50031738707987) (lf 105563585773596) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025198314593337364) (lf 936836688792412192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 7674728324857902694426) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 34636831121435) (lf 7379400274593406222360) (lf 34636831121435) (lf 34636831121435)) (node (lf 138001528610971) (lf 1112519963803762768) (lf 138001528610971) (lf 138001528610971)) (node (lf 17114521759) (lf 130855843250256) (lf 17114521759) (lf 17114521759)) (lf 3244337))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 548869) (lf 548869)) (node (lf 10551816850933027094542) (lf 900803494800850968) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1126004372998078618) (lf 7674476113383164837896) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 139652339712158)) (node (node (lf 9740205152083657170948) (lf 3359079) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6641602578041397330052) (lf 9298023796645367906344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568176) (lf 8117234002149041668108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203907735727)) (node (node (lf 99516339626131) (lf 13422911560) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 12013633548) (lf 7449485359) (lf 7449485359)) (node (lf 1925327) (lf 7674728318260832927758) (lf 1925327) (lf 1925327)) (lf 206716307161204)) (node (node (lf 10404369013426501148690) (lf 10469965852) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 134702591025317) (lf 806241101328810020) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295802005) (lf 8117504225823265783834) (lf 14295802005) (lf 14295802005)) (lf 3383707))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 12819095695) (lf 1080958479038808092) (lf 12819095695) (lf 12819095695)) (node (lf 106115557187757) (lf 81372987424776) (lf 106115557187757) (lf 106115557187757)) (lf 6778560549)) (node (node (lf 17985404941) (lf 3482023) (lf 17985404941) (lf 17985404941)) (node (lf 15503581351) (lf 1135009372222488634) (lf 15503581351) (lf 15503581351)) (node (lf 12953559201) (lf 7674584201973245181964) (lf 12953559201) (lf 12953559201)) (lf 16175194289)) (node (node (lf 5838675991) (lf 17046790270) (lf 5838675991) (lf 5838675991)) (node (lf 131404458745999) (lf 16577052686) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747535) (lf 7231844334202947633172) (lf 7449747535) (lf 7449747535)) (lf 16846119099)) (node (node (lf 51129237069845) (lf 131952670539816) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515687) (lf 12013928496) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 7674728328156437577760) (lf 14295834777) (lf 14295834777)) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745649816) (lf 1026906485001322524) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905906333) (lf 87970057289736) (lf 139100905906333) (lf 139100905906333)) (lf 16175128805)) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318121824393) (lf 806221308240166920) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940559313576148996) (lf 5682263785514463297550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056439)) (node (node (lf 18143619751945) (lf 1080949679992627228) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 936847138716516372) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513271052884099144) (lf 114359142055956) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1139548161054572732)) (node (node (lf 103914654638235) (lf 109962840309806) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 1071960077420576828) (lf 3825639449) (lf 3825639449)) (node (lf 1794259) (lf 8117504231320823922724) (lf 1794259) (lf 1794259)) (lf 3326235))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 55528894308389) (lf 6862972514117985091624) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341855) (lf 8117450172732132589576) (lf 8523341855) (lf 8523341855)) (lf 137454927306978)) (node (node (lf 29138736029715) (lf 10469531676) (lf 29138736029715) (lf 29138736029715)) (node (lf 19998916654) (lf 1112510063367127048) (lf 19998916654) (lf 19998916654)) (node (lf 13490495625) (lf 7674566188674247294990) (lf 13490495625) (lf 13490495625)) (lf 8389566517)) (node (node (lf 10268876937) (lf 11543969816) (lf 10268876937) (lf 10268876937)) (node (lf 434227) (lf 990890334647713818) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 8117306067439661121562) (lf 1744981) (lf 1744981)) (lf 17114734785)) (node (node (lf 121508719730837) (lf 138551351017536) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228358203) (lf 14764925020) (lf 4228358203) (lf 4228358203)) (node (lf 12839492372788973043740) (lf 114361826410556) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3424553)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 10805829787) (lf 6420223628153316507676) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311931) (lf 5682236760618164142088) (lf 68723839311931) (lf 68723839311931)) (lf 193520556802080)) (node (node (lf 756688309476966532) (lf 3178861) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526040113556504708) (lf 1144006672785539112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208974138999439392) (lf 84671790792716) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 14362894422) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154436111) (lf 990890333708189708) (lf 3154436111) (lf 3154436111)) (node (lf 1925339) (lf 130851414065166) (lf 1925339) (lf 1925339)) (lf 8523849851)) (node (node (lf 6862900449933387776138) (lf 11544018974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6936804533563976614036) (lf 11006271524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 7674584212968361459744) (lf 134705007206549) (lf 134705007206549)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 35736342749209) (lf 783712103512260636) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 6051225685288554807304) (lf 103916399599773) (lf 103916399599773)) (lf 125909316706469)) (node (node (lf 918820095354028164) (lf 3473779) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 22542605918217) (lf 138550008840288) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953460897) (lf 8781442889593360089100) (lf 12953460897) (lf 12953460897)) (lf 1974481)) (node (node (lf 10671562903) (lf 756690508633669660) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176731410574) (lf 1112503466699915278) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040730831) (lf 7231862348601457147924) (lf 16040730831) (lf 16040730831)) (lf 8389615677)) (node (node (lf 18143888187405) (lf 12483657786) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466535) (lf 990888681219186736) (lf 1466535) (lf 1466535)) (node (lf 14228717720) (lf 8117504229121800667168) (lf 14228717720) (lf 14228717720)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 105563922088088) (lf 1134992876326813724) (lf 105563922088088) (lf 105563922088088)) (node (lf 9298010295745849426076) (lf 7674584199774221926408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15503794345)) (node (node (lf 7600842271574514024582) (lf 3441021) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318121808009) (lf 806234502379896840) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 81373390077966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056371)) (node (node (lf 10330428900450345598984) (lf 95669055479854) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030849705) (lf 806234503587856410) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912791199944) (lf 8781587009179482718228) (lf 114912791199944) (lf 114912791199944)) (lf 1720444884832075838)) (node (node (lf 121506572230805) (lf 105565196386356) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120705081) (lf 16577495108) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 8781496952580097933360) (lf 16846119067) (lf 16846119067)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3195229) (lf 11208302727) (lf 11208302727)) (node (lf 10773348927599102173188) (lf 7084360464600666636328) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 17114341567) (lf 8117504215927661133832) (lf 17114341567) (lf 17114341567)) (lf 24428642416)) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 806229005090111500) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646729) (lf 7231862345302922264590) (lf 1646729) (lf 1646729)) (lf 16980549845)) (node (node (lf 12416458905) (lf 131951596797976) (lf 12416458905) (lf 12416458905)) (node (lf 1482931) (lf 1112492472791433248) (lf 1482931) (lf 1482931)) (node (lf 64327135043605) (lf 7674638252865355120666) (lf 64327135043605) (lf 64327135043605)) (lf 17047716032)) (node (node (lf 8117414157133615939732) (lf 983136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 67624059232283) (lf 15972884590) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053652125) (lf 114362363281476) (lf 139103053652125) (lf 139103053652125)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 10805829775) (lf 8855193845887406506012) (lf 10805829775) (lf 10805829775)) (node (lf 35738221977629) (lf 7231763262812585050120) (lf 35738221977629) (lf 35738221977629)) (lf 15504023779)) (node (node (lf 900812294652502150) (lf 3309933) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 6912598055) (lf 900815594529030190) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 6493974566855176880140) (lf 106115691323553) (lf 106115691323553)) (lf 1974385)) (node (node (lf 117110136348821) (lf 15302418532) (lf 117110136348821) (lf 117110136348821)) (node (lf 61026049777679) (lf 806225706689396750) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432133) (lf 5903651739295679725588) (lf 14027432133) (lf 14027432133)) (lf 8523833403)) (node (node (lf 8043618172539877081226) (lf 125354929586206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857884217955877012) (lf 936847139790258212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1540295949585891350) (lf 7674638256163890004000) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 53330676293657) (lf 8855274910680699322396) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 84671522357256) (lf 106115557138589) (lf 106115557138589)) (lf 134705543946405)) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 31338833158153) (lf 139649520484472) (lf 31338833158153) (lf 31338833158153)) (node (lf 811075) (lf 107761535320076) (lf 811075) (lf 811075)) (lf 974965)) (node (node (lf 14429642899) (lf 783712106397941788) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 806234503185203220) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 96766955749396) (lf 16040714383) (lf 16040714383)) (lf 14020088513050675216444)) (node (node (lf 51129505521677) (lf 1409120) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023615) (lf 882808893070671932) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 8781442902787499622436) (lf 6241869851) (lf 6241869851)) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 954849990474891294) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 7674638242969750470664) (lf 4362592303) (lf 4362592303)) (lf 131956832239816)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (node (lf 11342749833) (lf 882803942382665736) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 6493947546356924235790) (lf 1646665) (lf 1646665)) (lf 9224480056518695862450)) (node (node (lf 10268893333) (lf 1135014320964337722) (lf 10268893333) (lf 10268893333)) (node (lf 132504104607917) (lf 882803943590625306) (lf 132504104607917) (lf 132504104607917)) (node (lf 131955422757064) (lf 87971265249306) (lf 131955422757064) (lf 131955422757064)) (lf 2089199)) (node (node (lf 88521223348365) (lf 105565599039546) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 990899682174271556) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 114361021104176) (lf 68725718605909) (lf 68725718605909)) (lf 3326241))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 9371756729744811786280) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 78074720927756) (lf 12819226783) (lf 12819226783)) (lf 69826572574823)) (node (node (lf 83418980732527781374738436) (lf 13087653934) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96768634421388) (lf 806234502648332300) (lf 96768634421388) (lf 96768634421388)) (node (lf 181425459019842) (lf 8781388847497343172622) (lf 181425459019842) (lf 181425459019842)) (lf 16443416757)) (node (node (lf 32437673631771) (lf 95667980976156) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 12013797408) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 8117414153830718210074) (lf 14295916693) (lf 14295916693)) (lf 3162371)) (node (node (lf 1302559) (lf 16912449656) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 990906275217506384) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135028616763637916) (lf 8781587035567761784900) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 810742501396086812) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126696767516) (lf 8781289765007005958152) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 1876069)) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 15503532199) (lf 837768498280611892) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 7674566187574735667212) (lf 106115557171361) (lf 106115557171361)) (lf 7583965233)) (node (node (lf 7822230218758660702340) (lf 983107) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015240155279) (lf 882803942785318926) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 7674539170375017906196) (lf 13758931085) (lf 13758931085)) (lf 16980598971)) (node (node (lf 33537319477275) (lf 11544100904) (lf 33537319477275) (lf 33537319477275)) (node (lf 516119) (lf 990882085961695268) (lf 516119) (lf 516119)) (node (lf 1761431) (lf 103364830920736) (lf 1761431) (lf 1761431)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 10625756967207516209176) (lf 9298113862040845713436) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 6051252706886319079432) (lf 139101174472861) (lf 139101174472861)) (lf 1612353544697692198)) (node (node (lf 1216014783430647814) (lf 3473785) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 10920724719606218145800) (lf 837768493180338228) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 120955675049996) (lf 1613893) (lf 1613893)) (lf 2056437)) (node (node (lf 1253401) (lf 954848892238331932) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678120) (lf 9932529684) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192783) (lf 8117414150532183326740) (lf 62128917192783) (lf 62128917192783)) (lf 16980549853)) (node (node (lf 51131384569877) (lf 1409144) (lf 51131384569877) (lf 51131384569877)) (node (lf 9076653869361316282518) (lf 12617441340) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810651) (lf 7674728330355460833316) (lf 1810651) (lf 1810651)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 837764099965665320) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 8117414143935113560072) (lf 4228341791) (lf 4228341791)) (lf 131956832010408)) (node (node (lf 10403111059) (lf 10201686040) (lf 10403111059) (lf 10403111059)) (node (lf 12416524425) (lf 16577003528) (lf 12416524425) (lf 12416524425)) (node (lf 14027399365) (lf 7674539167076483022862) (lf 14027399365) (lf 14027399365)) (lf 8121131093)) (node (node (lf 88520954912905) (lf 1135032463510175844) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564880044) (lf 10335739930) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 6936714446720102334490) (lf 14430150867) (lf 14430150867)) (lf 140204578824383)) (node (node (lf 121506840682637) (lf 131953878499386) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 13959618640) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 8781587024572645507120) (lf 68725987057693) (lf 68725987057693)) (lf 3309861))) (node (node (node (lf 9740205143286557491204) (lf 3490145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229469349) (lf 837761897721184296) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 5903624713299868942348) (lf 1581121) (lf 1581121)) (lf 13503584177088541540430)) (node (node (lf 83418980840616371656237060) (lf 13087752250) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1433647) (lf 1112492471449255948) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 7231970431693979353102) (lf 1925325) (lf 1925325)) (lf 974935)) (node (node (lf 10404224882845128286226) (lf 109961632350236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93091568007182266614972436) (lf 936847139521822752) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804037) (lf 8781532969282489057306) (lf 14832804037) (lf 14832804037)) (lf 3293443)) (node (node (lf 18144022421519) (lf 7822122132363240767512) (lf 18144022421519) (lf 18144022421519)) (node (lf 855787295844221082) (lf 1071977669606621276) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139652608213198) (lf 130856648556636) (lf 139652608213198) (lf 139652608213198)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p38419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc78f4f37827e059c03f8c6a9e6b067479a4f318a4e14a427984fd09f234146f987570c0a07dc10b82211b4a35ec3058df10a4232dc0ce8f311bc61d0c7998d431e6b3be40698ed68f87227c3e14f338b06079c2fa4f31996e029c3c98f2f918a1ef4796c3eb03051f2e35586908253060c0c281290f96081a795c2170c093ca610b8f278eae1812792c05101291cee39d87410dad3b764478897118a21e43de879b1db93c8e78780a49e43161c08d4f1d8e6a3c7278fc6a30ee93c760e08f1b8cde3c6670c80a69e2f3bbc43a4f15893612b41df4f1389f61404788c37506e600ca787ce190cdd3c3623f876e9e1704fc11b8095055a0d12784c72b0cdd3c1e3ba86870edd3c1643c87fe9e071d5c3b54f01842e180277fc85910ee151427985e29dfb010c7684efb80b614742c684ce9df300fc0d780a29def084410a83be9deb182c2a54ef3807e02a4778ce190cd93bbe43c88969dd3147c05a460780ba134a301c6070a0a180a773c05109ca134a75bc36f021a0f6c1c943ff86e20ffa759c6a90aa5385e12b8e16924f01fc3cfc79f118a1e22491c79d104e213e42784f6923b20d44294901808602942a288df8f3a209c42c43ff88e60ffa3c6c4e90a9d1c2e05287970102114e45a878c8043237c491802104561d9468d4021920200841158eb7013e027428885090bfe04ec114847308a6249c47d891d0df61c5c1e7874d0e16234e75988d29d9f1e84762c8c711213ade01085110a121812485c09f013a242a6eac13b0451237e46f86af1d89008601089009a37144404f8509013a18142ff890b8b3e346a483c58303d5237e11589111dde3b9c48388df046223ac774846d096210ec47949079dce3bbc04d822b12221cac2888501013e3a7c2d185a51d6e17c4485890703da176c7678ddd1baa136462c4e9f8a22142474f846f0bfd3b9e39585110a0223942fb8ee69ddf1cac48080210edd3bb616b82869dcf027c04d8ee7191606dc6b843f586d205dc1fa4eeb86d20fd2774c09f013a0ea61d483a504513b9e0ce81a119593b964148ee391aa234a770c0d303013b7e09680a49dbb028c0018180906b231c41a4edb8afe133a76cc6a50a993b5e0c08ed59c3a1e4a768ced101453b4e2c185f29da31314096c79d104e20f2015c583023500a671080bc804308ac04f802b005200640108509013a3b442fe847b045204b4488823711bd3b46475823312213b3e00c80211d9b059c0484ecb917a201a40ac8d510293b2637c870a9d8f11dc194486182562182753cea706f93b1628485011d8713a42a64ec182da0242754c3670dc23aa275fc16d04953af62b986d69d531be41e48ea89d77058c08c4e63822a17ca430c6f90dbe042c3848eb310c138be15d83a11c5e1f8a3e5c3a11cc61f2a75cc1bf19253ade280802b0032168c2d284ce86fb0d9c1be485d919a217275ac36f08720f5c37883929d67235445b4eaf87a61be475748a79d5a0afa3f4c8a70fd13ac641688bb917a22ea1cbc36f072d3abe15f87091d5b1fa445388be9d570dbc1eb83929d531c241bd8ea7900a22e2752c5830241346e23682289153069c644482f9a3606ac69f47858f0a20ba3dcc7b9029d2236453888c8f0f1e1c45486ba900b2334402480b8f0e202c1d04ea3905a1f9e45e87e6910f23544434ea1829a0e8471787b68f731ee445e882c914b229c4524d17836e345a74fc5110a12027c04e802b0052008400c8601025a090c1144e9d8c860efa74dc6f507293a660b680949d2f06ac0ce8d2c9d2b0dc438087230dad3a4e37e86130c7d0e461b78390872b0dbc1ca4e9182ce0252747c4ef01250cbe46a8860865b0cb41d9832e9d1b3a2407b4e8b84be0aaa744c8391d0f227c3d84e858b8a0642741c37108021b1c1df438f86de0e3a740ca1514de104453c4e7f86e21c7c2024e7d86e20ffa73dc6ef0e8d39e622b848d074238bc4144e7783b616342f94e75833206f40d58ccf19ba083c739c0db032139c60ef8057015d39be0eb8e6d8136014c0574e6b895612641df4e699126399e45a88369ccb148402981e5015d382e02b8e0a9cc722f44074e618136015c28f80b09cbf0bbc058412d825e04b430085110065397604e80ca9cb7010472cc0a51caf0d043ca88c70ff539561f08e109ca723143f6477d814a1e5c3be8837098d39463cc8e4f913e21ca726c4b31c97189c2634e498966189c02484c68f031e043fa4e4782be0462722c0490966131c1368e4390761f7e43c87de8fdf231c3f74e41861a02fa71fc0bf1c37386c3f74e3d8b96145270bc0411c2e029271dc7350ce138e618382e49c6f009400e8e3585ba024a719c8cd115538c634d866c90070e844018e2f91aa202a716c2ff0d2e0d72715c2cf012538a60a3823a9c4f1fb446287929c4b0b5c0494e238a5e1542710c7931c3f23143cf415982b20efa70ec8c50f79386e46387a09c33225c43c879a9c2f09ac70ac7970fb722d43ed45578a62032a2aac55509f2155a1cfc39b073e122243fc5db0dca1cda2cbc88110fd042e2ac85968203040408580329c2714cc3494e118e060a7c1df4e0f88ea1c8c2014e0d8a6e033a705c51f09a1382622c82330919381e380868b1c0b0a9c3224e0385b60b241df463d8786102c243427b8c2618f2138c27104f600ca383c6f90e0d2ace37c86fd1565) (ReplayFast.packedGroup 6 0x3c6464e40f1904e1e72015c5291e9e00ac680866f112e21e43cd888f118a1ef429480f119ca083c66e886f18ee026c7b281ad034a34347328cce9ecb14a41078cdd03ee13cc796486f8352029a078c89710f21e6c44a889f10e614a47b28d0d1ea631dc07881b11f0e333a078c529112a227c4398f651a1a225c43c879b1ea631dc29085bf090a208444988b5106e224446387d103ee13c411c823d084614ec7c38ccf01e603c443784c519ba34140e98f8b8afe17ca015cf4f042e02747a781f70056367c110866f1aea223c44a88c5113e1ef44398f8f18ba3e44658804b1f1606640d080af0a4237a27c8c4f3033a3b727c7c66f112a227c439888f118a1ef47ab8cb11f1606840cd8de91f0e34f27c5c4f30302034c69e8f8b1f0e37a27c5c4f30c1617927c3c5bf0a4207947694f858d461ade3a98690805700ac35b47d5913e1f523a7c74f0cdd1ade7a781f704421adc2428f85033e3cba7c2c09d0a4a30dc337806b1122032c46382ff1f071fec1a14f818fda23143fc4f55836a067c6474f2f8cde21be279874f9e5e223a35bcf4f0a4a19bc6238f3d111e01ac46287ed1eea3972015cf4f044200ac35b874f033e06e46c1474f8e9e19ba403c8c710dd1d3e2428895113e2084439841f1eca0fac6c146b79e9e07dc279866f1e7a36ac44781ad1e5d00ae7a782211eaa149c0fb802b0cde14843ab85bf044207dc4478891112a2314463889f0fa21fec4108187090a0d0c1a2829305720ad435b8199033e06c42f985831a391ade11c841f0846051c0a2836908ba1adc45e88d907d60fb468e874f0d46079452646b7901e201c1d086b706fd061e3de85bf03ee13cc79e83eb030e060c06981991da634a27aacf49118e1fec04e83350a4a19bc7ab888f112a327464788c5113e12140cf87ed10420d147ba82ad056a032c6528017004a3d52015c52709e636b47c18d850cde12140cf8edd111e224466088c5118e1ef43e8818104720344069813f1a960794029802a9e9f14a429385251e9e343c3ab866f1122231c3fd86050a1e14947c3834308fe3df635187729ecb13cc7c24f4f8a4e149404e8f651bd62f045de8f4f0cde3dac44a8de9113e21cc7be8f811b3d3df6279860b0bca06640d081b31aea3d4469e4f65813a149c2928f651eb63df46368adb15be3db43ab8f818c0a180c2e480c9019a01cc03883271e2a3e32445c88b117a23627bec5271eca3df404e85251f020324066807300e20bfc7c58757064e181430185c90b961c1473e8f8d1e2a1b145ae874707d6278a7c6c705049e05bc3b783bf0d8a1d1a7c5c4f317e22fb478a866f049e09344478891112604fc0cc81d7038a231446388b51a9636143de87fb0f5e034c01c80f50686102c0c24f818a4e14947bd87570c0a143c2e585250cde3d5c4478c8f118a1fb47bc4f7d8a4a3dc47b58f7b9eae33027b8c09d1e9a005c0644f658a52149c29284f31ee202847ac8f7b1eca3db43378f8118d53dee7bd8f7d0cde3e0c29287570c0a143c24285251122231c3fd8f8986863e1e17f8f769f0b182c7b14f838a4e13cc6ff866f1f03182c0dc8f7f912a393c2f24f7d9ef6149c7b885250b7e18242908485013a3d9c3aa87570eb62fb43378891112a231c44f87fb10420d0c1a282ff055a0ad40678dc5002e0094013807300e214541df8f7d06ee0e1421181b11a953df6146862d0ccd3dee29385250cde36b43ab888f118a1fb430285250a4e36b43ab850f0b96355c7bccf751eef1a8c3484f7585fe3dce1f582e69ee302742928f69090a3dbe7a488c70ff60d0c17f80cc9edb31b47b5c5bf1e4d3da629385251b5a3cdc3ab8dab1ecf16fc3024f6599ca32746238f5981363d627b1c1b90bc93d8625c851f00ae18d42684f5f813e3d7606d8e849eb702747acc06b01913d5e01b8f229eab108c1bb82f9050d3d4e0da80a69ea3036c2e581909e9f1d5c6f54f4d8a4202747a5c1df015d3d26448866e9e8f00dc05246098e0a1c043044f458a7613c42fb85f51cea159c77e4f4389fa13e47a0c7050e0217fa79fc1e104a13ce61bb828c9e6300dc0404f2b85fe0b9a73ac53f0a523cc428f851d1cea3cac79c8d0d1e3a31da79cc51d1cea3cac28f853f0a4e13cc27e84fb09f23ce46ff8cbf0eae18142ff81f7042e08846d581f11b0606d479a8edd014e352433687930b0e016c30f88c509a61ef42d2818101a2046a79cc53f0a4e13f427c860b1e6e085c30287571e3a330279bcf1d19393cae293852909fa13e46f48deb1a02182c3ab8f2b1b3d39d628f853f0a4e14a427984fd09f23cdc3058e7518ee32747948cc09ceb13f428084f91e7239d40538199037a06ac79e86050eae352c7398d849ceb13f42808ce51cea029a79cc79b10f2225c79c85df0cdd3cf610b8f3b8442355a79cc79b10f2225c27e84f91e7236b468784a7042e1804336861f09f6140427c80c9049e005c2d285a309a53ce627e84f90eae17fc3028793118a1ef43cd8879112e13ec337866d0e56187c79c8ce5094e1dba79cc1f7042e08846ab818101a2034c694858700b6134c2d2876f023610dc08f4f378a3a147c29f853b0a4e14a427984fd09f237fc6868cbf0eae18140fb8217044236ac6c1819d1dba3cd46a4858700b6029c337872b0f261e5446288c70f7a1e2c0c080d10006002479b811b023e)) (q (ReplayFast.packedGroup 6 0x8f47a289070be1061e7b48c9d1e7a21bc3c988c5030d20de29284ff106e14a42958cbd1b5237f47a984851eed20de28e8501066a14942798f4f106e2f8465e8da91bde342c05384850f3621e444b87ff0cda0d0c1a2861f0c4e0bfc1568dc1019a032c0fb82270442089400b802500e636041468f351ef6351a41bc8371e9f208467281b518ed20de01584ff09fa1cac7a789851f1220dc6724f898a4a12144be87670bea260c2ff853b0b4225fa7a7c52709fe14947a78ce518ee343c24280a71eef1d5c3cd88790ffe3e227a7cf430a4e147427f8501106e12147bb8f4e9ef70dbc1df83d7070a0bf44d84f77866a0be435189bc9eeb0be44d84f4f8a4a33045f68df3014e1e6c43c88970ffe19b41a183450c3e189c17f82ad1b8a033406582270442089400b802500e607ac1468e4b870a0efa41bc5271ed232746d68f3d014e1e6c41b88790fea3dd241bc5250eae3dda0f8c307068500ae01588371bce07c46808e4b1962146c2958fa11bd539ce18280ba9ce3034c07a4e4b8a5637ac5de8bc10a4a19bc7918f57112e00d40218041007e317443c8de31b7634f43cd84b909c2145c26784d10afa1644317858d014e1b5c6f481ab0b9219946ba809f0a2920de7bd8e730a3614942a98f4f1ce63dec0f888371c96146c737852b0d5214942798dff1a9619bc0df88950a9e227c43985e70ad613746f94e4b8a36026c19a81df1f4520de28d8e6f0a4a13cc667866f1126225445a889f106e21cc7258d0d037e179c2b5854f09ba3412725c51b0136149427881df1ce202bc2a78d05006a015426b8e4b19e13dee7398f4f03e200ac2798d0b0cde14ac44988951bfa22d444f883710e63dec6fd8fcb1cde351c0df85e70ace15ac6f784b900ae138c2674fcb9bf6149427984fd0a3e37bc7e58d81035a179c2b58d4702c6075c12889890ed226127e5c20f1e4d3dee04d84f10a42077c2df8e710be602bc6f78567006a01542648f498c4e370273bc13f023539ce7a781f1005639cc73b8f7b1e913f263b086049f371b0436587469ef70cd417c89bd0d520cd4196830513553d2663b8f231e3a010c01f8d0d1a0a3e6c6674e7783e23d2446387fb1cee00ac0f88f4f1ef639ca73bce7706853f066028f1d18d539de1828e769ef739dc2958f7b08fe3f027e3c6a91f8b1d5c3484fc385f2289a7e0c6a91f7f1d5c3b94e7798ee3d5c60c4e73997a39cc7918f1d035206ec0218dfb1b02351c6f785c50a3a39da7dec71f08013ede25e86d69eab012c0574f4f9e9e3edc7aa4fbb98da0ad46e24fb783e200ac7db4f559eaa3d3a7dbcfb7060a3ee428d8525060e3acc6874fb9860a342a7dbc4851f6b0d0c3fd88c71e913e7618283429e9f07c401585251e9e3e740dc81b5197e32f463b85190a563acc6604f4f83e23d3c2428f49118e1fec1a1866f112e21e43cd80a7060a31da7d9c7bd1f612076463881c9f532a042058a749f4f0f7c2584f7387d63dcc20f87ed118a206a7d2c37704dd3dbe1c2811e9ccb3c54127474f9ca6223a0f8c09d00560cd47d4874f1bce146c7d3874f03e23ea40158de70a3639bc69e8e6503ee082c6ba8fb10f8e19bc41388989ccb146c7378d3d0a4a13cc7b88de90cde225444f88730bce15ac6f184e30a9d1d3e0f88fa9013a00ac19a85250e9e06647d2809d1ede082c6c081ad034a37ec7328d469edf066404e8f71019237ec0118017035a02bc6c084fd03211d3e0f88fa900563dbc0fb820b1f2a1d3a7d8c4f31dc11d3e279874f1b013dbe0158fa903e23e542928f5909e63dbc634866f08fe223c44988c5116a1ef43d7824d049e075c0e2813f1a8e36040698039030a102c07a4faf82be02427d4c1f11f52066404e8525042e3d2446387fb019a093417f8fad88fe0d0a7d5ccc11e3a37fa7d4c1f1005639cc04e8525042e3d2406688c705fe1fec1a1847f049e09347d4878c9ef73dec6364fa9813a085c0648023019a13f428c860508f2058c0f9819706e21c8c2004fa783323e8a7d2c51b1f4702bc059805505e93e862928eb29f3f0bfc1724f9d9b52327479b81bb1eae3c8c6d58d29188e010c6d28f9b8972138477d4f8f8d523c6e28c8ec29ce73c6c65e41f1813a00ac29281f11ce606647c78d9f1bce146c73680af1a7a005c0cd80c9044235d27c7ce73033207c40158f8f04423e6428d8e6d1f363cf40d88d1c9f37067c0d28d289f3336a40cf8d809ebb36046a38f5d1bf53e5e1f282e69ce739cc0f8802b1bce3e5628d8f2f8a4a1e32739c1f1005614947c781f704423cbc7398d809f1f3e3c2428f6f8a4a02747b74f8f83e23d5601585251b5239ce28d878c83e302740f881991042367c658819d035e06dc6ba8d3d1bd208847ae4821813a20841108f551aae06a464e48218332208464e8f550362172c7398c82904306640da81c1035206ec6d58d571eba34a20f8c1f11e3632c20f8c09d005613cc7a784851f1e07dc1108f1b197a323c337888f1122225446288c7113e1ef43e887fb1042060411c8343068a108c06880d305fe0ddc64181f11f2a30120f8c13f056a07c46524f9580d6155a0f8c0590232047c2c181f09f1f3d3c242809d0a4a3d247c788c70ff60d0c17f80cf00463c6c64785cb032e19bc1f28f93912a107c7c8c89f10413e3e7a784850cde225444f88211ecb0fac20f4f4f8cde) (q (ReplayFast.packedGroup 6 0x3c1744f3781e608e2768c0530396036c0904907804a0a2a3ffc5cb1e4d1ef60cf8c908f3b107c0c18e1d10351e3e0cf8f64830f12e42738efa8253187c336402b805604a43ff8187177a2f0439585250f1e34042958deb0d521d5c3b885530eae1aa427e84ff1e4e3f1c3468213054e3c523c7c72b013a2ef45e08525042e032403980710d5e241a0c3c7ff025200ac0c38de90f1e3e54658478f866a3cdc6f18d9f036e029c3cd8879112e19b43ce8827107a1cac02186271b761abc3c7861f09ae1dac3ba86610eb60b54258478f89e213142ed89ec830f04a4015872b0ffe146429284f10b7e17dc2f881990ace061c0f281d30a9e34f46ba84d70f1e07dc7d887bd118a20cc2bf8de3008e13120c3ccb10a3216fc2f881870afe378a0c3c5190b7e14940c38ed09e8b178c797c80710a5224644888c710a51ffe0948de70a4e37ac01587ad8e563db21c3c3bf070e1b5a094c02b0e5604a479787ad1e8a14ac39a8fb91bfd1eb60948f950ffd021e46387ac810b021c00080849f5713a42d74f7789d215523ffc02b1e5e1cd409487ff1be23cde29288218d5e145c7e547ff82521abc09485251d8600ac797873517d22f9404e872b0a4a1ffc10b80c900e601c448347ff89fe00ac7978f37008604a42928f7710421214054879b10f21ffc1a182ff1f8e0c1c7d54fcd8b1615e43d84ed1808613c42fb85f10332159c7684f2f9e5e04a27e5c4dd0a993f062bf85f09e5f14647974fbb8f321f5411f4843917a210a7dcc6a91e051ebe45a87ae9f6700fc0238cb69f47034c0c24fa18ece093a7c4c8bb10f93dee3de8f79918a20ca432c8bd10c91f4e14d832a8f1f1684300440186e210020c3c4d70d5e1532094c02b0e5604a40c38f2b0a4216fc2fb81df03a61e3c2df85251a1614ac6fe8f6b0eae1f4c2ff478f8a4216fc2fb81df1b5212140e98d8103ca351c0cc85f10ace14943c78f7903ee3ec43de88c50ff21f3c1a1823905fe051c7ae8c689ef3074c6c081e51a8e034c0ef8da903323d646348147007203dc3d788b50ffa07c23c7c5210b7e17dc0e981df0a4a37f47b581f7044e1e3a7bbc7351b55061e01581870a4e1cac39a8dff1edb1d5c7b4c6a30ed53d760358e5c830f04a4015872b0a42061c0ef8f2d8b7e17da3fac06b0096024a3ebc8270fad061e09485210a4e14a4015872b0a4a16fc0c38d0f1ed61d5c2fb85ff03a61f4e09d822908da1dba0c3c527025200ac395818703ee089c110878f8a42026c19a85250f1e16fc3ab85f10bfe1c142af85810ede12c41d187b10a2a12f436b8e7d0e511ec633286630dad1e3e2df85211b5a3614242819f0bee07946a58fb10f7a23143fc87cf068a08e4156813f028e31b4035804b011d061e015872b025214947b585250a4e3d647b685bf0a42026c6d684850bee17c40cc81e503a6159c6a58d85028e034c01c80f70f5e1ec445a889f0ffa1f4c3c78343047e0bfc29d80cf00be01fa094c02b0a4a04a479b8f2b0a52149c0c38f451f56085c3ab8f291eb6143c2e58fc1006e02943cd88790fea3c742928f791b053cae39a8dfa830f00ac0948f370a4a13cc2948f2b090a06d47a9879b0f261e5443c88c5118e1ffc3de87d106860bfc7a28f4f03ee08840c3860b1e5a360a7a7c09d01993d1639a8d0c9e6f1cd465f4f2b9e6e36aa0c3c485047904a6015818702521cac27985bf0bee17c40cc81db0392159c7958cbd1a8e3d146c04f2b8b7e149429485271e5631dc6878cdd199e029c3c98f27118a07dc7d94f2b8a4e3caa7a2c0a7007e034c3c98797118a22d43de87af1e893cae29282171eb616fc7958f6d014e00dc3c98797118a22d43de87af1ed613cc6a58d8501a63d160c2841301f9241e78a87748253147427e8187005614944838cbd1bde010c0948d0b0a5602946fe87931e4e23140fb820f0f7a36040d48fb11a8e1a8c7a241298a3a37bc0218bdd1e86140429280b7042e3d6c06480cd18d201cc03882ff014a3c543cd87930f2e093443c88c5116a06643ff87bd0f5e2f7c5ed84fd0a0208ac2e8872b09e60d0c1a08483081e120420c82b1025236040e485f51eba06442b380d101f9241e29385290a3a13f4292890718ee343c6828f27008607dc10780a519ba1e4c0d488c50f7a3ec43518ccf1e8b076c4c249078a4e13f42808525042e3d6c0648f2b0046241c0cc81a9037609240c881631a393cf600b80251e793cae7938cc0920f149429382171eda140419a80a70f3621e444b87ff0cda187c4838343068a0bfc15680cf002e009479e8f6b1f75241e0538795118e1e2c3c988c50f7a1e7441388590a4a085c01585010e56120c20784811e56033c02f8f6b120d3cf617c828a920f00dc293851d1be6241c26c82b101013cae053879b10f21fd479549078a4e14a428e84fd045613cc5f58bef1be604a426c8d850a9607247a248378972014427284d0830f20dc015872b0a4a16fc0c38cbd1b523d4c242879b10f217dc2f887ff06860bfc7dc809d120e03320c3c5291e9e149c2df883700561cac29284f1030e339463b8d0f090a3d4c7b587950be207dc46385670fa208f42bf853b1dfa34120c3c5291e9e149c2df802b0e56149404e81871ed212147a9879b0f2a21e446387ff0fa20d0c17f8f3d01993da62df8cc11ed617dc2f889078442241a79ec1f70442) (ReplayFast.packedGroup 6 0x23a836c3e505d141ae06d8190a053125c8145069806e028a833c51d00b6163426a506586463972831ce0306c1418603080bca0bf0c8c7a7505d82a605841df505b8c5a4166320861ca0af0c8c82ac5371e9d414e0309051862a02fa827c061017d413606d811aa0970c1417350278c0a11d639184750801407e00480bc9fef0c343414ff1842e20c27f6c2c705b20efa7f5c061017a3f260fb88309f8f01843c98e1f017d3d6e10b85351eb53ef61828f85817e3dae00582e49e5314748234ed790f21cda759c0611d2f0c1405f4e5f806e407a46ac3711fd51df6021877c919b00fc76b48cb8966409a463c5331fe1231629b8fec917b14cc75948b58cca3e12459c5331f8d22c62998f26915f14dc79448ad8a663f22455c1a31d2d226e04d8e5e84f71bf413d463f8dfa18fa262c4b30989132625984c8898712cc26144c78966131a085c6ff02151c2637c87088b331bfc2cc474d8df61d323a8c6fb0ea11d2e37d874a86f70d9c1bd437f86ce0dfa31ec4550c7922061b88fbc909b14d47fb48318a663daa40cc83110311f3641887cc8f7720c43dd4827917a2132406c8bd10191e0e4138782904b209c41247f7904e1fda3f0c8270fc11f1e41387c68f6b209c3da47a9904e1ea2422c8c71089005646380148b7b22042de48679102219a42fc88110bd221646688aa90f32334465486b919a221240bc8cd102d1f2646a87c8904721e4411477b916a1dea2aec8c50ab9203e462880e8eef23143bb4869918a226a35dc8b30d75216e45886ba909b22b435d484b915e1aea2dec86b0b79212643485bc8abb216c2ae44f7909613da423c84909ed211642384f69023213427b480f908a13da1d0c8110741203640783a08ef320341d040158ef200523c1c78300291dfe3bf80148ef71dec00a47778eee0052824c1c5015e13f40c8504780a21342773c4b91dcd3ba604d8ee88c0f12e43034e85813e3a120c9c09f0325063e04f818e832b027c0ca4197813e065a063c09d018d383604e8e0c819f0274067440786e2101a202c3710809064604f81908acb12ec2b240b3813602ca05ac09b016902b604d80ac899f12e426740e386ea038a1c9c36f072538163818e048c8b1c0c322461d897a1872266c4b90999135625c84d489a712e426944d189721342131c37304c5032604e80c88aaf02742ab40b1813602c2057c09b015d032e29b80ca9df712e477d50458a623d6a705c4b91c15410e2b385f29daf068c0698ed7015141061df8161070a046281fc8350f1540b6259902ca07b1ac43b9502da05a13127c6c5c31f193e2e28e8f8aa07713e428285f2a0731cac2fa5037813a082c742824d0046037c24b84a9018e40d618d83be914321e44504f018a6a3c02819c62b0c621b5a818c4b90afe1352817c5350b7e3c02816c0ef00fd40ae28e857f1ff140a62549020813313bc04c50278086189c3be50258f161e8403f80bd027e07dc124502180da4082811c32106c1408603783be9e97026c2908f4aa03f3cc403f901d87a238ba80dc72b2033187c33950178e5640562d885f0a027131c808ce690cd93d5604d852103be3d523c8c8270f21225e43c88970ce502660b682dd012f025c00b8098a01f12e428e857f00ba133a803c4f3200b1cd42f240cd819a401c6f350038b3e3c527ecc47f0ee538ce1d086bb1c662032148c2d5077d0a26148801d0511032e04e8073064a032a7ebc4b107ae0f7c08c4fd584360efa7c6c5c10dad1e76005807c819b149404e879d042e033417f802b200e400c8028f271f1a3f647ea85cb08fe2d8c5fa81ad1fad400e29282171ed6400a806c4ef01213c5e78b8670a0170b7c1df47bda01606d43de500b993e06a46ac50098f021f12409c3a11062204a3dfc8c70f7d3e661ee84b09ee722ec3834e558b5e198472a86569e57198432f86170c891e767cc802b0d2e14948018757200e36a47958dfb090a06e47b9860503ee08843ce4f738a4a143c2e586911ee63602803c69f00553e6629285bf1f3200ac79490029f3300ac34b8525200a3dac78181f704421cac01590070d3e3e62803c69f0f3b36a46c084850f394016801802a9db712e428e84e700a23b6a801c69b0d3e37f2800c4b90a2e133a7fbc09d0b9608847fb4d559aaa326464681a1196535566aa819d036e35da6aacda1035635527ffc78b0f2b231c3ca4ffd97862f141df4ffb827e3d462b385ae9c1f027c7a8489f86e2383a278c04709e613c42b585e7098a21ce439889f10713fe62df85f29fef064401180c89ee70bfc7b94ff58d523dda7f9c4ed0aa93de639a866e8fdb3de43f64ff19e5213f47594fef8c3e0a327f6c759064e1a427f5cfbd0bed100e1b884730805322664481b5033e06e46494c899fd607040d68c889fd732840d48d5a9eff13cc39a8f7e9fd3074c1144fe786e2100a7f2c5830be13f8e1bb811e9fc31f5411c4fdf890a0d0a7eec63505193f6610b8fd89da716fc7694fdb83ae058c1244fd9813a032403880730eae3e3430187051e293f5e7b98b629fab0274064807100e61cd45fc8bf51e2a3e3604e80cd064e032403880730eae3ca430185c91f193f4e0b7824e9003209c4004fd188fe3df63ab8f7c9f9f157c36b4fcb8eae3c327bfcf7f0cdd3ee63cd8879112e3e563d6866e915722ac35d479d87d613cc3ce4f65830a)))) (q (q (ReplayFast.packedGroup 6 0x48762578362a4371ea442c521990a2387c830521781a616dc85b521583f602f2909c60b0a89484690587e18fc22262907c79110b148363ab85330b7e17fa890c0372241480e2949202a417095c13552098a6a1802903c8570a8d481646f80a4a407149c6cf8deb1b9a441468050f9842e43e2900c03f014947fe70f87f8a3fb0c1470f8e5323f73dac72047ed80921fb472651f9804602528fbc5cb032947d630f8f38a3e7412c18287810f4e02ea8f8c8350989383e1108e0ea3a31bd48e851ef80160202806c167201947b638f8fe6a3d7161c08f51e98c3e382a856d0ad2335390e721826a820f00cc083828ea3cf40d48f2c2250191478e029851f22c94786856866ca3bf172428a51dd8092189c2644e77807a131403f85671ced476e3f7904aa3b3072c0fb8e0e91ab3a140ca847311a9475e0b385aea3ab13bc04b51d38b6e21128e8c283072145962719164a39f138c77d51cd844e3d628e5c30d0181472600791c7860a0b928e2c19522860642720c52b1c81470e29081d3015d47061e487088fcf1f9c15f51bf87720caa8c2d1851d0946f641c883d1d0e1e448dcd1b901ed46ee2fb85f30dde1c6c36b51b9801201fa8dbc59710b546d623f8360a07f0184023877f207e443a8d9c473032938fe18a8e3f210d443e023910ea36307bc29a82211eb1460628f84b9013646028d7c0f70f6a213a8c0c2210b9603247a7851500460c7c8c08196a35b3b1471851ab810e1fbc8d4c0f7001e0b928d3c1f70181469634088a10f4d468e0309154a34300e4030877f0f161e243df8e1f22a9467e0fd9060a33b015c28f857f09c6133a30dc2a30c36098a8cdc6271c61466619382271e9d465e0fb906aa0170b2c805519582e205741df50ab9c3a42aa81ac0c9206a39728c9c3db072546463da8876a31f00b4068828d06ee03d28c6c2252317089c1df503588ee40d2715c04f00d638aa8c4c1cf230f036c0ca5185843e460e28a819523031c94200517f8b7e17c28bec4cf09a218ac87b517b827e08ea13bc277006545e631a8606a2ef206435d51758f363bbc338872b0be144860d791210efd3dbe0b48f6ea2e70c9c7a751718c8a19628b7c537019145b60388073077d45ae29a80c89fab087c7ea51698b7216ec8b3c57110be216a431c5590b3215c442e8862a2cb161c26750db8b6e07ec86d8180a2c7034407b5161804a0a328afc80b0fc60afa34ac7b11c79191e34886470d2945760b48157077d456e1748e27014d45660fb80bc9d230134748504d839e41328abc04f012145560fd8fb10179454e06980f6a2a3036c026914f8b06059c08d514d8b361592710ce210179452e2bf84cea29318ec32e514787e617c271ec09f1c7945162fc8195228711cc440514180c201fa89fc04301491dfe0a3807e87e7187c86a43f18f021dfa134c3f107e638ca073c25704d2039c3bd513d825a41ea3e0c7af0f8143a602790e8a277046437b811aa0cb14dc8325139825a131a89bc6f5072d44d61078190a10f095c8434fa58ace13047d2811ca267248c7a35131855a0202790c05b1e4144be849879f00f944b6016828a82470b44330411d8246006c08e512b9e8e3ffc798512982de0942844c20f211117362e686d68423415c19180cb042a084477b8e0309520d82893c1ab0b6e248c051512584164222891c471110144867ff80a2a23f06f42b58efca23b14dc7ac511b84ce03f288cc56b01ed445e2728090a22b01ac2738ec09f0b1e6c3c987811c3e3e12889c00b017d444602082570152389c71c510f8ad61312886c777220d442e2718e0aa21311fc12751078f2602a2882c21720ad388671080a8a2071d5c30150538a56414a1d0c88d0741440671382e4a1ff032403883bea1fb138c26850938a56424a87dc7c309ed43e629a8604a1ef15d42c286d682d716dc0c2415982d6056287ac83d21e703c405150f180a2161c86050cda19a437a877c00b017543b60298120a1d7015417780aca1d30b5c04750e78c4e095c338874f05c9429e02390a6a1cb158407150918d4622c43ab9090a1c71d5c2ff50e182c616ba86fc0d3034e060286ece1f0179436e3e187a50179436634b82ad06c1435e10688d5032943563958670a1a7030c868ce1b05c940c602b85212061433e3798592a19b3dec83d50cb80460242864c25705c9431e41985b7101d431606580c91e9e01c41938fd3877e3c547e94e3d8a6638f2861c5330a29430627284cea17f143c45850bd8d5642ee2578fbea1730c1485c87a1017d42e63f78305108a004c17250b784ae1e0c42750b5a07e131a859c3051c7e412a858c24f027e03da857c16d012d42b6407888ea13b427417250ab90da178a854d021011d429e3368e6920f542961968976a14718d482350a184ae189c172874f0cd9427e172800d213b1fdc427509b895e426635882ef05a20d8a84bc51f00ae02ba84ac4af0499424e0308e40a123143c346508f8356029a82dc26120b5423627785aea11722144445089838641aa843c31505c9421628287271e9e0c7c200457d8afa1b5a841c4af0d560d8246ec81911b942060de803f015141fe31786370dad41f62e588b0a0f715ac26450798f0a1aea83bc7570ee1410602c9040a0eb38742db81810022203a7d1c5b71f4541ce2738096a0df013c83750718c761d2433f506f859e) (q (ReplayFast.packedGroup 6 0xda422f8812a65f0a54749532d84be4102995c5270d321522994c5270a8d4c9e46c874c89ef0fac27b88110f861e047b24e4d8092393441d87811dde189c12b8e4505d219c41bb83e50e56113a992c5b703420602860c04b0a3e4302991c69f0a9222443365321807a136426252819eba4734940531f8086131298ec4e30afe4bba98dc31f063648c477b824ea63314643c653178192093c03880731e29225e44b883aa51b13a4879c6af0aa90e6e2f290f310ed054694680a6821704ac085414b82a20e6c0a553158a3e133a922c1d324894c4e46187089d43136403085290f261e5c70f8453017e02f404092e1024a118c14983d11d414c4602b84d4a4670184294923300fd4c3e1688288a61b00b400e811ea6170aec7568708a4ab1acc2a6437f86fe201492a53098ab215c292ac8b924a94c1e030852920c21e7c97053059e0a3e72981c04b015d4c0626c8544a2c3005c8b052ff8a5a153a97ec5270d3a151a97dc51d09a94be60fd817ea5ef016408f92f5805a0a32979c96312f203cc4c052f18a521512977c51d09994bb629880c8a5d7079c08e52c98dbe1c22089c52103d202d2082c113020a00ca752c9b70a8226ca553d07f00ba1352552c36f06ea3a9254fc0d3007e4b240c2441186de2a7c2088aa5082a287a208ca9f082610445154a9f86e20dbc5538a9f08362882969c37106de4b4a974c73f0ee94b9e01e90b525c14b96253824ca5c7076c2c6805b02414b8626c803d00fd4b7e29480be924f14a40308927017d4b760308b22a5b72c740308acea5b31a8c33050ed86de0dd487652d783c24b563a185f4a5a70784253874308994b463ca92cf90a6151a966c4031fce093a965c04f05194b263e1879901514b1e03080baa58b3b8c43d52c38a520302960c5290a8d4afe02384c4a57b151c023926aa57719a451552b98dc2470295bc81511914ad627785aca567010c76f84c4a56314a467c52af8a1e1414956c7030e021a32955c06101014aa602c8118a54f036408c477d89661df2952c50b0a220ec4951c0751e21481e1a1802b1e0a481a950d02101294a7e00d801702793b662978ed8a53b149c407529b8d3e1522014c06100514a662a5866d252f135c30f84d28f971d5c3e552958d3619ba8b1c13f22c54a4e0d585b703014a460258090a51f06f4840928d9ca2178a945c31d1cd54a264298835221d17ee257816d04a117d62fa84fd0bf54a1e23b832aa1df0c141a187fb0ff21fbc70f90ef05c946860cd91a0a50b0674053526d8f2a387c93680a2827304e40978090a507010c91a52818122024c14d9194a4ff07a417880b2a4fb006c0574f0f9e1e02a293dc1c91d09437e2db90dea4f321cc2f35277894e09420b0c1610952094293ac4c510e6178a939c8df0a91435e86b8190a4e305941c1c383023149be3cd87a7014a49b600080bca073010c05287971cce13f4262856720723c8a935c91d098949a602180a2a347051c0cd80d301ee1eac70f8e1d23451fa63f4884aa4cf14dc7ae5265852a0af236ec6dd0e0d3abe03d8eae829f053c30892638f76220a751c5cb03251c760198f1105420efa246cea309191c6e38d871d0a291d2e232874aa4c3005c012828ea4bf0c9c10a8f4ea4bb0c1c173525b8972147428a52598a42077c2f95257896613643be52558dc21c227f3c4691fcd494e387874aa4a3116c244445988b21222222c4451d6d100e0c58402a49f0f3c3848eb1091149362948547243602fa861c5bf218548a602080a49013379c914880918b9404e17780b48fcf1f9c46748099012135c6e6803d113636ec2598e4d0c4e20ec8098eef0d3219c43d68deaa49712bc1b051b380aa3d32829c80f111e19ba44dc05511353b4e12d829705c9202601e84d71da6414c2798cb11b9a202469e91b31bd2182c0db92370f2e1e643ca8e671c9e214c26385e50cd23bd28d9c5291a02149c6f58bbd178200f42df85830be6066405187971cce131c30f88cb1b760b4485dc6a70eae20c432c8773044a190c7355053996200f426b92391bd2202469e85831a7a2eec5df8de9096616fc2f98199039e028c77e8d750f26203c3be86e90c4245a2404c03d0966051c77c81af22421e5c77e800900ca114c3d78e670ade03d404284c7078a099c1bd82bb0fd22022816d1b320d53b4e6e69203007a135c6588d9f205a34f40b18ed31bd2481401e84b30a8a151c34b84af0ee61d5c6f590371a02414c3d08835108a174c2625037842e093a769c1db1da540b65de8bc1007a12cc88f8de92176214c816879500c2028c6808199034640dc6ba50bb8a8e1a5c34c90bb1bd508463538210a493076c7fc52478b7e4822922c5c50be5490e28785f2a05b00f442988550f2a20d4229902d014549060388e6aa47f1c2475884868eff014c0f280b48b2300e43bf457d8b2215f291ec5cb2477072c8355239a46e237c9095237806e48d60db80a2a467483c2a2523182de056c1df505f838a083c12446938a6e032c191905f1cba01c473583611c06193c23d8692a1c714cc87150dda1ba1e22836c7ef0f2a211405285b1000a41b40ca522f835616dc2f1522d8fde1e5442280a7014a05e400282e8a457095c17451358b9644d2886c257221948a62718de2a44f14d410b80c8a44b18d426a5223895e083c12652219e7203ea90fc4af04a1) (ReplayFast.packedGroup 6 0x44c44835455836a07046d751e580e24792a29c12f0b5551462db81ab0bc940d61108e0d0046065a6d0c073206934b618f8f4e9a4b34b40e081bd1a4934b66d081bb1a59513e0d481bb1841513618f8215018d3dee8878f7b21bd512e2938c6ca89312a4a23c2db06c551160219205a40a151aa21cd29221e36aaa20c5271b5904f626c8c4681b301c4112859f01b2055c09e543f827e0ab4042543d828e164400480f4a83f0b34a0f543b82e250daa1cc5271bfd50de29a806b23cd15162f285e909e613042a2543586ea0dc40ca54338a4e352aa18c135025e4aa2a17c881032950b629a8221019150ae2b38150a853008c0645197839a465aa13c0db039a01641c481208b9b173c2e6542580d63ebaa11c221019d4fe61b4836b00864fe2554c4f30bc92a8e5548439154549ce93980a2a84314d410b8f4ea83f0e04144541d81b6065aa0dc6f5072143fe77b90fea8331c1409d83bea82f1c0c32c5415920e033aa09c38905115046941923f91be4d9a721c0491c854436020910ca2fb138c8be51558336455286dc1a121b5433602390cc88b30cf491f422f845e1162485c1ab12154b9e26c92e6953f068c54f45eb8bd639ea848c5332121460629a91809fef1a6c7fb53fd80724ff2a07c51b0aa54d162db9344a697004c9a551a38072468a938c04d24e14a961d792a4a23f12cc88f455d896a157283dc04720f54cee027933aa81b116c9d2527f8a4249fa8b2c05b22c9497e29b925ea29b171c8a6507d841e41f27d1c1a71f45404680884c6a81714d41138479019d1dfe290877ea70f14849c35397886e4e5a9d8c43927614c5602b9314a623147c98844458de2111282dc66320b524762a3891d098d50262778660a2a3073c8a854078d361a02a02c2d7012d05ae0d5816aa01b0134806438382d20e0a106c1c3041a4f24234824a82d70db41b4816aa753013c9d45403841a125c126533f80b24cfa89ec043227a420277ec4b31df91e0e29484b306da0dac03084d9007a151c3c18858a80315ac8ee53ff8a3e226a774c0571dd14ff61b6836727f7051c07a53f9814a4d243cd4f5f839e3d7a9fbc36906d60ba29fac51f106d4a269449212831f071c1fb820d031d4a1e10785cb038e06427d7c04d1f5d411682292870aad4fce1868e5aa7e307d44ba53efa32a02528a7c167229d4fb69b393eb91be4e2a760c06b1d814fa602884e71c694f9e0cd8fb0a7cb0bd47304fbd90a2387c42987ef1f794f8e0c8850501914f863ed87f0a04b018481253df88c60a4c0928e5ea7bb040c01952bba576289a7dbc4bb1f6d271e18389c6a30b006c00f9184a28b14840f280db0b8a451491d4eff8f0e232273bc1cb01b639da3dac60b09b200f42b5814703663bfc3c887b523714f6e2718f60a7b3072c70751538336454a9ebc5270d32151a711c6ad1c4542262e59088a7ab17140e48f8aa43314a490c9212a48b14849224e439c86131a9e9c0570afe4c529e8c193032e036c0fa53cf8a52484a9e6c52d0aa54f2e0359064a24710c489153c981b6063a9e3c59f0c0135563898736991332246aa53c58dee04548c953c3852e19e413d53c187a61c229dfc3d525914ef641688bb1d914eee2158e7ea73711849cd4f739ee6233a9d0cee327491ee69d088b688b304941e687b908b13c6678c8670a773049c0a64eb18dc23ac291fc3cb0dc248fa9dbc47106514ed636d8708a7671b9c1be53b187ae4ebe3788390a75b04340f553ab902a3baa9d4c2cf05154e9e3898eeaa74b1c3c3a651c188e21a42758ceb123814e8e2948029805241a290bc045242d4e86771874ca6a3394c17353398e6e21e445c524f8a564d42096c043014a04b48ee4e159c2a09b276ac6db249d242e2db93391daa029a284c5110a12242c3b285fea73f1d0c2fb539b8e2e1d320c0d39b03014e760338069101912361e5848d05754e6e27980bca7330bfc1b053978dee045c7555395862a439a9c9cee30fc5211e7338846922324544888032a093082c0e29049015e008c27c80c88273024c09c900a9d9b013476653918eb60864302538f87c20efa8a7c04d23f2453a9c6c5830b5d47fe06091ff06854e2e0db80a6a7130d041e58342a70f07a49b1538584ae38e29c1c73f26c14e063a286d6a6ff0ad41a246eb86fa1bac37385e6a6fb035c0928180a6f7072c7365379828e0ad403e536fa1260c349b753778a364dd6296878ca6e70c149b8ce9726df47fc1a0536380aa4d8a9b6c6d70f6212f4861536b8e8607a42908f2ca6d3146c7374e7380c239ca9b3c60b0a914d9602a82f301614d8e17980b4a02f04cc2ff4e29836638a240ec0d3010e1efc40e80f7030a107c2b39016a6c31ce436b4f718a6a3dc29afc76904a13dc610b8f70a6bb0f6c1c75351a6a202fa9adc17f045e10729acc06703fe02f29abc167012d437686e807ea6ab07dc09f824aa0a3017c828535388fe08f2483c017120d4d463d388a10d054d3e1bc89d4a69b14a40308547241e02022abc06b0aad395e72b80a69e7f128c79f534b89ea00449a283eb0f8a4d263c082e8a68f077417880aca68b0fac0d68184a68714840e993028413037c1048190a6830774056533f87120a1a99ec1cd1c1d4cee161825f050d4ce60d581809ca339440535337a4e6420273ac5471cea152a99ac05109a54cce39a8f0ea663))) (q (ReplayFast.packedGroup 6 0x36a440f8dfb247636042db949d1bae00f49238dc1056a189ca0a920b29371f8433854158e563db4a348dfca48f14d402a92470ace15ac6a380d903c60e249b1812109fa008c016948b0522502c1138604a48f00f429a84c905e6099420481a1282a491c6a354158c3e06842db814701a603dc3d987ab0f5e3c1470e887121be179c2f181f7046619a41a28343055a0bfca0a523b903e37ec01e85350442172c91d8d470ad641ec8ee861f1b82528c6f380cd0e6a4f1c30287490eb61d5c1488dfd29361974337863b111e21a433f481f807a14847c385bf1a8e051ca528d810336034c40e8dc123ba159ca4485f11bce1cac2428379084603d43d7881e903b3e1c6a38d81033616fc2908535270e379c066848507d620743e8889d047207dc30288310e9237f434d83070d05529629a8221248a51b42b391dd1b81414e34d90529f273e4c3374825904a22627dac3071f69528e2e581d105e63a8c0c883f701be0a44896546d8b964e1c813946ca9430bcc1c481e3089d527e0d085e2a93b379c0669474a8d751ac39c873f1d7a49128a2c5832289526e34b86610c3e132483d8567248a37eaa46c4d705665232a4cc327044e3832a4bd1490d0152568ca85aea15b12cc85654938596190c32f549183aa4b52a47c37701fd523665e8f0d8a6a4a02159c4b309b23c34602813d18aa1a7c79b8c370566512c6368803144f31ac183946928e631349c38c5c900716dc9b386eba53a2142159cc3718aa1a7c56e8ad9144e313402491dd0c4e095ca338567111e224c44a8e530fb61f5472790c905d2482c136830106060fac159833718ba5224635860b0b6e06842b5823d0dd607e440154898a4216fc0f485f2944f315461b869f096621d417f8fcb00be42ac4188c6b0c1616dc0d0948d05e65224a478c270712078c9308651144d523e2db84b3008e034c2b585e310da38743bb82e31f45522601294892916309aa46c02b28ea3172a45c2f3267d5226259856b20f6178c30f886d120e203c17980cca15701cc038802500aa089c14883bf21560bcc1c08286a15730dc62e8e7d07d61a8c4ef4fcb8a6a42ac06748758d3e51cc62e938718d6182c2db81a11f9621d4a43c7ad0bc93f2e7778f050cde0d0c3958fcaa157099461b869f03ee42ac6138f8718d6182c0d08f39019a3dfca42c2f3248f0e240f18a1f1d5228a2855cc370d3e066c069924718d6182c2db856b21564c92148c2c50521491e61b8535270e317472e82ff28e53ce69b3907510a13cde34f84d90a6a0884923944b18da13642e5923b184e011c34f830728d25224626861f0982015479b94650fde3ce492e82ad07ca0d04a368f0518d6520e42b9366a8cb2274a425247a8ca0bfc923947ba1423132a32c5cb044214d40679035004606440e89026a48f172c110923b184e3cdc02a82ff064e0c94923888f1132394c40082e706860f942428ea303a23172923c0470b9619b4337861f09821cac7e583430ff61fbc79c82e705aa0f941df80df032d3ce604387ef05ca003c1298f3901f93cde0d881b318ba4e1c6354f0d8a6a135c0359281193a32a446e8c8f1e6e3304293869f16122c1426b84bf09660c1ca349473194a32c402782d7012a3a4409f8c831f66066c9238e3123c241ec4478895197e21a49a887d50d0605ec11c87430e923c32923c0d30a4e1a7c25984c10c4a188407b87b30f563c14450929d06821a042dd85b921164cba79bc4d70a6a4a0446e8c8f19521a7c64e8fb1194a47746548627009201ac12b9467111e224c44a8e530fb61f54864920b04da0bfc15683371e9e3a440fb8c8303363cda7d8c4d70a6a4a0464e806b009e0b5c7488095190604fc0b8819b097e3ecc654869f248e14eca3284c10ad619b465f888f1c3a3f247d8546589e6034c0cd80f70f561ebc70e88711f62178c0fb8831197d491e654869f09663e54447880f0b6e32fc3ab86a310623da43b982270e8612c246ec4d70a6a4a04654869f193a08842e58f4f05fe51ec660852711ba3294a43919a91bb149c17f85cb044232a434f806b0a6a135c25f84b3013a013c16b8e91012a320c09f817102ba3ecca44861f0982520c17c88dd0cde223c44988991dde394c3d7880110ae0b941a194650a9123762048527044205d439588dd26ce32fc0ea92470b4617d246ec85310ae1fbc4228f0511420b9c38883430d06115477588dd28195226293869f1c62521e4478869290b18143a48682a90744b41458197006211c438e547b85fe4a04a3d90a1194951ee16b947aa903074ca3fc5c50bf109ae024862723361f84135547d83a20bd2a3dc06b009e025416b806b28f60c94745c6431d1551ee0b891951faa45caa3cc385050d51a61839468a8ef3b143fd5475833e13daa39c48507d60d0c9a887f8957312141f58ab8a8e3036c0e5811aa8df036c0e692a8a8db074c2e28192a8d714840e99188a8d343243a7919aa83b172ca0e54678c4e19b2a32c00f046a03daa31c3070d015186129828aa8bf11b4258528180d6012c940545d833211323a2d1890be61d147c651898bee17d42c08f8c9ab717148c44d17813a01ac0278f1091570c7c7a7846d06bd0a164558285035e06f46ad42859156345c6904277850a09da896c01b2259516e1b78373051d516616683850511515e5bf8b4715c2051c042513180be) (q (ReplayFast.packedGroup 6 0x13140028e3905d2318461683e507d6356c61e48b590a612cc42285b10d3e214c762866f0e5652ba0f2c69f03ca151c77a88b518d50796a7381e4a9db06e480354e790a620d43f78ec50d3e19b4337861f0e5622d4a7394ed098a001417483e5184e528406654ed8ace309c9c180cca9cf443c63548b5a70e03320f2d4e7000a011c42987ef1d8a1a7c25982e505d219bc42282ff07ca1cac2d881e5116a5284a7683eb0e6a302c61d54ed8b62317c2db9035186522d62d88c2b0b6e40d461041e58d3e214c762866f0e560f9429b81e507d652bca768c21159a163c2bd88b520b61b5aa76c5210bf3074c2fb41e5a70e309456a81e520b6163c2bd87b10dae1d7439441e58a4207942fc538380aa0bcc9c154e790a612cc4228835098a1a7c762866f0bae1cac2d8856718d652be29085f083e312140f8538383c60e24090802d051d03a60748776a30f017c72e4c03a0b6300a605c1cb230d2bc65858af11951300e3ab90e31ed2166c9c14af195e204f45b6cca515e71a7ca544af196da302c651813d0606300c259869f15e22bcc29392fd10a2214c76287ef10ae3c144508835264200f426386e90c4241e6183925d101e19bc1a193890d061c4c207855b20f24942605cb6d027a302c01e8cc10a4e4bf4429885710aa20d478288a108a64c8426386e90c423b4e41a93210fde3b1434f84b3060e4fdc17282e728c62114337938906863b4c005871308aa1bf42ad92e1110a05143bc4c0b96da0994181813d295e302a5b6cb6d1939535602c94ba96db0c0c09e94d505fe0c9c60280cb0a6e1a7c5b685471dea2c1c0668cbf23ca1d0c1df84a11e3d2db642988550fde114c172800b0b222db402c8c8296db00f44298835098e187c42a84530fde0b94005825316d953561818537027a397400b802500be301401e869f2022187c5b6878b293f3b147ca4b6d8b22020464182ad2975256e3a183bf09421dd2181c13d12b60c0c5868bad29aa527c5cc430392b604f4a768bab06060eec1db832b29cd0c0e34f926705fe0c0c85094d516d90c0e34f830329522e52181d26705fe012ca7780cd05e60c0aa77c69f0a8e214c42b8f051fbe3c143f78ec50cda0b941a0861f04a60ab45e082f3051553b6585895aa9d7187c16b89b389de19724adc13d1366256c65594d51b6a5396724883b0f0214d4a628f5c92b726cc09e94e512b65354a74d4eb0d3653a2a75d49f1b9153a6a548dc0a9cf14d47ae54b38d3652a2940c8dd10751fb63f690c892b714dca6a84ef009601ac25f809d25021b143698f1112b62e5a0b2c1652965527e724949f107553964d98cbca9c7110414654e18b6e4a72a6fc1f71ef546fe1da91bea9bb19b4808888f000a536e72982e4a9b3189c72154d788da10ec25854d589de0b5c3fa54d388323aa2a68c25305c9533e1b783730519256e31c862712b5533617994c6a993000c99254b18a6a53224d9c13d136652c2a65c4ef0fe953262779280936714d427789b2a98f078c05649b3809601ac04e928112123c42181c4ef13650b4e16982c3077d0c0618083030ef152c6a588ca8a98b0bfc86454c38f621a42a60c3e505d552fe2778e90a97b07340ca54bb85160a341c482f8a97304a414654b790161f8c15e54b5825e0efaa59c385255152c634f813d296252a465254b180ee04f413294b329620b5c0278b0700d60c9419393ef89de4fbaa59c26500ee04f493394b1998252be97e8857295b149c51354ab9142518aa54c049294b189c80854798b6e06b427b44c38ace130a975c4710655491e2fe876ea423013c16994789f970e24975413d827a3f2c5f0900d89b22b7a7e5c13d0e0a135c0358fcb161a2eb402587f50122059c16b8b491732011ca14883b23ba159c2d44fcb89ae01ac5858bab0fea403434f82ad05ae2d145ca80471f67189c159d2110cd904f67d98fcb027a0acc41c8e4f106620ec6eb92472949529e6fe919b1b8152963ef94a321563702a51cc4f293f0124a14c62711bb3bbc46e866ca48f3bbc9239428a91b068401e814701a64462a14c0550f023c147778da91bfa1a6c1838e391c620d041a182530c3e0ab4242828b05e6379a9c9c535044250a40cb52479c3a4e4c01e8da90ffe3604a0a92471bf550567c3881d028e351a9c9cc490ffe30e49238c6f1f0e4e1c6148de70336034c1f58fc902fd491e2db87ad034219c426085e68fff14dc11087fea15700f415a90aa9f97135c7d987f5027a0b5c15682b310761f7c7e58b97009242ae313920a9f97135c7868fb3827a32f279bc7ad0ce13b860cd8ee0944f1a6c4508f051dde0c1c33786830d020d041a19389281a4e4c93248dd8f021f7c9058339219104f61598e6710aa20e4727883b1dde136492388dd180a315434f813d10eb3134313919b0ce61eb4636413d89b2315409e869f1e6e30dc43a944b18da4d9c513487589b2315409e8f37186e1a7c43a866d05fe13047e590ab106231ac3058fb18b6e527a46ed24709ae3c3492382b310723a1c41d8eef19521a7c46e8c8f1f623294313919b0ce61eb46604fb1995212fc64e806b09ae013c7d882d719823a4404a8c83027e3ecc0cd80d301ee130471842b385662f74923c4d709b22b6c36986c5097e02740358b0700961fd478882d7172218e491dc627122d0ace159948d197a375c26b84b318d2) (ReplayFast.packedGroup 6 0xe1c6608b0918010e1e1b7869f0a8e214c41a93210ace14dc82d8b0b042e16fc8a68605115a1d741c3468796da1a1c2938cc10a4a085c81785bf0c12033c2cf88ad064a03345839231077e0784611c49f04951a1e34f854710ae22843438535042e16fc067860505fe1d243418cc08d0f00f42a38853106a131c30f8537042e40bc2df8609019e167c30288ad0d161a1c5838c2294430fac5105079896621120c1c18318093b4e105927a9ce34f141c986f10be937863a187749b3716dc27b4d23859613bc181d4190b59060e7ad8062827b01ac0b690e880c704f418180630306348a6ccc19f028e0de47384a0788fe107a0c1c1831bad280e26389fd9cd219c240fc72b0be920761ef81728307060c6d447cda21e20e47278e87106638742b581a701a616dc7bd8fa301ee178c9be845f040e1844228c7cd1105101e0d880f6830731a472185350306101c6b282210b964f6469981471da6371c0e992450c0216842d18a03140e08b44fe44078306101c9ec8d80880f31a40c184071bf63b4c6a34407807a3e1c203881d1a3d101e29a8d98830731a40c18e431b81060e634881f1b3641e46f08833107220f47278791034238742db8535096652742db817505e6078c1c48e8926c6159c27e85e70e56528422883e508d2060c20381f70e4618126f0c03d1bc216dc259949ca0f331a440f8dfaa02b078c1c4948b1e1300b49544d9b9a8e366c6fd481f9c863e1c784881f1a65390e01e8e490c4e0ad441e8e430f2247ba40fc147103e20f43c880851f970ad46e04f0982ea00f4a0a481d828e2072769c03d028e443c2b581b323793a261c481e300aa0474090813f005a0214156948a9bc3131c262861f0ace4e0a6cdd10f1d1252326ccc22128d935c639a90529a47018c65e457780fe020409f82ad25ed0c062bb830098b7160c7e54c2385221962578c00b00be3e7c72e4667804a52ea031c303027a2bc40318ed30cce2ebe2938dda8ccf018c7698667175d2ece34c94a4975f316c42988351c9236ca333c0631da6199c5d78d9b1b321a642a384b310a6214441a94e1221e348a5d7cc23175e484c2a386991bc12ebe01e8853106a131c31286211bb641e469b93d910a620d49908851096621145d794e11ad92ebe5d78bb322d235c2333cc230cce366c34c92cf0b7e148476288352642159c78445bd8b7a216a333c66718b7151c62cc6991bb5199e7c38c230b7e148429a8055007a02744298855010e20d42299321098e159c30f85f30be2066433394f91a6d308e6208c5b0a4e1a646118c59259e1a6480a4c238a4e1a64259860b0a86214c428883529c2443c61893d91845405641a8ec50a423e1c61192bf0ace53f2769c0631da636cc724862710763bbc79b4ed39da6018c80a51679c1e35b280ad0151b29348e69193d91aa5405629b8c03202a2eac5d38dd90c161ed469b80d922ce1f44429854b0d2e416c3ab8f6d0ee611fc9b686030c0a166c28785c90e7623143a38e7b09620a441c6863302d24bda9b6c1f7044208f40d08d6ca2cf1ed469b860b007a201c41a9321098e159c30f938329da373280ad015260241e442984b3108a34dc6ec85b727b235b283cc7b51bb140563058dd8980716fc5d58ba718053b4e0318c5498e7166c36b44058e4a10120f2c75718e61daa031c1e500c62bcc6c641e583ca018c34f8ed325fa151c5bd8b771b5a53cc0664ed3a02a00f44298835098e187c99085671d8a1a7c25994431b564e0c33780cd0bae2112600d3f720f10c0606e914c80c7018c6008af30d3e0c0477a8dc2860307940318c01007a214c41a84c70c424c84374885508a6215c4508f050602214c762880715e61a7c6e1860b0f6a3de46988dbb03c6383c6b185b7034217943958f6d1b89300634f8ed30a8e148460080cc9da7079442988352642159c762869f0cde1cac290917e9aa30ad47544c0183d21d0c796406383ca53fc9b6869f00c64bf477a8dfe8603149c76940638d3e00f4808861f10a620d499085670c4a188442b8f0511422154229806306024e0c8b34301906a4c8434f8ec50cde12cca198ed3108a175c6a8406390a620d4990869f1d8a19bc42a84530fde00f480886210c4a1ed40a385910ad20214005806305720b941748e3906d21c4c600888506014db634f93872a024db2a81c5f70ace1cac9908e690cdd54060f29015a70e1a7c4298ec50cde1cac41a93210ace148425980cd202a2112a7fc69f2a02151c13280cd08122a8e17987571eda1a8c3b98ab508fe3aa455151678d3e214c762866f007a20d4263862126421ba425980cd29fe21142eb87110ab62f8c5f39166aa031a7ca4f8852a9ff1a7c4298ec50cde00f441a84c70c424c84374885508a61fbc3da81470b2215a45f180850016018c5f382b905ca0ba41808713110953f62df8f099e1217c2a7dc30728e553e60a3943d010a0ddca7bc2ad0519199e01882610a2a1c6c33354f58ace4bdaa79d05b1eda1ceca78c5c729df166c87154e78e7e17c2a66cc731ed9079656f81e5188d52be02a94cca08716fc821536d819a151a0f2c1e515e63132639c5210b7e30b6871859b116b1ce439f936c83cb1a7c0f288b52896151a45ad44b116a215c42982650966211463992890b6e289c61e93d9185931cea568c72916b512c9c38853106a1fbc45a8567257e))))) (q (q (q (ReplayFast.packedGroup 6 0x13640318043014a1e6c1328f33295a31b262dc16718b5289e0318043014a1e6ca148063008602943ca88530f363bbc3c98aa909b2135c2598f95144e2e4c5c78d8d1b8a149c94a929d1c624cac9b386e3098218846e18f9f1a6241260b3938c9f3f02943cd8eef252a1c443cb87af1e0a06bc06a80f7046e05240a08343068a0c2c18494b6944f018c5548043014a1e6c7778f9509b23e7c6d69441144d3e7e03590e902ce04fc0318aa9008602943cd8eef0f321f547ca85350f2e1ebc3c090490a7650cc33681af098208ec07b81f7001e3e7c7a7504980d643a40b3813f00c62aa402180a50f363bbc7ca879510a613649b39048a157130433645bd8dc61c4426086210b79412602180a50f2e1ebc3cd8eef0f2612cc51393f90cde19b44078bef1a961b8c38884c10c4206bc2dec0f701ab035406985bc98b3187c96c4c03a9561e6a5d6c06b02312aa65d68aa918061a6462c8dda9fa716bca1f866098b31a5c5d58ba70d0d300e0318bad18b2300c4658043014a4acc7ab879510a6152c2ed8fd31b653b06293944498b33b045d68c5495532eb47608063155231640318ec1175a2aa4601cbaf28892aa682488cb0efa19a46d98043014a1e647278c551b2a300c6ec92390c1606dc5545049919636cc02180a50f2a214c2a58d950c163f4e6018dd89e9b07842fa4f3380861eb47914eff87ae0efa760c063175a01ac4658db31c4b13bc08c4bad80c6010c34f80a50efa4acc3ca86250c42159c42992fd0a8e152c2798f23019a1cac2ed84091eda2fac5f794390b7e17d479981d5286636142b48a9f1aaa1c4c77f4b6385ae4b6208cc04f1c49020e30f866080c7020c6eb806326da1f3404181191b012b462db90cc82330464031936d010612cc7b88dfd15a251a46e08ae780aa46f2568cde71bf60334a3c411980c64db43e680831b0204646eb44f78ace477208cc06326da13dc041811909ae2b44065925f0a6e50540648f4f00e20bfc5738dc121564f848644ae795c62b847e944f78106018c9b680cb24be14dc25980551e9a46f46f38217019201c4a5285b7035a13da423c04f1d811f369be9048848f16fc45641198106018c9b694150232091c00b805526fa03246b28d6f0a6e39243138d8910763bbc718424782325054031936d010641247a68d6f1b0e091c6c4869b295235948de8de724f63f6c68f42478232018c9b69049010650545b18b65205d04660318ae70106046412394e91bad091e031936d010612cc8de8de7048e16dc0d68dd709ef379c06684f6848f3d346fd411980c64db47a69415010608ac05b8537223a03240118847175a1f34a4e816303ae02b41238119086a0bd23e6c0470f992eb66378dc71c863772423c06326da505429b80c900e2032c92f8f4d010612cc8de8de7294a16dc0d6873509ee211c066948b175a34e491892f7077d52965fc8bf51fa5211e259910f037e13c4423549da93a30a2a50c3eb24b9527669c8e431a65522e1ba836f168e51ee0b1946d83ae0462a0ac21700c54f8e29a8217019d4db60418cbca4f71a6c8f7d10f1cd23de20c1c589071a047a041c0630306020c26b84d923de2b9c7608c54a3df2b9c8f784d909ae12cc760927aa3df136434f853709ae47bc00b804b00aa397417f947aa3df1a7c7a68ec12092032c92f84b3042e50846358adf186e2b6c17f85b724620924850819903ba47bc27b8c5c95a3012c760408380c6060c0418ad0a5cb159c990507983ae02b2041d2e526da376c34c8527007a14d410b92272842017c03982ff065611e423586030c0a093c2d8813f0b4a404430f90790f162274041868122930ab48a4537d802e006c10581c527c54db6972936ca5ef075c97b536d842e45a492f80cb244e01c45d38fd2a6833c5412852e58d3e085c913942100be0bfc9a08547019a077497253418d3e00f442a845300fe04fc124824f03ba11fc90352f78192008c08c83d7048d4b3e448854295a3018c0c18ad116da3152568cad116da1a7c967805529523132967cb6d096649ee7a69049042e489ca10944b18da31ac61b8073065616dc2359053049a1cd40ee8c5c95a32b9c5b6869f15a252a48f7c0cd189a46f6179934095a33d345b68ad095cf005c9134ad18d3e2b9c5684fef8c4e4782568c0cb24be14dc10b91e528420bfc34f90a1159e2b447e94ae78196497c29b8ae70966085ca1082ff29ba187c7f791698e0a1c043014fefa092032c92f8fef02c648c4566945b159616dc17981a709ee2b527f7d227004a14dc8f2821724be093c12481dd1fde0a3414886c50d9e1d1c7b64fef8196497c29b836f07ae43fa573cae515ce43fc9188217244e508416a824f004a0bfc1eb8fef29b9431639a8672a123075c128502f8a6e4312611d23123ca39925b6c04b09de3b020c1c063030613645b64c01a016056404b4b6d9eb630120c1c18319511a1e10b87572122180c3b986432005060e03181830a4e33040668387894e3df20c1c183070e1a7c2a38853106a4c842598ec5197e21142eb866e870f060c031868700e201cc1c38527019a33045858b0703c2085c2df88ad077e48c4611438795e6329401e805f0d3e151c42a845301020ab44298835098e187c011807300e2009400b828d007a1a7c2a38853106a131c31093210dd2215c4508f050fde3b14428822b0966) (ReplayFast.packedGroup 6 0x1e6c3c98eef1e0a0df46fe869b252a1cac07d8d4702c6110440780cd03b2085c12583071f5911062d891251b0216dc3438dfa81f7018c10a82691bfa010c052879b1dde4a543958e310d3611041be87970f5e1e04782868b09821b4406683071c7249741a08343001e0f9403d847f01f603dc1bb945c8da3018c02180a50f363bbc10a82691bfa38c41be868b09ae187c34d88a11e0a0c1ca31914906811a2e02180a50f363bbc94a872b1c6218843128bdf17b608ac3c984b32566447c2b385691bf63d342fa8de7019a0724397880f1b021e1c2d8887b116e17c4308870709f2085c3028a59113e05ec56146878b06199e0ed85f4888308543688c6886fb018c02180a50f363bbc1348215294e018c10a86d104d231a402180a50f2e1ebc3cd87811e0a3bbc0508da91bfa1a6c71883071c72187c1a0800b001e094c156837d29aa351a1bec043028e06bc8908327898203da134c269042a2f845ee86a30d0d03a6074807e84d3018c3688215019609a422080e5064e0b841e083dd07b2028417b89bf136226b43708709117220141be84851b510c9e03182150da209a4193444184d2018c02182150da202943cb8e670f361e0405080cb0a6e199c72e844129460bdc17f82e11da60f841ec8967135a051c07991dd1b1d199e134806300860854052879708a6017c3338da91a8e4de46e0466780c6010c10a86d1014a528c3cd444180c60c9e02180a50f360284a5182f71f96267a134c2150a6e09a41938be117ba2ebc5ee8be10a6e032472e847701b20a421efc0591edd0c9e1348063008602943cd87811dde0284220861f1e6d09a613482150da2018c02180a50f321f543cb87af08a61e6c3c08eef07be0ab41938da91a8e051c0d7807d00be1a2a193c2d5019614dc5718ae10cce3d3c064832700e20a42333cae1044a43321efc26909ae08543688063008602943cc87d50f2e399c3d784530f361e0477780a10196199c6d48be117ba351c0a381af0d16005c012805f00e201f4578913d099237ec2b38d59064e0efc33686a30b5e0cf44ad83df1ee935666d485371e9e07dc11c8337067a1a8c4e44af18c3e1304a47828c8d17051c29b80c91cba07dc17f82e50472002c007807d01ee0cf4855466789ae010c05287971cce1e6c77780cb15c62b8433380710d1613242b38d59064e2bc41df4d598ace2b8406585371e9e4334578c6710e5616bc1ef8f1e8d17135c62c4667808602943cd8eef0a6e397435192d90cbe187c34586710e561daa134c2150da2018c02180a50f2e114c3cd8781014214dc3be861f04d21104156866715e23cc2333c2d50a6e2b8c5708667175f01c48cc82908ccf2b8457180cb0a6e032472e847701b20efa220c0590cce016429b8e5d29760bfca684269842a351c03182150da21df431086252566010c2b48d59014a1e5c22980cb0a6e017c0388269055a0b54798945715c643348b9829084d301c402f8025002e187c052879708a602840658537120e0a341b78c690b2201fc5c180ef04d23d3c1938bae84d3017c052879708a63cc4158859116fa028417c8441085a09a44bd50cd95c6462a6acd2b30ad21df43108625008602943cb84530f361e0429b80c91cba0bfc9fc82e505ce002c12d8c6904d31644798807f17020ae40a1826904423562368cf5b042a1b446d44f9f913203c49144f49897a0984019493d86de047a368c063008602943cd82150da250a46e046d180c6085449e8f491f3e010c052879b1dde0b5c0b384ef014214d47a786d10c3e18b47188e051a9e06bc32f86971de51b4616b804f02ba059c277806b013a197438182a71c0a1b4436984bd04c24654019828b051a11c407182f908823a8a7cfc06b22dd3d262778043014a1e5c733806b21d2348e6918dc09da743246994aa98b3e4ad249ec063008602943cc87d5042a07dc769813f02ce3ebc11c8f9f08fe121410a8de702ce018c035809d044e351c2778043014a1e5c3d78aa91e92187c02782d7299e24f2554c043014a1e5c733879b1dde1324718913d0ace2aa4700493d85ae013c09f84ef0c3e19748c78703232a097c146828b00660ddc220893d098203fa7d7c1af033a088468f4f9f827e3cce0fb8fd104713b4e031806b21d213bc10a8dc1008602943cb8e671a473d448ee4baf85f22eb61c083be95531d0c92385a8908f17140cb45bd8b3e4a7a10acaa909b2085462a8bad00d6085455484d700c6376c5d58ba7175e1a642de8faf108e05b469b8db3012e189c16582df1de63bdc0cc82488b7b365434c80430966348c3cd87930f2e1e54777929d0f5e214c9b385bd28ce36ca2decd95174a2ea403590e9027e059c69b81af008619b42de866e9a473be40518d37033206748b34bad80c62aa410a84d7008602943cd8eef175a3db46d9872b1807189c33842158d3e085256ec74d258a183a43acc03014908560318aa909ae21d410a84d91a46010c052879510a61e6c4508eef0f2612cca258c6d0a924a74718866f0e22189431085d518d616c456e8ad90a6a085ca32860505fe0c243a493e30cfe008c7498ed3111230dc2dc88849a473ccc0314215908e05b404b82ad02da01ac02180a50f363bbc782834105fe39740638537042a0b7c6918bed23362e42513c5270d0121d65138063008602943cd8eef1552136443a8a271552)) (q (ReplayFast.packedGroup 6 0x6bca1e4ef786463712760cfd501b60f7a578c3eb0d6f0ba4007817e87e712941ad41ff87e631a41f981ff0086342c03088cb1ffe3d1c09f879708a6399c04082ad0fd624048908af11a8e2f845ee8dfd1ab21a9c82d853306020e343d886b70dad2bc67ff83350cea44e2480c34f1b511fae4658dc087e707fc02184b307e6232c5788529175e1df495980a5253e240430f80f10d2e213c2d885d3189a0b441b084ab0932196456d8c6d18d6190c871941910611c2e709850f0c8639ac2cf90e287e70cd402184b311962bc4294806107e63ffc7a392b312021c2c1e8879301e20a4c15d8e1f109e1fac05e85d30b2e08c43074af1919607fc0218baf2566159c6788b271646343c16886a706c214cc3ab86911c26143c3218e6b1e4e167ca2941ff95e231a417f834f066a342c03088cb1e8e1e4c3cb8e1f08a64b1c6d48bdf17b607fc1008e5f04b64402578c2ff00862bc48b38c1895e30bfc1a7833500860fcc4659257014a187c3cd87970f02114c6788ce5164a2c8416882e505ce002c12d912100fe333c0a292f71cbe0f9c6804ab1825e05ca1f9c0430a523f1c052434f87e6508404c83f306460c6c57884d7069e0b443588f1f156243fc26c8adb201a4c6a558c3ab1e550d3e1f982ff15e2135c0218ec1055a3c7c1a78ab117322e5c77b4ab18c4e43249f0920a869f0d3c1a3832309b22ac48068ef6956312fc36286d315d22b3c31c86990c4e2ac277bc2db26353b0657884d7097e12bc358910695e302641f98af10d4e419402f83230196415c02184af21060ab416882db1d821c2c8668ace9d834b1477b4af187e62bc41f98ec10952232c5d054578d620d82760c3f31d825082a1fc1c10352361a760cec107e62bc625782d10086489c10b8017049a12a40cc8af1299d3b0685582ff0fda0fcc7608b9709514c6e257931a9d831a64760543385a21ac41b1504183864102225c72b08954c2e176941ea1ff2f74254d421063e085c8b4922700e614d4254503787a64c2a254d23121fe12a481b542f944e228442b93d6a82b189c50154138c4e429a9fcc2ff1f094f7e41c8e8701fd4e6631c865ca3271bd48c9538d8c3e44b2863d0c7221d4df609f80fea1bb018486e53798e02384a9b6c1f702fd1bae37593d69e130e247845351805a0074090504181b64102784cf09267d4cce00d942ea19b189c724883b0fbe1e0486490cd2415225e31388971c914c7e0dd80a89fff3d1c7ff9140a5ef0bb4a0952e990a63b148cc52d5859e42ba962c7010ee54a7e29492049e3f1ad42aa4d238c3e44f2638c1bb01e6102c03f800b22b50fce04c8c711a460fcc3588f1f09ae15546278627095e010c052879b1dde1102935c2091c053c7e4658c4c87e731c469186b1095e3c7c26b83f3008602943cd8eef24d5466634c866ea31f1a643365107a2e61dd21f9c6b1095e010c05287971cce0fcc16487730e021d646268adb23ba48c47a84f1f98e2348c02188cb217a2ebc6294c718132441c691918f0d62135c2aa8c1923322b8c5708f1f008631c493dc52b062a3e1278fc6b109ae12bc97482d120b63c7c3b9865f0e721d6432186d7246215cc2d75199895e135c021919905a21ac402180a50f363bbc3ba86610e56187c339869918d9466616883f3895e02943cd8eef07e5463e04c918e8b9b17340cb518fa20e348c8cc918ea4d731b434c866f24bf1cac3ba519989ae0b4435884af06c60d8417682ff233215540218c6f1bce435439a81c1187202a43cd87971dde1e043d7867105ca422410784c1001e42c46145199895e0b44358836105fe010c8b3518f9a4630628b3c5291f0b3e14052508b8e2a422a889d26b0a8d441e04c86b11eee348c88390bd008602943c98e1f0f361e048a48c71062a0b942959112a293010c5d78c6ca1c307049994d23a1564524870916700c2136426b86b1095e010c25f8f470f2e114c733877522e60ab403e813f1a4545ce30b86ed0cc1459e2578f470f363bbc8c750e1a292136426b919921561ac425780431a22459c8b988931cce132483d856721c23342910c6330de20a228dec56723e1466625790ab008602943cd8eef2292135c26c919922e50fce78f83f325b1466603084d7008602943cb84530f363bbc35884af25d212fc8c787730eea185c156807d027e16bc2d685ed0bfa092a30bc6610cbe185c31c518f89ae1ac4168877507e619828c5c61f0ce145ce35887750e5619c48b3c61f0c4e19841688cf2a293010c0529107217a1e5c229804300c201fc04088cb21560cd4030879510a61e5c22987931c3e44e429493d7017a413c5f58bef27bd44e6030879708a61e4c70f8bdb17be37f429580bd209e049423183171cbd441e85e8043014a1e5442990ab1a164f5c68750d587d606a49a89106a19b0ab49cc50ab8d623dda808c2ff03ee02ea2a9c50309f6154a75ec5890b5d1bf62c08ebc8df71bec37e867e9fa71abc3304fcb871251ba7d6c4951eeb1d6c3b94f6f8d5e3f4a798c1cf28fd3b4e34c90109ab3010c263931f0c3e53d25d7c6990a4e4812578c0a90c3e44e2561c72b1e99296600782532441256e3a182f8913f0fac9a846d183ce17d2345c1cf1c1d08560f392d480c708540318dd68d0f059c8744441a1aa1dd21bec4a704d3071c12540fb88562202031c26900c6085402184b3014a) (q (ReplayFast.packedGroup 6 0x50ee338826d082648aa9e5c3eb2455495600782eaa30b148404e91c30b8a074c8c2511589d249527c9d0fb21bd3dbe0e8884c81071ac404142bb87a60aea7aec7350bd12e361f5819f1f252d6637883968cb73dbc32d4b0380a2445232dc06b27d20264a1d865b16e62d64a5d8b0296b350ec32d8b8d00d6010429a942d1eba2d6417f819d279553a60e59096946b0de41f58a34a877196c035809d28762f2ca72c4b900a23c42713c2ff1c4d51d62db934b28e953762728ecc9dc307dc77054d580a213948ca8090a9a301140d8837901e9532e1bc826c9c2b06ec1bc8e150151531e448918ea9870bc4a63465ba976196aa1bd00902fd196e32d806b15f30b74747465ba86e196c0278af915ee50ea8f2c53523c950dea1b94bb85ba532aa1dc2dd09de50ec04b543785ba196ca7284d7012e05c4a1b4bb380922ecaa5bc04f1ebd50de5858b07286d52b664e860b197d52ae277865ea9531b2413154a79cce13223eece870fb9529616e91d4a94711b41b0549d834635da134c20b04d1348638285aa905f20bc0d481c11a4146d634b91b48cb7196c0745457835e3bca9e5c0a91c4f389c8645381801e09b285dc73d270138ae75289bc8cb7135c16e80971c5612fc9e590bb06360c7c9cc91950d8a1b4c70286390d62196a9ccc7030d7a1b249cc50bba176129416e9456a91f06dc6a650bb89ae38aca4786b105ba028485d548f89ae0b749e5831b0d62513e7988f2a984b513c61981a31849522e0308590a8df3a1c9bec2cf120e0a24837837726f9464e8c98286a16314ac86e42cd859a0b041df501f83f6407c9924f7ba21e20e4743856b1ef6034c0fb90b08e3b1c7415283bea8a70e9ca29545d8d663fcaa0fc3eb283d514e1d28332a83f13cc7b253ab83b2128c1284ea19e8e010c0ff8ea0a6af4ab489c535583f64c9298dc1671f95453e277914ea5774d5405e4e2d80c24aac29492c1017e0ab471652579ebe39ac1b15167844622b28a4c61f2811450e798806f1e5544e61df8eff06c2441e2378690a1ff13bc9ab50cd9c360b9a85dc2fb06b93bfe18e8efe927b0dd449e477d8d2e0d82074c0e90efa187c85d4f3b85da3cea85dc2dd0d625022841c1cd20d5403624890209fab12943ba4fd3808649ea7d7c4a51ef93dbe2778e2a9ebf0dbc1b982869e771294a194f318e06197a78dc4eb25fd37862528de09dff0c841df43df8d6614c478d40e98efa187c1ef82d11dfe03a278fc1fb15e13bfe2748fd29def380c1ae43df92020cd402183df1dee189c72482570fda280c41d883d29b239143c080f105260f1417480a9057e117420a8713033a4eac3f14ef7920231321efc90107bd392ea0b8e4a9d8714c47614ec19c06198272fcf5f1ab6450c7984e4b8fd60a32480c0e9008602943cb845309d24acc2b3877d0c3e3dba3f5c36f1dfd1fa63f482ba83ff02943ca88530f26387c2948fff028b418411892f081d303a463481ff01d224043f58e4b0a6a3d3c07489010fd63b046f382ff008602943cb84530f361e04465833527ee0b94173800b04b60f9c03f814517be397a760c2d1008602943cb87af08a61df430f82ed25ee0a241bb8f1f1a8d392e021877d0c3e02943c98e1d0f2e114c3d7822103ee1e6c3c08e4b05a20bb497b82891f5e0ddca1e8d469c97379c0da8af11b011fae07487ea920303a44804c7185da4cfa2bbc6b10cb103a607488cb0aee30fe1688c4c8aef07fc07491490a6e0c8c7a7914911961df430f8c4d0aee533c00b90648aef0c8c74586a7282e1a9c11280ef8eae03ba1efc34f119630fa074c1ff0086232c5d780e91d820f7c19185371e9e15dc0ff88cb00862ebc05280e91d820b441ef86a706461e643ea87970f5e114c95981f71ab2392c5a08bbd035e051ca1e8c710471392e0ff88cb00862ebc05280e91d820b4492b861f07be1a9c19185770f361e043c98e1d282e356433081f7097e0884725900d1a3a1ed485d8d829c971a9ca0b83350142202485d85229ab30bb41f94577a4ae187c0ff88cb00862ebc05280e91d820b441ef86a7282e0c8c74585370f2e399c02c94cf0aee4634067802500e2420a2bbc38502d235621efc2d1008602943cc87d50f2e1ebc22987931c3a1e6c3c08baf2566159c92b861f0a6a1ac42bb83df1a9606bc0a39121287a017c1bb80cf051207dc176823918e237aa1efc53517da2fc497b80d91bd6392c067802300e60f7c7358f75077d392e0fb8221201a36122bbcbed17e202943cb84530f361e0417f831b063e0b9400591211a9615dc06c8e4a9d83371477b85370d4e1d5c3488e130a1e190c79387570d4e2e445ca822501df39ac3b940e9808602943cb84530f36208c3c08335175e1e4c959856724ae1884312861f119607fc1a784b31b1a36b45ba8b7905a20c8c29b86a71d163b0469485691e76033c00b802500be241c146808125c203a4176837707a2050c077825b1b3e0aec72f87e307ce1e1c39784209e77010c5d780a5069e232c6c68dad06461e4c70e879b0f02495c0fb8fd51b3e403479d4fd59a522dec5bb861f05da507c144835b1faa10dc75a8d5703464aea760c53706462dec5bb8e1d00b24bdc6cf8ec1019e008c012807107be420e14683bf071a1d8418094c29d832dec5bb81f7201a3b046ab4e8b80e63a2a806c1a915e13f1e35886609e3f) (ReplayFast.packedGroup 6 0x2e9c32d83a307620dc4072817301d64ffc73082f1247e0dc41b78969028e25ac4b68bbd06f20fac5a7496986e20dbc5668acf15aa23861bc878b87d62732075c65b07620e8c072817312de419402f832301d62b6a171c62713b903ae0a3896917960dc40a3896d11c20dbc4b5803909b24b843c58835257e03ac171801492df0dc491f896f03ee196c1d183b106e24cf45f68b5d1e7205cc5a0814712da0fac5de927f05e22f9473087b517953ce62938f8717ca1a6479c496f97da149c29a8f4f0d3225bc7c3939317c925be99e865b07460ec40b98b41028e25bc1a58966a727014ca618b5d28ea2ef299ec65b15b54ba60e9874ca47f172c9c94fd980d65392795c1f718e7172c0cb4ac58dce355255fc0d321b521262e581d128691d362e294348e5f07a4290939e8d170dc41b7840f08322afa032c65b00ca3f64345872f27fa52b434c852727fa32fc9b388590fae215422988531d8a2c2c32d8c050cea161ca9c861f0c6a19ac652803b0d6248fc2f08ac48e5f30145828b090d32149c65b84b309b200f45d98547194a214c42b82d11d8a1efc3f788351142131c262861f0c4a188497b8cb1108a156c33792e90e5e2214413857711ae212431d819f15e219fc0fe874c8d171a64293865b0d163cac9fe8c6b036e3c749b38c5d10a6214499e8795186e31cc05153fd8d32149c77d84d70a8e2244aa14f2b8d161a642938f2b27fa5042a1ec19d1b055046a9c861f0c6a370c72ad229120338648c7468b8d32149c32d890118c603a402184d70d165044635468b81b2196c56d868b0b0630dc0ce80a30f363bbc3589199231e1cac30f876b0eb63952480c6990a4e19d4795803720e22f3c6f8868b1af6067483487970f321e5422987d510a6151c26b858312014ff677d84d72a153ce60d08f38a7cf003494e507189b203a27ecccbd0cb631a401b8be100ca19d48388de7267a36040ce80a30f2e1e6422987d51fb248fe2c384e312013f6665e90711bce4cf46c0819d0cea3f62838ccbd0cb631a401b8675036a028c3cd8eef1fb241c46fd87352a8941c62c690670a3a406e2df91469fb3196c6348cbd006e028c3cc87d50f2e399c2298be11bde552426b89010ace4774264951d1b81240635885350b5216bc09f890103ee17f47ec82389ebb223c436866d0bc6187c2b384d29c2b036c1fd94bc8fd306e47ae42258e563c8a032c65b00ca1fa42938699044a309c6028ef92a2a1e6c3ca8c6b1dde214c9eb84d7187d08963f480650a6a08946418e15197e52b40d981470d32149c9b388590fae08ec0fb885508a600e4585867509c6240270ac225010b2c1c5858084844b149c34c8f2b044a38546a44f2ba47e48da70ac0371bc314742df857f22fe3e2c39581991e1d089629a80370d32149c33a865b028e3be40d795150f361e5c3ca8eef08a6214c2a384d7187e2fa45f286b112020884113822503da380c5008f2b074e05ca61fc51d0afe30fc8bf4c73800e538261fd01b25dd1fa632d8c691a8e32f40328be11df21e5c22987931c3a00e40a3867509c61fa42928c3f12031ac44804c3f83ee08849f38d808fd33be43cb84530f2606bc01c8147187e14d42718bdd17c219d435880851bf643843f48de701923eb403980711c063caa61fc53509c62f745f086750d2e02146fd87e91203032402f807300fa0ab479547e983ee088483a8d80810b138c63940659bc2196c0328c630cb6309c34c865b180a03a40d784d71de6187c3138c3f1f8d01966f086990a4e01946a18cb71df206bc3cd87951dde2284429854709ae1ac4779866f0c3e1cac83840658d32149c32d83350966136401e89011766151c5848c8310a61ed441a8cbf2642131c2b3856f0ad2188442280650362066c6589491191d019634c85270a8e21542298853010e3b140328711233101962c88065028e0214a1e93fd0fd1101e20380f5098210643384de18cb6529c6348d47197a37bc6e081af0c4e3bcc77c913d0d2e1e5c6fd87af1c2a37846f34e15806e051c31394d1001e3852a53c65b18d20b4432d954b09ae19d46a38cbd1bde2f8404194a6aa97196caa4ccbd120237ba404c61f1012382aaa2d5450ce1551ea708850aa8b187ca9c5483a90619b2aa1d0672a83187c8c744c38c3e130aa9fc0a70f363bbca9ec083231d54ee31a953980b6161c27184d2aa6f016417682d107120484016933eaa3b187ca8e553580a6530aa99c5d723313d7e1688f5e8fc31f84136553185e23982a97c88511721c1a885c61f22154ba634c860b0e6a4ba42a1552d89561dd2a95c735233154a626b93d2aa4f159c98a55258ace138c98a4e7187b639c23f4c3c50fd1548e1108604aa43135c80754a781d2135c02186b11e560ee41d381730b5e3be42b394a70f2d547e2cd8592aa3b0b447e351e78a6a479a904c5cb04424822a8dc0e12299546626b8fc6aa2f138c7e355158c164cdaa88c2d10d625442a89c6352639544631a84e30cc1543e3588de0aa1b14742bf931d203645faa85c037175d31ce28e857f18e5542600d914ca9073bbca4155078e561294a82c6b10ee931ce98e917f0c6218ac2d4873918e5540630f931ca9ff1a642c8920f265141c63b590710cad53e63c093caa6b7034c1f5922b0fe21fcc3d787c31f224d6ca6854f584425072a76c97926ba258aa5dc0db2979)))) (q (q (ReplayFast.packedGroup 6 0x3ac19a85e50f6a23ac4b283ad07462e444b484b1066a0ebc1d6832906e22c8c5de869f0a520c147de8ab926ce2d749748be492d3012c1b9836f05e63bb24b2c04b01360e8c1b8836f00d63c4c78893030162140c47f88f91eb2535c482840b00c62e2c9b28bb691d717945e580eb066a14e4031869f21420c1459147b58bca03ac19a85390f6a23ac5678ad700c61a7c56488ed860a4282475c0eb0bca1ed419a853911da2e2c26c806311d523b62f280eb10922f2a475cb1d25b61a7c182924c9093136457947cf882e29b23dac0eb066a0eb41d187cf0962179436786c506e221245b88bb7090a275c3da874725d20fac5ab4849875e0ec404d805510923c4407583350a72018c03a484981d60cd41d683a30f9e12c41b8836f11fe23e4482840b17791f3e02a836f06e60bcc143828f01d61944204826506de1a7c4f98ea913a51a2e0318bca8bcb0dcc1b780570f9e17941798635051d179607583350f9e17941d783ad07621a2c0358329109208a44758b6b163a2d3c18281fb132123ae34580eb0bca01ac02f8b230a520c1474b87d99c364322345cb7701d60cd45c883a3075e0b8456d80eb07620e8c3e7868b02e60ad45a0814712c91a2e0f1868a8f9f2ef40758b77066a0eb41d184b100ae147c36786c5090a398484b87b505ea1d1c2f692248f6b0dc41b789cf13ae104c4f3478995d20ad45d046d395b60ad45c8468b8b0e43b21f8c3f105d108ee30f883681d72e9c075823b16ed179604d84b900ae3c4211dc23b16450d562c39314847b214c9368850847708ec11e819d014e179429481fb0f26387c05e805f075a0ec40ba822901421a2c028868b009e013436986c50c721e244c78971132e0d540f58999088e19a44ce47898da61b14345804f0c720dbc4c98997131a099c5c8468b91de23ac78845e5847a07ec11d819d27462b6a22cc4a50e8d08f65ae823d04763f140cc8adb06e20dd479593a2847b08ec11e879308b23f140cc80a688b348a45a7896905da3d4c5a9440789ae0b747e3423d847a387c11d80a10a520dc41ba8b5d013e3f146ad85c5033207545a08197007e3be40fb879b0f2e1e6405e8eef0f5e1f5402f800929ca2f2c07484d717962ef4203813f22ae2e4417d89cc880f101c11c423d9c3e14a41b883750d1608ec02f8be516ba027ca728bcb01d2135c16e8e911f8e348c5a0423b8da61b142f28b07013608ec11e804b08b21e2402f94e51e222e4431c923b17951e2670f852906e20dd4345c0bd03ee31cc5ae445985de25a211ec23b1c3e23b42f28529047a2b945509060847b08ec294823d08b2018456d44599c3e0dc41ba8efa847b1794583809b075e0ec4566823d16ae12e402b92a2847b1ed426c8f38847723b458385e50f121eac3e7885110da116411d8fc516b908ee0cc823b16ce2b940e581d100c22d2c5e18591028e00e426b84d917ae4c547b08567173a0de407f423b96ba4f3c26b860b03320dc41ba81cb03a21f6498a85670bc617a42d8819703ee08ec11e868b15aa051c59d47d98c1614a43ec8b3d26022b2a3ecc60b0fb23ccc7148ad68fb3182c3da856b0fd22b5222cc8ed160e179436786c516ba3f140cc81cb03a21d1c22c8be51682182c43687cf06de1f647998bb704761cd43f480f313a91f66305856b0fd22ef222cc4e527fe1f6470593150c3e159c16e8097027e11645a58bc3173a269612b8995808a532a22cc86d10a21f3c294837106de182c9b3823b0bd2269411f89d113b627bc100840f08b124f617881ee91db2c1c2f292e916b91796294912111da2c3c0d085b71fba182c428886d265617943d68b1291db0eb41d88175045207ec29488ed01a62f942db90db264a003487d48ed813607ec29486cf0d8a0dcc1b8836f06ea24f402588ef11da26544c9803300be02f43d08f271696530c3a391eb17853c9e29491d2927b24f45a59233159524f60fd852900a63c9c572860b034216dc7ee87cf10da08ec2f1813f0ace24f2793c05303f614a48308e1f10a248cc95f93d717fe14cc9528f26a57f13648f18bd6a46714a40fd90610f4201842db90db002221128f5c413133944861d683b102ea08a48908b069ebf0bbc02a8f5ea24349fc0fd8371132a0fac5de503590a24caa7eece1f1c3a407a7e2c5cb28692a860fb8aa09e73182c01e8b19166a4f3c919805310a604fc41a92e512793cce1b8837503ee07ec6398b569df73cac05e4aa186e20dd46398b6693bb14cc7e249cd8da61b141b7826506f2189c31c8aa092df0b74a8b496d86e60dbc7ee4969859e52da075cb77174e03ac4b4896d09ae4cf458389cd17ca147477d931d0afe45fc4b78b40939b2c1c29c860b036e48dc3cc8e4f00ca2fb4191948706e216c42db903516b925be30f872b1df23864338496da67a25bc25c809d00b63c4402f8371160e00dca7a8b5d033a41a43cb845300fe04fc4b6496fa67a2c1c5a08ef9035e051c890879900be1f544b78bed06463ccc706496f8a7201924b5cbcb09b22b6a4b4c0eb174e2f2c583865b20e22b6a171c6ab094a41da075cba706e225bc832801701d625a491f8b410d9e1b147c394c30e8e2ef417183eb16b90b8e36986c506e226bc4f182ef0e6a18e45eb82e3173925a64b48ba71cc20bc428f916512d525b61b7837523d525ae84b919d03dd25a61b8923e81d7) (q (ReplayFast.packedGroup 6 0x367c6f58787266220fc6e6913309b5373e34c869f0e56182c7b68dcf2662368a801c6a31efa16b4a49900285330a6401955498cf6119438488d30ea1551616b90feaa87161c8eb551d8c4e43d29c0c56b251d42be9c080fca0530a6c1984f7b8dee0a3a181c1a71ef50b6648080a6858f05b485782d9058e40a410c8302a05342bc0b69169049e40a424b80910b7a3fb2a8ac75b08ee1812921c4ff2485541601d807c95e31efc3f78af08c3336e41f58d6084c7186413154f59d8a19c2a72c2570ce21d3c174541580925052365c6bf0d9618e2a71ce7d0802036c2e79182874b0ecc1d282e093531cd44d44f1b8a363c6a43bceed10ed535e29491eb279d40d694e9034a997145c26e92fea3bf015c99e851f0a66477aa61d4c726553d963d88f648a9b14b42a654bd8c4e3952a5cc097012601bc8ca51df8972477c8be533d89fe4cf2137c26f00f603d295bd2b71dd50f661ec93ae8917123c1cc848a8a0f141428387289d4f1b8475392b894cf115c22a8a66a96f147c981458d8a3a163269fc1b7035e34fa562c41315893bee93f8efa9d170b14745418380b2060aa56c24129ad3fde2958ff688930774224502d81b640b24b6c05d12d9529e28c92fe848f08641235491802e470a9dac3d327692dfe0758b7ea307027c8c14fa580923e928dcc0392371041e02c8106a377143c8dd54878ff20d02a3dc0510c6a0b5c2698289278a3c92a3ac6351dcd51b6030942b862a4b7a848c4af02c64242a08c5bf24b14a6627e8600a25312b48944a278d32289a3e5c5330f9505460a8879b0f2a159c77788532531500e3b0849708f94ff609f90e8a72713bca024f6189ce3d828f5c85323d62142811ce6b2045483e2a3920f22814d16271865ea67b19948be53339e464cc63959325895e5412989c1d721d54c06294869f1f7a151a77bd06500e20c8c35388ab1ded4bae838806283ff00dc0ff5241a0ca032c92052e589b22eca4e4c6af13914b6e8c59046a003016c80051cb8a56472a7f0cfe10f494b5626e93d29f57058c7d5511780a2445a960c4ed21e53dee0238f7aa197006c86552bf937a270433489b8a54b538c14552a38036008c049401d804a007404952899eb20caa93ac627227949b62358477049d43d602190f50991400626e8587200138562e78e14a477187c988522d860a3e12899d133244b004c71c51eb8f7e387c80f512780d650b2890c0430966449a2c6c58d249144460f18e6ca1f750b4110923f00e64bac7a750ed8d363de2872d39b11a64ae2846c5bf21c61d5c2cd88b50ed53f367e68f64a0db1a7c821d3672027214c7fdcec51ef1386670c938a9fbb1a7429385489fb307449b14fc183ae425a098c12526624c4a097c12f02620322646ccb31902069c6464189826a062408490e49ecb12e428e90c29eb3397423b80c89e7306ac05145638a364f3209bc563026e038a799c05520253bee0e985c50a423d2c2fb940326653bb63e387f71ec939d60758bd09c8f010494f4b6993223cac4b584d725aa03aa4c8c9911c8e2c74075834f1e562c7a4c8c0eb069e391c73a89910d322e847958bd8932314a41ba92c11322214c18a8efb1dda2da2795c05d05a225b277dc7950a5202940538007033241b2776c795014a001c9164e479c8e1a5c34c8eed16453bd60fb88b09ddb010405287991c9e03ac1a78e7517b212bc77692d317fe263c04c84e316d22ba43ba85b703563ffc3958ffb0bcd3bb602080a50f2e1ebc07586cf0d8a0dbc1ba8bc71dda1dd43a3851d25c6274c5a68b6903760de4069904301f93bb63ba8199178e03ac36786c506de0dd43a385ed25c6274c5a68b6906f2034c07a813f1d43138c2d74e75a17a03aa723c041253e2c8a5b5c1db02c62daa713c36f06ea3aea691c0051c712f0e294904e96ef01347234b6b8b0604724c7c5cb06e20dd44c74acd86de0dd4029946c957303ac550c36f06ea014ca3d49f386e60dbc02c828c93cf136497e921b2125275615a8e5a93a707243a649d18b6e1eb42f349cfa56627362b389cb82da42322f2cbbd17222d042f28b5c938b196c031444986e20dbc1788448933b034c9a2499386f20fac59a4449894611224c7c20f032d23867c083408bcb0dc41b788e081d703ac19a8539131e018c1b9836f0d3e17944ce89971716013c4c9879b1dde0b5ca5c4993931e26742f280eb066a14e403189971716345c2858b711326029c9428199286a2d5a4cec0eb13260cd429c898f00c60dbc1ba899d10a61e5405392011e8e02940cc8acb15ae00d44cfc5870241267607583350a72264c34f898f00c6267473a89c516ee2b6c77a8f5717ca1cac2df8fc0933b135c2f28993131e0dc44e28b77172248fc807863516ba2f94303819d0c1616dca1545e58bca03ac19a899d074609941d782e10da60bdc4cf49c581d60cd429c868b131d2676075899324521e6c777869f1f2a264c07583350a72263c031899716e226740358535019e08845ab819d22222f624cec9931c4e48a24cccf051fbd265e04e8fd893271794583498f964603ac182898e93234934000929e931f03ac19a85e5075e0eb4194836f138a26ac17c840905ee099475489ca92d30c1c4b4408d811a022401949719c0e197a4b4c305166525962948eb291d7182c02392890ad613cc93a47b589b23a822f2cb770a72) (ReplayFast.packedGroup 6 0x173c081827727ba0d441a691330cb109deab485a5025613f427c827700e6557c2ff4277825613fc27c827708d60d44152827f255a0cca13bcc8d053a099413b83d9066a4f14ab7429d84ee0f6c1b7941b07221af473582a90aed09fe23582a50fd509deab4812b191a4f141a9856505a24ec42fa84e309d2148a081c3db02061b0a139c2432ac104ae06295690b4a0f6c1c886bd06de39ac24c941b16e63234aba83d91c0615dc74f82a305f624d2062c265191a0f6419a93c502560314168827e818b09dc5b981630d7e040c6469561013a03141ed836f053a4f74139825f1cd61ac4a0b4277818a2dccab485a5025609940818c8d07b20cd49e282d104fe09dc497829d04be156213bc351226619644728276818b0b441328c8d07b20cd49e280c515fe241a062cb7302c6040c0888c8d0d7e0f6c8e8836906a20a9492b9169018a55821b4d3c507b2323413283688ab3557c3014369866a55ba13fc931128209fc36f9133206e0a544a2427f927224c458a894082572dcc64683d9278a0f6c51e812b0dd2291c8e88a28825732341ec95690b4a2904095955f14a21afc51c93c5147a09fc2368a0b0216219c46d939a84ff0f6435f8c8d2ad228e4095955f14a21c5c52285a514820da49e28a3d0ab21bfc4a5894902c6040c07283db0fd61c0c9cd8a4911ae236442e888510ca4c24309810b0bb6291c5058a4f23a24f7413f9561018a1da41ae412b87b21afc64695691472252c4a493c5147a16945208a4502c6040c072825f053a01ccab08a0b0256042c43388db273629443b28a4f0dca176c431492f927e25244978b15126d32362e78245021a07bc0f5935d1773148444d4af587b63ab22e7c09f0d7e0f6c1b78b73020604349e48d5b032a090c23695610a16173c57a8e6b1c0601cc15193dd0aed2bd635886bd0e022bd25b9d56907b612bcab14aff869255ba1ecc6b107b1159687580ad02224d72288c25f05150f661ec8c8d0dea159436387010a222bd63a3876a8a230f6c1ec8c8d28361bd41c985650776040c31a8511033255a426b93c51f0e40ec92192ad095e2bfc13b808b09d201d457a80e9177206d45b94aff89f6142c2f9456586de0f6c1ec8c8d283618b437a8aff1f1a0e4c081956903324f142d285f50aca4d8257fc3db07b2323437a83932836040c0cc86bf02c647da1eccaff03321afc9e283db06de0b441ec935d0722044435e85f5015a3ae47014c8d8cb2559c57fc4af15fd2c460b1882f9622323441781bd293932365888c8c95ff0664ab486bf278a0f6c57f84fd1c960654081935d1d6a05cc875828309d63b9c2fa85229c972bfc27f84fb09f20d5c1a9851103320f6c1b78e4b191243ac9ae941b0722505c3608659054644e43224e4b95fe13ec27c835706920d4c28881992ad24f141ed85f51ce24ebc088828304ea0a7404586590546392c03a846d1e9d2bfe0cc957315fe55d4a3f8c88aaeb43ac736935ca8ff55cc0cc93c50be92bfe0cc93c528fe55a41ed8aff2ac713bc0b94aff83321afc1ed836f020639b475c8aff2ac61faaab9c1990d7e1bc475a81032ae6356c0ca85cf0e8d55ce0cc83db275e43ac13a82831d6a1bc41ab83530a224f141b78c89282e17cc921850b1f1a18741518e6a8a231444280809f013606649e285f3095e3222ab8c293206d55be4b9898112ee261c58ac293162955b6381865caad7191432e55698d6255a2ab1d3c9032a090cab195608f7b1ef46f35569aad21bd435e836f0cc21264701556987b60e4416886610cbe0a0cab3d13306b95596380876a94130fac0fd8a08a3ef43ac8fb55638a0a36828fbd1f719115586236906aaabf1c0423787eaa26711ac38182a70fd541ae8fb82289d7311b424b93c919113ab6122810d02e52f1635e816307252dbe08681f4908f07d442381ea96232c445b78c7d035a321a5b7c1a51d712c460dd882e8d870e4c36180e285470a8c154829c910317842ef89e885770aec36d8b108d7f0f6c23486bf096211d444086b10ed52c5636f903696233ab43834af595ea019458a4aff96de2bd458881b915fd2dbe5b78bc5036a2e125b7c1b703822dba35fc243048a1afc234913320d639f2899c5050a1644caaaec46908014bb603992ecaab701cc18d80c69fcf1c7c7f346bf87b611a41c986bf08015566aab89830bb62602aabc98913d617744f85555807e438251fc735037e15ac51f5553944a28ac2ed8a22a7bb09dca0d429d82224f7214cc29d0531554638b8ee3060e1d2aa93c4d72a4d41ce0b69072a3ab05b48ea554f8136477aaa5c4ef2a9555363328514aa97402ca5c54e3a0164a82a63d4c727ad4e3e2df81df1f15480e3959198a26713f4a71508f8a5a4c627ddd237036e3eea793c5291f7a4a6a6f2c52903f6436c05e80111e4e1e826e7c7ef244a21124a3c04b0161248e29b806b019602440498f59025e4e3a0b5d08f124613bc62e879510a6248c26b93d709c6182c0b590711b3a42f46f24923924605ae3ca88530f363bbc6e6869f005605ac33749238b6e06ac49186b1066a1e5442987991c9e1e4c30580a102ea1744901816b0bce159c2d78d9f1bd6058c34c929d03e6251a491c60b1efa12bc6cf416b82d616dc491908e82d71cac30581ab0b6e12cc00384b7096a028c3cd87930f0238746e7816b0a8e3db43968731177e))) (q (ReplayFast.packedGroup 6 0x1d9c46493a1151d2056542876914322a3456285df15151d361b78a6f094e20520bcc0eb04560dc41b781790e9a29b240acbc7075e0eb41b78307065629923a6c45514e60f3c9de848882f311fc075822b0786278422a8489105a20a44158ecb117620547718879257205e43b189da82f31a8c1d783ad07460ec41b8836f089a2f1c29389e91ffa2b143a6894d14362d4c0bc905293d32a3438993b313c63bac0d38a0c93c71b9c1bd826505e9278623f80eb04560ebc1d683a307620dc41b78a5f14262784540844d13d2278c7fe49e988fe0dc4075822b13c20dc41b7844d14fe3aa41328f2d0a420bf24f1c3710bbe29f24f0c3c30ec62a0c53f8eb124a1276e9cd8a8e8f9f0dc41b789db081a1f3a4edc37106de28442058a1293b3177c39b49a3950a1d8c37082a51511266e1b8836f0ece1da45488a8114ea4394546498d86e20dbc537841314f1262e1b8836f1f5226061b8836f081e106453649498cda3b3c74b49459c364b7a49fc0a52452010c5c54939938a265c5e849379cea11245db493583ba425a498c055299d220601d881f856a0aca2f0d0971cc24f6c2f0480b963e25b458e46ff8a5248b22f0c1dd05e910de3cd892f1dde159c40f8672884b0c14595439588c6049440542778fde095c00ac845002a05f60be82e884e713642f0411580c24b9a045c08b086a10dc13983db110205cc08a8425087209dc4da8975138226bc4df86df1ee61bfa139c2731c4a0e52139c3db0116125421b842506de008c035902104e645a2497c04309933b7c2644395872a0f6c0b38e9a91cb1ca47db48db8b9652ea453d3b507a6229a454cdab287a32fa433c04720f615ac9ef4285850a22a46498c8703363282372c53502210e56433811501160f6c372808b086a219c37b85a707290b0e02782c291a7015405648a991a622a463f48d38366068463e48d1834e322a467c04b0159031e236846b018d1afe1678576872b0f6c0b386bf0729219e0458439086e09dc21a8425081226e44e089bf10ce1b8c7b94881894e022a2f0c529241d1776aa985e10bba2aba2f0c5e10bbe2aaa2eec5dd1559219e4e089af137e1b6c6aa481990321982431ca9b09822a6240cce110cad1b96253817285870b0c2884561826e038c2b085a88d7f0b5c2bbc90702310fd61dd8da0853b523c6954277853a5562088c0730191031626c9444811703141ed808b076612c40888163058a4d72088c3db018a022c1d984b10222058c75a4177923623dc19c88f082231afc2bb817713c61afc4f082770d7e04444d143998e1e119c56e41118d7e276c06283db01160ecc258822b0bc21b0408841778aee0f6c062808b076612c413b82431032178437284150e261bfc46788c9117620541cc8177018a0f6c04583b30962090c4cd439988be0fd20bbc11125920e647758177131920664f882770aee03141ed808b076612c40b180c507b6022c1d984b104560e4c36c85dd0d8627da2bbd3c513d60f6c062808b076612c412293c50bea27a413b83db018a022c1d984b1048a090c35f93c50bbe15dc52b8ac108be05dc20a87131dd635dc40c93c911a20e4c36c86fe8aef09dc2ef83db018a022c1d984b104861afc9e286db10c615da432c4672749218e2ef86db278222e443c89d90dff10546aa457794aa29ec22f8177082a1c4c95b8d5484ef0f6c062808b076612c412293c513020f6c062808b076612c4122827713061cac2bb822b0bb6261c361c7070d833e243074277818a022c35f827684ff1b7c152427787b60ecc2588245278a26243b286c30dfd02ae7c48610811702ac045827704fe4f1436086c393021b7c4c346c18156022c13b827f2abe1afc36086c28e2f0a642a640c780d6031a360c6c112f51b0e13f80ab011609dcaaf86bf0d8628e237fc97b0d87261c360c2a51315173e9d088b68aef1b7c3728a4e8acb3b8c9cd4277848a4eb2045d3c50116148413b844522fd09de0458f871ce104461e992c881170dbc13b83b71e2a022c08880ab08da557c0868559853202ba081c2a30db9022e1ed80ab06de09dc1db8f15021a040c9ae81730ab213ec2b280550136022c0198275015915969ae83db07261bd43608055015a09e496c956a8ab34d741ecc055015d043608681ee86a300ac83640ab84ee11b406286bf06a213f40c981971d6e043457a86f526ba02ac17c83d8815702ac1ecc2d722590d4613b846d0d7e4f141a88245088a043457a935d009e0f645b7856509de15622b2c279016115669518c7287b317142f843518d7e09dc2368ea2854b1c1c151c8d3273509fe0cc827708da09fcaaf80c50d7e4f1415182a527920d4464485f5248640ec3b4869105f20f642ac856506d2322c0da8d528acb32540da8d5c8ab3067c0d48c9706d2328a1eccdcd06d235e46d1819d19690da634d830715390d4613b846d054a557c14c81991cd90a96151827708da557c35f82a4866742e4005909c8553140c2858604854b4d741ed8173009e06647388ea3053202bc41742a3893609da14ec1991102555a14cc4f909fa181213bc3db018a09da13fc0c507b611ac13bc4b1178a1faa095c32922de0caa062c12b0b9e040c27d850107b609dc9ee827f018a4d7408882a3053215da13fd5690b4a1afc64685cf020609fc139855884ff04ac13b84f91cba04ac27d850107b6) (q (ReplayFast.packedGroup 6 0x4a345ee44dfa342549c8d14415960e03ac02b851f015e07147378f5f0892179213bc0d304ae42dc13b877b0f421fc405e817b05d10dce17f942086cb137c28b854d01031ac40404331865650820bcc5a3099d0206357808082630c34295937081032f740bc82ad0d461a5c1d783a30c9a194432a813105c20d94040868b2a722d02040c3730102105402e84d106623c4a20acba317b22c7c293830d00c24dc21b9cae915a62b2418691fd290d020601e92dd01010d9634b86a302f21934328865502620d941d783a305c20eb41d8837300aa516c195896b082a01d40318ba3138e2f6220ac09b06ea2424138408189b202049a6845316662154994437b89b24d321b9c96b17962c1c0238baf17d90d961d7817907461a5c351864d0ca2195409882e10c0e017426884f909fa3c4c19880eb042e180430285a31f410cc61d783b100e904c607582ad075e0eb41b9837106de0dd416b837b0a4e1c541b284b9132e4fd441b8f290662140404682f7160e26bc4dc89ab137626b44df8ab312ce00fc9008f23131e1b8c4b4829701da0f243c98b51026241d45d84365855a0b5c1bd80eb0c323d6c1b28b8715f652f45d1436586ca1d34023841510162baa20ac36524023c8c3cd87931dde3c1445084148e9b2c7c5c593f31601186616b80eb1eaa1d345b686188e9b2e1c5d194131761186636280e50daa03ac7aa859305ae1d340ee81c5075e0eb4198837106de25a417a8a97152a2a4c431861913262eda3a6c6c501ca1b540758f550b26012c04d837306ea02bc27d808d0b5d1c5615682d706f603ac38a87890e9a2a845a0474d86ca1d3457d8aeb1602202e57b87cf8da6466a3c4c063284a2cf23a6c3650e9a24fc3cd87931dde3c144509199082b184c20a474d81d62e1c59c8ba30896189c0cc82d88e2b0b5c1d783ad06e60dbc1ba84b9132e4fd441b8f290662140404682f7160e26ac4b389ad137e25a41e38ea71e3a2ec21bdc0eb17420dec022804100922d345898fc117b10dee5da8fb317b2265c9fa8b330dfe2c4a0bccbdd06f605e2369c527111e21a437d88991002387c1868ff71c820d0c9c4845b27ce4e7438a93268c27149c37d8e1f061a3fdc720834327121c3c22d845da73a4c9a20acb1d23362c7a1bdd1d501d505e63518bdd06f62e9c0bc8697082a11745748ac90c26135c8fe888f0f261b4c9008ac68da7463c30f86d312622b3a369d18f2336187c7058ad68c272b242938fbd27ad117615a845d17422ccc4b6806117b213644b4924c88bb0ad422e950b27ae214c4288ec51c3e463c849861f15d624c458e445d856a136403c880b1c820c343d087a71d8a22848c79199144e1b8c997844d8c2622244358628882b2e9c0bc86d312da1a2a208d3f50f42187c8d6437b97ba2e9c0bc86a30d2e0dcc1b780eb06f64b4c4e984110332076c0ef8b4d16762cd4576841510de0b643ca861f10a64ca426b844d15963ca459e946725962cda226c2b509b22cdc4b68b3c882303ac351869702f22e9c1bd92d306de2dac0758b4d16761054337866d0e56187c20882f91eaa24c456582b5166d105607589d3166a223c44c8e1f01e221bc5768f551596424c15a8b1723662cda1bdc37b16810e664478e5327090dee07583af075a0e8c1d8839915720dec0cc81d903862f1c7fe8afd16a605ac05388df1fb90dee1cc80eb06f6112c20a878888970dbc1ba8b76882b03ac1ba844b082a1cac8cc8eef10ae4ca40b18f2112d5112e5c482b515a910561b8836f094e11321ccc0eb073210540eb8acd06f6057c3c4441597fe3c745894399881203ac1b78399082a2c3c225819905b2187c4f98b9d05fa099c4d6444b8d9e1b14204874706f60bf4208441583ae2b341bd815f173a0ad457243998d9e1b14204874701d61cd47bc888f1e3a0e6407581d703862bbca7084b312a22c044b682fc873310441bd8aa105f90dee02c8e26867f164c51f4179974e1a8c34b86cf0d8a0dbc5ee80eb045605e41bd8409067e099420a82fd03be075c3a3898b0896263439a876704822d2c1bc8a7714e20e64529444b9316266c543441586e20dbc52f8a5d0816104c4cd8a60867f10240cc80eb0d9e1b1419f8ba112da2f6403184151626077c3a389a917fd10564b48e56867f066407583af075a1054183833f15ee25b422e8b00867f102436786c503be1d1c4c5833f0ff63b147bc866d173a187c4984415814e1e6c7778f050cde26041a2437b86f610541838ba112da2f640318968882b03ac1bd8415094e07640ee837106de09941838b13169a0bdc01f844b1e4510561838bc686f70ebc1d6841506f62e244b68bb708bb018c19889a086f71054075822b075e0eb4253832b06e20dbc5348a5b14ce29941e18447091229ac41686e71d960dea20ac0eb075e0eb41328bbd03ba0cac17b8a5a82f305e41b8836f0f9e3a044cd845d08261054508445d86e20dbc536841b142505e61b8836f02f2117453c8a6d14261d9c3b48a8314fe2a0453e870f0dc24ae42ef933888bb05e407586a30d2e1d34415881508ba118419f87fb0fde23245428767151d23268648ea890571da44d1481582f21a8c075874d06e20dbc40a83c925723aa445b88b9100a20ac5308a87089a278a415c6a30d2e129c3b38bc710562a444f18a62905755449c28f81067d20565428815151a) (ReplayFast.packedGroup 6 0xdcc19f826f16e128a61798ee894371a6c369c6d323312866692874d18fe06fc65049e9a42200b40b2474d8e9a34fc4f48cb28e9b349464c457b8b9614d4a91447388da11ac7a7434d869a15ea0c5c18b08e61d323c4c42f0f11284e1228fa694230f741a984b09417115c24349f787ae10d425847b788d610f41a484b08d7313947924599a5a2029a093c3d5024e4ee43db87bb065e230c2cc86b90e11033e8b680ce93eb0f1c9d949f382a6022a4f8c703054e0efa1d4c3a928bd27ae34682a70d2127a60d981b91901278e29491eb0a910f2e22b82930796457a385c6a70eae3df438587ca93c3147c88849dba1260c3429591a493a70c14916800500020b9470d8e96938f012490549bb8aca21ea2abc557053641122a7c7050b59141628284fd0a9d1e2e14d878a9353094ca7b49a19f3e38c24cfd06701ba41fa10ac5830429266e25387748347058c2c38ea080ff03940d781a3007e355c03f899b0b82267c6128c39134230c437f89a9181e018c61a49a9814a1e6c777869f2a1926863a1834f186a15fc7a6499f8b82266c0d781a31aae06ec0cc899f1342379a4cfc99f035e068c04c8d5693471e04915499f9336068c4cf89a300c626a24d0c743094e05b427789a10b5926a601f86ff19b9268e2e081af0346355c0dd819902da13bc76d85ad1ae61d0c25389a1a48e3afa46fc0a511be4a6a4cfc1a31ad904e602884e7027120b64169228933b387c407800d1c8101fe03f81a3133636023a2d1890e8a15cc85d499b89d2529c2e0468b8e564a522e0c1a3037a360a03fc1bd0346360c0d1803f0376066403f868b0b8235cc26c893d253e3362345c5c11ae641c434f8d6a8b832d4c5aa8f8b0b82170c4c0407f835e068c6ab868b00fd2606819931c80ff068c4cd807f034600fc0d78d5703322674052879510a6260458c8cd719b62c6c97e92b30d3e212467185672072335482d8744933b14e40318d7a80ff06bc0d18d57007e066425180a50f2e114c4cd899d133e3cfc09f807f00be41945d78d84933f03a466d499d814a1e4c70f852900c24aec7ff499b89b235ea2bccf8d0af21ec492d49938d3a48124c8c3c91d4d1326021861f0991263e2c986331ef50e961d28f98931b1bc41c9498b83a20bc4774483d852e19f413d47919cce215441e87911066387c71649818a5240924b6c2dd21fd23568e1801b11a925ae2e58190858f13941634277808a09da4b4c5331e811afe16786bf003a025c14386f51d6d259e29483151f0a0014000894505c92546718888f1132387c078894d9c820004052493f85fe46d2444c2b5111124f629c92ea8af70f7414d82e08a0f18d42718606824317243aa85070c09037606e805903ce0e242bd8120926f00f485a92aa8a873d142a149318baa4a52470c8e12709232634f82b291131a6c9b7486f8d3e1b4a1ccc3991c61218e28b88bc905b1e6c3c09384821b241c144810d20dd20ae03088511c3e50aa40ac5371ded202e730893d212d1fb669180a48f1711dca5a45ff8b9217fa3c4c18b07fd1d3621991ec8e2b04fc04b46cf8c3e4df22aac005015114062b3923a82b30564037806d18010566048809305960562224c5290a4e31ea1b9c26f067e0dbc224837316d62cf21b9c33f04de19545d38373160224dc28086cf06f22e2a1b9c26f06ea0cfc1b9865517a22e9c4b5899086e70cfc137844906e64b4c5db4373867e09bc1ba8ad70aaa2c0422489d316ae00e41b990d48d9f0cfc137844913a62d5c1b8836f0f15155619f826f0892274c5ab8655174e0dc41b789370a02077c0d28a35171511265d380810aaa128c3ba833f04de2e9c2aa844916022f5c3678b3d21021e6c77784a30e560cfc137865517a23df48cc8bd88d9f2e9c2aa816327551556137833f17ae19545e88ba701021b3c3628bb70e8e1cd438a8b3d02c62b3458081c1014e1e6c77791990aaa2f6238ac33f04de1cd41ba8ad7037e1c5458090690f2638744c7899d16ad1c5619f826f06de14049a78b8a8dab043c0b9433f867e19560408f768bcb14ac42745019ebe2e9a19fcbdd067e14022aac4af20ed14065d380eb069e2c1a19fcba701d609bc55084491ebe0dd41b88501159e2e2459b84d9067e2d3c1f581a509e22e740ef897a89e30694259873509e2431a19fcb3717121b3c36286d525d207143a3833f173914065d380eb08920dd404082570a022b5426c87ed29b20bfc156924a8a0309bc1ba896b09c3095c3138e49282a391441d8413269110560208f8486eb02047f985e501322e9a137cba704de0d961b280990bc90d9604084e10aa909be1b28ba71e562e445d3841504de2f74795850101d60dd40524619a0364c721bac79b0f020dcc864426f8bca263c5d385e5082a0dbc1ba8bdd04de18649718b5d03462d0230cc19906de0dd432a81ab034618645a5465583320dbc1ba8b67037a2cd430cc05b133d09be5d386550c322f945d3841516d2264428080a30caa1e5c3d7879b0fbe0dbc1ba92e315b62ef45c88b5d16824c7406983790c3e09ba32ac65517ca1a2e2bf851d03c23fe232ac6550e56128c04087748cab10545b4850101461e64727879b1dde26445ae841528a215043374619882a2da4280841513222d742db86cf0ba21b143a3808126620e6c2a089f48bcb03ac5ee4501806e01045674415882a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a443288ef02ee4e6c47f4177924a03b43b38929072a05dc6e689d9085105de1328103072a12e4204817704ce0d34365840282ef11b400f802f07ae0e441c784b114721bdc4f9811a821700c4017801f004e2444132810311e224841e98925072a24143b78e0911de121c47f817714aa042c47a417784ca373421788f4821713ec00f8723085a100c05782fc81db1dd4076810b086a23d2085c10b01da0f5c1b78103072a12f425883b311ca29bc37a9170821723d4081827d02160e540bb82fd11e2249447b826505260aec490417781da09f41eb810b09f639bc1c7839302ee099436c88f72ae2248213ec0ed07ae042c0768103097a23c4492876b12422a3c70382bb0cb20994a0d4177820623c2085c92501da040c13e83d711ea10d48e8866881db03b44928461020609f4285802f11e2248447c93c1117223d443c810b132203940bb8a5b094e10ec21388e9032a23fc14285d1158905de076810b0257246c34f85531bcd042e076810311ea09f40bb846b11f224941ca850d004e140c204834d082623fc23a8789019204ac4f5832c81db0e5433c8265124a248447c80ed11c6042c204834d14aa104c509846911fd042e33c826512422494230810311e223e407688e3276a230c3c288f515160f4c1ca84bd1b9a2644085865f065e1db44828e07141623da197c50b09f600bc52d843b084e23a40ca939f0b81042e08188f1124a24849da88b910ba22dc1978031003e009c017877512221284253810a81db040c4788925276a22dc7718649114e230c3c288b9100a23d41e988f9072a19f46e6899101da051c24789048cfb0e5420482f48cf3040c4788925124223e495c88b71dc6192415d45ab8d3232ba20dc6e106fd0d3649288f9083623a2133c8f111f2099c48b427d91e2246c19e89048207040c492834d11ea09f43344297804e140c14b434d924a040c25e84b9069a1b1431c8668869b19f42d5834d072a11ac081801f004e1c3c329867901211c3e49281030cd110be27d801f085e02bc17b467985361434013850302561f4c956878a8b57040c3b581030b562492306c307062a33ea2d5c5530e02009c018801f005e23dc48d891112421b6c2d5829f12321d5433c8707116e230444385972786245c30685410ca62422306c4bd09762fec30686d70bb629822d5c91b0a1a140c347864b0b550a7e25e829e8cfb040c3ba464d892a0be21bfc3c906fd118637386db12a910a621488e884f300c400f8027005e2414488823711c5040e13c81030ece24a2081c279124a1a8c08184690ca219341ca870f08c240a448c891711ee20f433e888b0e9511861ca895c820709e43288767125211844b0895f0206255a230c65104f21d9c494870f1242245c47f84610f721b724aec0270a0639747ac86a30fa50a5e944832c84f31a8c1ca80270a0609e472e8f590fa509e648282790d4619443268395124a2464490891712ba0f3c38488b7110e0cb447b82971d251be63ad876e84f323d413c8905124a23e413294d312410e561ca8335097a12e449286b105a2248436d870711861e14334863911ea1bd41a9834711f2241447b83c30832282a334c5ab1235192625e839d05260a5454788f7123224a4702867524a50e5649286b11236248436d876b151a238c4b88909072a19242d5c669122d0e5649286b10eea1dac490833511e22a3c54888f70a06009c54688e3093212ac48d93b5116e0f4c37c84b909f64454532850d0062246434782ab0cf22fac1ca85ab11dd2a461a488f4951f12f4149829511ee381c48c4971924223c419a84d71d5e25c414988f6951b24943588775095e12ac2528031005e007c013891111e2246c49093b51172217445b832f0db613ec28191151516042c4848541276a23042cb8a8c8217169c2d2890d121e176c085930911de03945584a8d9bce1cd4306495d897a12e436c86e30db618e44ae45ab8ed61c0425e84bb283216ac7b687550c8a1b5c37986589517007c0138e8e890f1154207848691cb11bc4724181833a06022abc65b0aad2a262729542950f196c62e4a8593164602541c05328e10c961928e8a94cb0cfc5324a81867e2e8a1b6c69928c9039e3ed80e681ab0db406a48038d32200a53fc4ff237529f6273947a91d706cc4754a7b80724fea53cc041175d0196115806494ef00ec6cc49f5a5d251aa4b8c4bd12e103b620488f911ea27d421d80ed11d129d648b890909822432539c4d918d52396286850b076e11a44724a71885e11d252fc031003e1bb452f4a6f8a1a140c536c46b220d29ae05782f894d31bbc2c94a678e021c647db4a6586e639d2531caf10f412986379890c853f0a7c3224677923219dc4944a5f8de20a321cbc6f7072d2976275809294b713ec00f80b1087602ba4f1c60b13c5295e8f5936694ab2414492841911f10f8e91883e294a705b4277929094a315ac95e4181801e002c70e8e1f0301293e29a809d0b925532140c04d039602b213ac275050200ca524c31525851f6617f87d925bd291e6488c85034e330a0a5d263029528660e3820f1d4506060fd81808e9b28643a681b5037206c46434a45a4f241ea520c6fd229928fe19087ca947b1a6c098830d00023962468c05109ca52e2427c4b3109d1e2e1f0878a8b8317044688cac93b31b6c38789d8947311b412084b0946b) (ReplayFast.packedGroup 6 0x138c28395391b5613442b38d29037a13f40c582971b5a43840878011123e3aa407e4297a5b222c43518f7d05aa26f4a56898484fb404c2a3427b84fa09ec6d28e6127fe147c1788d8d1b3e442c12b918f111e224c72987db245626541f58d2926f6355a13dc27d007a136413d82ef25ca363213dc27b1da62ecc30f8d8d11360b4427c89071cb909f664e80371e8e1e6c777828504fa36ac34c91990d6243843958fd51b3d0a167a3879b1dde550213ec93d263a369213dc27b16f609e418f831b1cc2369401e84d904fa3634769861f261e47943f5943284fb39849728da484f70c8c13c944105fe0d2c1a3834904f632741778d8d21921a6472987ef111e22748cc86830e561d243b8427b866a3d1c3cd878121920b9c1728d8d04b60bb46cf869907ce269c24689e484f3196c6234273860e0ad447041c383864f22133c4750ee5091637b8eaa84871bcc7e742358b6e3cd20bec2571c9220ec4198781101e05f43bb418ba66e13cc947414d8ace4cd2099c19f1e3d03fe34d89da81f303fc00180f8825710f417c4127803e11e438e4117807e01fc054410f92624a72085c06f0555040e21693c481f7196c6e840f38c163c9a076c86f0cd902c601e82728157355c69481a51b3d00c638285a8805f402c3304027a3ba39a4a33401f8156241400f80ed006217b448684bd09761cfc39c802711f20f0c017840b11fe0dc40c586d711de1c144878861124100be076801f0e721cfc3a184b9005d00c600f80ed0a1613ec25c88e90be61bbc3a18739004e23e420b802f82062edc040812b067d009e076801f0e721cfc3a184bd09760dbc36b83ab131a009c2c18d20804f142c27d84451cc5007e076801f09f603cc057850b0a06009c3b1810f01e6009c07684fb003e02bc0588763125202ac482844712421bc4222810b0e8e238c486870d01f64efa013c031005e007c0138911015603b42a9811711f20dbc3788a670ee5045e05589051236049c076801f09f602c40578447022e102c34f8de681e703cc018802f003e009c48880ab066a03b409388f906de1bc4533903c824f02ac4828921079e03b495c88c30f0a382431e88ef11fe062c4748235082e122a08bc0ed11fe246c891833b11ed043e13e818b0c0903ce47a80ed01e6111c17c410b822e042a07dc45b0f7103ce05580ed0972007c01780fb04f2094408786d90dde1d0437686f122761d3449589411286252c49d80f31a4e189c1bf410f815603ec13c8251021e03b4285850311d23d0425e84bb0e76053436b410f8102154c5bf40fb81f602ac28584b90062007c013802f120a23a44888235021e020454094351236154c5bf8e270d3e291c03f8b46821f03b428584bd0976140c7a0873a81f703b4285802f238a03ea081c50b097a12ec281824281f703ec58888e881f7322447440ab81f603b4018801f004e00bc48681030456099c08793c51d6a238c07289210ed20f5448d8911024e243c2d089090a8202ac764410f806200bc00f802701da03ec486810f0dde040c12289110ba223e411586c10265099e076843d11e9091625c801f097600bc75d8592820703b407d890d0dde043c47484fb003e02bc1228103087223e420484b909761d0c4908593079203947534103897a12ec0a682670dae0e8c081426787560edc258424589f6007c08780af01f603b428584bd097212ec28183350ed212bc252855314ca243447486ef029a090e7a086d6829b142c017871f0e720654644410f91ea03b407d814d121a043c121414d81da1da413380fb029a0d2448688e31236248447b939707aa552437088f8829b03b421f814d048a0a1413384bd0976193425889f707560e8c17e8a5f0dae1c7c13d4285887e0d4c3268a1084cf03b43b28928848b03b421f84fb048a4dec13393970eca3f9c13ec92904f723e447f82a30265099e07d890c848b03ec076890d04871bbc085414d8482091411580ed01f6243447188ef272e1bbc085812511f203941e3814d0f76230c099d2b91241042e25c84bb0bda164a07dc10b01da1da43b2891b125224841e986df2a920a9447b88ff08d603ea085c56701da23c41ee810b0eca0a7c133891b0cee154c49086df0e0e22dc45f88871dc6229413d89170dda194c0768031005e007c01389110eca19dc25e84b9097624242a08bfd17f61a846fb85a90b5e1cec36b8335055204cc031871f08da090c51c906a84f70a7c48c80ed0eca24a413d839d0ea1099e3b480ec821703b43b488f107ba159c286850b09f612e4018801f004e140c017891b14de042c346864b0c9e154453a8909122215045e88e11202e16ba085c76501d9040e1d684b081db040c545810311e22494018801f004e00bc49083d30db61c24460859704ce241407688e9122208d42ef860e81db245408188f1021603b4492827d11ee099c48288f512421b6c1e98709117221e41ca8f070ede0a145388905124223fc389845510fe3b5414b91bf121a08ac13c83a70da90a16204840f08ea23fa133c921124a1b6c08188f107a61c2445b8ee301da0e543b3892910ca23bc9cd88ff11ea13ec00f826684fb0cdc48287671252248423283d30db6173c3844267884e1e2453541778baa203a085c925020623c40768031003e009c017892107a63b2445b88b911863b8c43c87850c920aec488810b0ece)) (q (ReplayFast.packedGroup 6 0x36340828d2885bf14d403580eb05be0b2c8c680c888b742fc3e5445589ce0b743538660888f524c8ca93ef1552402a13ac7ad0bd1007e00f8274888b007c5274443803e1c72046c01f011910ee00f8d168873007c7884435803e1c6a217c01f218510a600f9182820f007c0834427803e1a5220bc01f1c79104e00f85148203007c0804271803e09c2019c01f0065041600f84e700a20b5c04a8635266a041412f82612ad5040e273863520b60b5c2099405106e4cd42bb916109fa13fc9e2810307b6110c81090f70ebe1ca2209c4e70231100e8b98f6c87e70bfc38543c38d3e48121cac2cf009e38944b694a5004a464c483434b85fe0fca1a3c5cb232d09f642982778f2a1fbc3f6413985ae5022086c2cf021902ae13d827d01563b6c62340ab84fa02ac93f852111363e1c09c827b188e36946728d9f1a5236340259343096614a46ab84e104ee135c02f8e34815709f40558edb04fa02ac09c827b18223104a949300864f1a7419340ab84fa14841a3930303d202ac6ca427d868e0f0c294827d1cc20e549ff82f11b5636346cf83911aae53a469482ab86f2425c0cc851f05ba139c41b8097262a187c09f8567134a1f7407c42818a3e43c4405427d868e012c07582ab04fa2dec14082f109de0b7435394b909220d8a140c347055636ac6d283c30a52367c39a828105de36343138671112625b43ed89a51a510a066d58d9f0e6a369425994791aae27041408d290ad626d437785930d9a39ea13ec34705560f0c2948da51b5636b4259869904fa0bc4a9a88cf1a5206640e8856b008e355c88994e101a6135c3d582dd0e2a03da13ec347009636ac5bd83c30a5203ac6cf8735069609f426b82dd29724a8c2e58223032e11a42388359272a0bbc6c6427d8d3209f21a5cd9f096636ac1e1852906950f4ea3c8da286ff551c9eb42ab87860d1c02582ab06fe36546d2869f07a6355c0e880ad05e60c148508d8c87a71a7c2598dab078614a41a3804b0b6e0f4c05682f31fde36321e9cf6d087e3df21bfc2ab07860d1c02580eb16f636546d28d9f1b561cd41bf930109ae0f4c6c682d729720e8e2e5916685570e8c1558d9487470e8c6ca43f1a5ee130ca9b4327861a4932055cda507e204e4672852916f60c1434f93012142363482d82d713ea135c6cf804b1aae0fac82590b30fe2394c02f800100123e1c3d7888f012a34a4055866d027e0c9a1f8cda5072a04e46728dad0d3a14a42598d9f16f22dd429083f11aae074c2e285f70e561b4a1f8c30d29421e0472987ef0f4e20443fc889d239639042dd93890d06081422e43d58c7626ca1cacd95072a026c07582ab07aa2dec8ef43d588120f0c6d2869f060a42845518d8c87933f441a142aba8821a7c1e483c31b5a47f444788510a8e135c1554129906e223c09443c99b561a7c09c83c316ea36b46d2830d079207441968f27214221bc8cc8d8d0bbe0bcc50e43c99b5a3694259830d1aae16dc2f287a90fee47ea1cacd95072a0e8c1e483c287a71a7c31386731126399c8ee907b0ace475c69443c98d3e172c4588f7d03ee11fc87743c3827233921d1c69f027236ac6728b751b5a09e46cf439d8ad6178a1cacdab06ff355c09c8ce50a520e446cf427990de3de209cc27b04f204e21a9c3eb01a6095c02283f082730d4c1a38edb02710acea1b82e882730acc1a3926705fe44740fb8537239a01ac1a990970a3e0dfc4f0936503a2355c09c8d291b1a437c80490c8827303ac5c2813886ff0d1c1a9837f1cc10e4ea7787b0869751e46ab42b386a651041a38d951b5a0acc76d8daa856739841a5869f0722367c1798d8d270a394c44782b287234d2ca3c437f9ec20bd21b8c4e71e190d4e29c80631b490d363f9916b0f864db21a5d1271aad0d1e13d8c46865f187c18fd49b1349091635382d106c64c3c1228eb515590c6e381937885ab144c27f908c8577463406742b78b7e25a484642b389c60aae0948e0a852f0c8c38542858382401213dc2ab04f60a1414b8c9d1b1a2dec07592290f361e04a62870a855f1cd43378f7f259d0aae1558da504f6026c5bd80eb23bd0aae13d8285052e363401d8b7916ea03ac25984d90c4e392441d88330f02387c1558ce50a52018449b8115017a02fc15782b7024a118c3bc881704ae0ba4270817d274e280a155cb7b102a0bc42708d9e84f70a146d6827b19ca018414b8d8d05470c544a29086850b0a5c6c68d9505463274914879b1e0a0a146d6869f053f3f449bf4285854632746ca82971b1a48a43c98e1d053e13646d282b50d3a4fcc1428e5b19ca54e498e82ff1a5236ac29a8f4f055307dc11090df1aad0a8e14f84d91b4a135c14b8d8d1b2a0ad401d8e0b0c3e232214fc2971b1a365415a803b1c861a7c6d2934d19ca0a8c64e912b1cb60a7c90242a39b2a1a7c6c6910b05650a5e15182971b4a136415480e91939090e2d782430b590aa614b8da5007a1364151833504ca2de45ba82a91b5a4f5c13d82a519c90aa615182ef01362dec07586a703ca0b445bd80eb0a663df43ab8f6d0e16129425592211dfe1d1c2cf85fe854b0184294885110aa387c22980bf017a4aac8a08313061e049480e42a3852e369426c85391b2a018c9808ce4853f0bfc2929186852f54446ca869f27b632747a387970f5e1e6c7778793006e017413286352a26) (q (ReplayFast.packedGroup 6 0x34da474ca6d0d2123862af90ce867b23a46f3433b826e00ca19cc3391476285c19b8a3086730cf419d833914290cf6507833d1459162623a91c11cf904762c4811c8f8300b499645cd88ee4ab42e683fd11c11a464f583290d2111ee3e08de688ef11ec23b869091d323a466181bf190923a60e081bb1a99239612083628f8350fc3e08cc291c70c8410c94028f3f1e7c05f47278e4e1002470c47523821002469c2190ec2180a0c0c181238d0e6e3d6839a919f034401948c99db63762461cedb197d23060048e2090ff172c43f8298917f14a46ec8a571ad922e602090f504da159c7f148739bb2535c6b6449786a633721ced07b10e60e7213dc56b1489046e08d8fa5055a09ea0a9c059071207640a992a686bf0c8424b835e916f05b493b488583922212452c4f1181922162e290d690ff11d49e84865808200fc699486184de29923e0c1ad192115be01f931e8387082c0e140d9809a02740358439293201aca5f80d9201515a62b4856f11090c9603582d7009e0c949f747158e2a3a5a317c7c121bd116e17f81f708b5127e04f80db066a09bc02e82ed0712127c7a4862f24c1217617f82c8907b110c067481789de41221fcd0bb0dae0efc1fc844e829b3d4c3ca88530f32393c305921309ae053240ac38903b24aa2408c2d702da0e0413d818e900b05b42d6449382da0e040f0849304951fde34f85988fc7497493285650fc51fae17687ea87c706d41f147f38c6a0b5c79e8668893f38542be942687c706bc6a0438185ae013c277816d21d24a84037849f07020f8a3b2c7390be1194e35386530ec91fb62368f7c8fd74cfc0f3838926a11f763ae90f88f77138c94c84d08f73006c97a478f9996422466c478b81a6069407e45bd82b6084c2de47678d4e1d9a3c4c4a9015505360db87350fd2053478c4787847e04fc950476d8d4e0b223b3c32305930a0c38542bb8a6a0b2416d82ba8ecb0b7451f94b884231a9c191831b04211d8e19a83730951162e30581b724e5048609090f68af30144273851d0a6e027426784d10b1618ac2bc417782ee19ba3afc7431ed91d463a1899a8e9b1a8c38e474b82da400a0a6c61f02991ca627e85c7206620da391ce1f03ee02fc38fc6a305fe1c76458850f13b91c6e87b85ae8e2b4c143d3470fa5d217ce0e985c50a4217cc2b98581084d1c363aa90328e1333bc8878cc88e0f071484b46f5838a488a379cd7909c235fa378c6fd22fd1b86242878e8db70e4467f46d983ba28a236ac60b01551b4e49a93e48d9b1ac490e4303895e0c0a0acc15904323992365c1c522691b0660b8c1309c23052350c3871b991a5610490408c9314cc324468d98a6138463046899a06138467b467d9bf2372c2708dec8cf32ecc67a46778a6a508a334c2f914f9194ea5586890e15193e27794b887e3078c1f8464d80aa026c0e580db181605960b2902d07ca408417482530065192e2e590e28c93172433284128a03431428087e88c8f06cc50e43f185a20fc231ecccb0bff07442f6c2f311a5178e161828b04c219144d943bd9c72001452c43b79136018a114c3bd076e08a430445df8a3a15fc271931d099e18c400d80190b9f45347b245ab8a3a16862bf84e3263a1114267862b1302006c5204597a01645ca2a9c56701f115463df87ef0d6d151ea489064856f1a9c15b45158d464232289c7811ca6215c44793d7231e143626b91e88a17148404d85038b7e14d420944fb818e2842261c2fd27e112f639a94f489771a7c2d5445588aa014499e86a709ce105c26584bb06420c74a4a44bb8a661a3c32386430ec252521ebc61f136500563f78014871f0f5c1c744b98a3e196ca5b947d128d124624884fd26f512c607980aa8923072c06d91c51311123e677865b1b6110664298859100e021c3eb85e901f2106411f448d85e20744467448b87ca236a243c6a313b90f5630f83d488cb12647ba4463801e2652230c73500ae147c98a84d10ace187c78b87e888bb074484b4429a656214c762910b231d101e39a8f6286b7072c06d902d08510a0e29992af1e8109ee00d91f884eb1d2414c411f8096248a082c1b9034230ca055c27b188e047c22e80ab193a041423086a704f6311c5bd80eb01d244fc26b879b1dde0a0c30f892f0ce2159c395949304e90a0e0558c9d04f6311c082840701d109d63ba85af02ba39aa08fc461023e36940758b7b04f6311c028933d020a0b7451f88d0823f02ac64e81050d4e09ec62384ef05ba196c672852916f603ac25f913f0f261e5c3cc8e1f1cce393c2318fc704ea187c0268167297e524c497802300be01b42b380bf1cd6047c17f86f506b60a0c30b4463820a1a9c5bd80eb0e163df41a489bc88c302ac64e827b188e041432d8ce512ce36b2082c10519ca14a40558c9d13a6365213acdab015632746949443037a15ac2a0827488bb3b6c6d242df82a2029a082c10504f6311c29c89c51b4a139c028806b16f603ac99e86a3118a524c16f93ee820b09ec6238539138a369427380ab193a36546d681051b56403c7948d8d0c3e2682082c1051b5a510429c827b188e27146ca80ab193a369434f827b188e2de45ba84db107e11745448d2888bb00fc84093371e461e4c39687310baa4a7425b84b50f0d04166d694410a7209ec62389c51b4a01ac04e80ab193a36544c98a79007e) (ReplayFast.packedGroup 6 0x437c0fb93f90e3904e65d58ba71ba213bc4e5874b0ace376c49794bd0c3e04e46d941f382960b540f9869f1eb6230c5828c770a520e7c660830d065a3c9c4a98a1b0baa0cca1cfcf5b18ee41f464785b7060a42e4005909e83e7052c16a811d03e5019e5f3806683e71a7c7ad807702da3b6c1cf8b231a1a333c3f090811a0207cc3c981a9094e343c70e8cdd045f538486f892d045e25621e5c5670bb64064773438b9bd62eec1e5929483e742040b684e50a9e3b6c299875703e6129c83b872b0e82246419e829913d60e2a16ac14b1eb60fa45858cb7160a2c1c63b84ef0da21d2c66087cf14363294395804f05a90fa60a58f5b07d211be682841d8a5210721f4c11d07d21d4401743e98086052c34f83e9045600ac46f860f10fa22ec4e58567125e187c36e9409156a0b5c17e43e98ba20474017437d841e0df2017c16d09de153c40286c5005d07ce83e81f3105e3f0a017c16d09de272c368802e823b068c1f4811d102e37621f4c11d07d2052a225c9eb1e290fa68448f5b195233e46e88d6d0a52448208eca8902390ec61cf8d0c800706ac48580031181047608e83b0878f14a4710411d82be0764253824b0432084c962844b023a0e0480584ef0c2d0ec60a5815f0d3e4e4c1f4406780ce37fa0b5ccb102d635d21d7ccdd191e0e7e29489d286d333745ad8d7b1ac61f3c6c2413582be075c12884a70269052e0a58945029622dc1b4404980920ec21b4c14b026a05b47aa804b09de272c368854f100a1b1437782d4826b05b4025809b159a39bc0eb8f43015a04d417a42d589de1dd4237900b095909062958d0a840b14748a392fa8383165406985b7007e14ac84087930f2e1e6470f9075101e15743d78e4f040a080c25b800d01fa03dc2f380bf078e1b9c39683171c6506a6107816d06f9053e10781c70499052e0a7814b195637743a88edb1ba6379c4e588170ace34e40dd90f52a3a187c09c8db48297053c12081a902961d446fd41a999863b6c65c8cc50d3605b427789cb0ace009c0d48ca682973d6c6f381c102da08ac34d802b0296344476d8d071396159c277802719e606a687482d72285052e34d814b0332029c3cd87931e0a228470f86fb17b6019a0a5c30d0d36052c0dd88ee82971a6c03b814b0352351c6c091511bf507067008edb1bee44fc3cb8e671396159c8ee892f0ed637220a7cdd71eb609040b6822b00ee070420484a7065a37f4306869b157a2aec5028611079a220c0a78785073d07061208f5b065a0be40e08369198907066f381c1075e15bc16a8dfc875f0ebc6a787352112029c6c487990b6e393c4e685e68297290c0a58a00875f029c16ac79b1dde43b2120cf5b0a660a0c1208bdd0eae37ec12382d50d2109061c38240867b143c1c94241a0fa090407285d103e6090417c80e50ba20cf44ba438b84260a0c78a8fbe8483351c2e88301050614cc0b68f5b0eae090425381d91d7e112c08e821906531ec43484241a11201340b6822b00ee11ec17c838b050605b47ad824124da0ca41d783a7053642a2120c71d04823efa1c5ca2513f6052e0a58610823b0e2c08e4271861a14ac13b8f850f4209c22fbd2030bed22de0ee88b692d31a64939496189b240924afcfd31bbd10de21b913e8ef335ec6f181a51a8519866de8d05111237ca2b4cf051142387c033441d93a634121bdc03d06f50fbe60c884919e10fa617e89bc84b3010c37f425581a6066c3138379132a534420e825504b205240a083ef07d215a43bc443989de0b5c31686608763189c94091dc84cf5574133407587620ebc03a843892bb2524447800b29b5126e849921b1fb909c60008e40826b05b4894824904a2126c81090a904e204d4169402f8b5a157c534846f219e00ba4abcf271a0924562598915212525563d080c09297059c80a476b8c3e04e2237c77508de1daa4a2cf610da525062bf851d0b8625022a1ce0b2622159c26b8542800f237c42980071089250e7938c76928300c44c04695a05a1a5249ec03f184d24ee03a8032926f371c1bc8d4c850b070472882849263031c509492b801e03da494c2b51c2d15862b08263011911de34784771d391f8634f8f1c86d701844a4429590ae0a5442843678c4e01243e7919b06ce0dac3f0446388c653423e7c69f0f9d207e1868a2688cf187ca6143a18c3e00e440f429594363c1445083ca80cf1a6c186852b12a228f47208ff723964e243408295265e019c23383a0924b27348ee492181fa46442f3491b8d3609ca48cc79b1dde4b6a48bd1cb122b1ea42f246378e8e39ec31b84d4922312147bc889910023e7240ac15f1029243e18382771f052436295919e921300f426c891c920b4e14652456980920de4069856901f923e615a937291df0cb451848058b5e547c40247278e4e39f404f84129007166c78047dd91de23e403f8d488b1310142c447298b921ca2334cf610cd10aa610b82a88ecb149c4c946df8b921f722e1c5c30ec91b460ae8aa887730ebc1dc4425884a2182309c5830da10f2e34d861286db149c1b640e7808a039a19bc33707951afe02786be8d871b7c36143f58a4e200a1dcc3b907e923fe810811891f323bc0d5807f1a3923de6fd8a731be123d60558da8895b126c256816d254123c60d481bb1a3922fe6eb8cf9117e3652477ccbf1906069c64745c18b82)))) (q (q (ReplayFast.packedGroup 6 0x1943c4420da67e187c129866d05ca1a5c1a542098c16051c7dd847f21021e54429879708a61e4c70f803f00c214a45e1807d26ce0bfc86c41f39ed64b7a0f0d19b1d9e472a0e0c0d3008e16dc0d0839d20f62b441188e8c83770e244f49083205a4ceca1883be83533df424a864e811f01ac27d8931011d05b634d90ed061a22644008fde82bf1cd40acc62713fa477209ed27923b904d6234846d283902562e593d0805f047476d8003823a025449a80031952047409a8003023a025449a8cbf023a025449a813d00063d6c01786970d4606a422481a318ee32943ee8cc11906323c06985b7061a0114582829510de03b42a483cb133a1fe43d5911b068104f6001811d012a24d465e41358c6a20dc27c802f0102139c16b956d0e5204f404a4003826a376409a8f5b023a025449a856f0352000c67c8ba9174a34dc6ed8d6d0b8205b44e592b50ace0702001c0950352129c09a8f5b02b24ac40af81d9049607dc67c80031ad905666eb8135823a139c04a802f010204d416b86352ada20dc39484f9027b4e441c04135826a047404a89351eb615bc0d481a30fba029c3cd838b0f0204f2033c0671a1904f67ad813d270a343a09ec0410dfd04d67ad802f1a1609c43518dfc812b0254581811c812b047476d802f0102056404a802f023a1a5c6e681a31bb232a4aaa8d36812b00bc08e81350d2e02542b78cbd118632c45828cc104f231da09ac4e51c1619448394095823a00bc34b802b010204d42b781a3012a34045df8deb177634f42b49200812b13940b6854f256a3b6c02884bf045601dc04a82d721d218d4256806f136619147cd876f0bfa092c0cc80a70b321e5426d88531086152443e87e10c1d025602887e1012904d608e80a10fe6047476d8de7005e1a5c2b781a30aba3c746888bf717e615a4700411d9eb604f46e88595027a32a40dd811d041213bc0b6854f005e04f40408043026a43a462d84931022017c69b81f700fe0f1c199413583c200bc34b81351b65047609e8ca9041204f401781f3023a376469b913d0c3e1a8c2c941f3841204f46d981f31bb249d469b41f382da07640f94209841204f44e78ca8841304f465481bb027a135c10682f904110836017913f0f2e399c26b816d0d4616bc2b391dd19d6259c6db41bb827a32ac09e8cfb027a00bc351895e82d74a7c902852719f904f6106813d02d63d540dd846f196d06ee6f7813d875e04f40dd83af02d609047aa8c771eaa15bc0178cc1061a3d545828b0b05ae013c0408697052a286c9eb872b09ae12b40b6876f21d21d2402f924e848305ac7aa8cbd037706ec106c06b1c4a0eba0ddc043075e0994017869700ee06ec2b7820d1a1e149c13b8875014a0c1c3fd889d0d061e6c1a093890f021f8a106c1bb075e00bc34b82d7009e0c14021929f014a135c3c98e1f25be017c74c420985ae05b42bb861f1ea224ba0ddc3af02d615bc20e802f00860cb4689860d0d2e06ec0f082d70482010c21b83d510e906ee597804f1eaa00bc04082f91bce253c86a8cdf0b8a07241048a1d037633440af820d0d2a1f0406d806f006510762b78fd31bf90ebe0b58f55075e32dc1d78f5b08de37ba1d7c063075e05ac7aa802f0d2e31dc4768ca4875f018c01786a3008602941c587971cce24921c5cb93171e33c42b48dc486d323b46e1416b8b2a3d6c0b58cb702d634140b5841d099105ae0b58369197d019e05287931c3e1e6c4508f0517c6019a1b4c043099205ac37f8d0c82d70da40b584c90ade1a040b684ef139616b4470859286d30da4017869702d6333c78e81bd227a15ac680951d0c3e0e1c2c98cf086d30da4021816b005e1a8c1c5913d0c3e164a1c5cb43167e352c2b480a486d31324017816b0a521a5c021913f0f361e4c3cb8eef1e0a22843d786a3075e06f42b58f1d071644841b4837d22c64a1a1d7cd31297a352a0b5c3af197e05ac08e83af03b2057c0f98dc2812b025468643af82d604741d784c90baa00ba340cb0518ee33043e78ca4875f05ac264856f03b2057c08e83af094e076475f81f7023a14a4001908906d10ebe0f98cf0812b37fc04a8dc282d705ac0178697005632fc4e98d0c82d70be427784c9096600bc34b802b21120ebc2db816b05ae15dc30f91e082d71a04680816b1e4d1a0634b8f1d0bab2c146528c770f9e1a8c66044c989921656017808102b3294c03691d5059613bc0b6804b0a9e05622b4c79b0ad21e4a264c02f0d2e15bc2648df71eb632e4683830d0a56254451e861f055a26cc31d8681113a228c3ca87a91299132665e802f0ade272c2b386970b2a13242c9c02f09de05b495a87050102013c16b84ad21d201bc4e5855f1366458432286f70b2604741c28f9b0df223fa2cac0271b8115be351802e8abb219491480a31b8e06f469943e990a61fbc48240959c8e135c04a439f8a5231da199c9c519f10b5602f871483e744fc3cb8e670f361f7c02688cb23ba135c2b3811a826b189c21b411d82da43a40118814805f04744a2811d1eaa04d4017414ba73a390204ac30d0d3a48a472d8793055a387c04a813980be390208ec1f3023a052c09c8ca8845f259c6ed41399eb601dc0b68d3719f200fc29481391db6376484087931c3a0b546ed869921c237340d484a7045e35b216acedb1bb242043c98e1d007e3d6c67c907d1ada) (q (ReplayFast.packedGroup 6 0x1eb4a284333995200dc83e8d6d0b6e06ac79c87991c9e085c3ab88af0dbe0a642e386a1175614e443087350bce159c142c4e3206613320bbc1c71ba2071c10181771bb6149c1428d6d0b6e1a6419980ab0daa068423385428667149c49a82e387223732142cbab00ae147c29c88610f9a02ac36a86992656214c2e58221100e3b142808dcd03a2064c1fd917c82ef376c0bb8ca88407071c1018dd1050a0abe29c8bab10c2553a142c203038e33e46ed806127b60a8c6d94203838e4ac467c8ca900c200dc10182851ada06ac79c83c70e461e4a142c5cb20fa02ac0db8ef52745080e654803719f201845d28ba92562376c142822b055e35b42db81ab1e720f1c3c982031c3e02fc18b8381253a373448f84a712060f3c73c428599f2376c654803701560a1491a42afa11234dc840828586661e4a138c1a10b6e122a134c1b9035a355a108c43f1dd1071e29c886104e2071c13482110a3e015c05781991cc20bc45438adf095202ac36a846109ae0abc34b86990d2631b20e1c20b224a42140e1421184d214e44308c050baa0c8c10880ab0daa0a1462e87ff186e4e2c3cc8e4f05c651421e5c73107950a1614285b7186e08843a645d584d214e463685c1048609a22e0c065015516668448c2684d314e4430859904d22b7caa742698b3231b460c93ff1cc23134178831504d1166629c856f18322184602815b01564e2c3ca8853279e165626b84c88adf3014636856992ce306227dc7950f7e532491a445d872230f2221d4530885090618a8257213a003486941c784e209040e3443188021c943934311912219aa15dd32b1e5e1fa20bbc6990a4e00dc0528f230f361e4c3ca87310e5a3bbc450878110a61bec9fb854902ee004c25b84b505ca0ba4413884b06222364446939b0c7e19fa134d0c90e9e09a2120c53905761a6429382411cc2147c178843101561b54a619043101110c612182ba84d3147c34c85390cda54ac40442418a72218429c8240831f128c10582692ab648c4a268023031d0aee15d86990a4e10c4055936710a63b1440386d509f631dc2808d0108ba3374a928fb089f71a642938431015620ac9b344318a4e10c463b8707126a33741c88d008863149c2b79511194a1c1c49a839b8b82358a15dc6990a4e00dc2c584930155071e1cd8271038e090c05586d50576330473082f10ad237aa15dc39b04e2071c12180ab0daa06dc91b86b10f321f543cd878117e214e4430951109c63714a62853508ca0aeca8b944f0c3e0e9c78c80cf0e5607dc9a987748737071c29c832310c21db2121c53910c212a2104c391242e35020e3c27109f608241cd82431982544429c886100c217445f88dc524521e6472784af0d624c940d187730e56352c38c81bd08ca10c42b38e7b0bce071c2db8d848863138c2d485af0b3605bc2cf90331031071e9438a19038e034421889332219090e104853910c2056e35584af258a138c3b987590ea61654315824302b648c470186432689165635584af0ee61d4c3ac84e3258a3b0432b815b0c821c6a1cdc271041242f4687427985da3c22104c4fb04f20e6c05580610a5217449198cc11b0a00dc1049239036e352c26b8e2100b6161c2e581f7099e420c43f439b84f214a427d853910c202ac36a839b006e48dc0db879324e6387c34b885d209d0e6e919839a89931a9c7b68f7d059238ac25587b687372c2c64785cb0d4e22c47be82c9043a4a2a13ccd0f09f609e42db8c770daa00dc0d5839a8917132420342798b2a31dc05586d519ba333c01b9237036e016c3cc8e4f2a2233c4245873504f21fa478c92390ace4a5a245c1b71a02095c245915a8b2b343c63b80ab0daa051c7e88fba89f714e443084fb1cc20bbc02b93470a3e39bc38385990b2a175429483911bd5175629483911782553a2e0c3911b75165668e8d750b2a358a2ccc5931a1d165639a910b063d13ee27d8595246602aa2cacd0f0a7221842c9cb272a9d13ee29c886109f636145b0954e86b7172c1ad44fb89f602ac36a856989c6118227dc53910c2262c02b851f1bd62f0499e841684e3318c27d82710a7221842b484a90b2a1bd434c85270b320184a3687a11d8a12bc84c82a30b25166636d8cda8b2b1bd41788ae703ba54d44ba859500c20a8c6b081a71a5d165666d81a719991566107896b1d46006c23a85588ad313ec13885690b2a02aa1d7c527075d16566bd860b12260fd22b4c5950ad11576293855c8b2b3dbc05586990a4e4d9c4298ec51ef2378a2c9cf791b7115be03082a28ad3341403083150d32149c96f8e1f10a215769b380aa8a7f13f460544fb9be642f427d435f838a14cc10785cb0c123a8c81381c50d4e128c17880b306c60d7c27e926a89f737cc055853910c22f3c305870b1efa0d244db44c987d621da171c72b05c510766f183911af50cce70f946c84e332dc631841d04e200dc24983810a4e13246ce42718a7221841388df3066642f405542718a722184138441d883a318a264c60b036e25a2249c03709250cce1999236895b387c3558437978602f417f81f70e39107621b841c89271a649994437806e1a64a838f22883b3ebc6f943cb8e5a4e9c25b84b522ed0ebe34c90428717019464d43818d323c721a5cf4706671e4c70f8bcf1a0a0fcc5e142798e6a401c29f8f2284e32f3c14b8df28483) (ReplayFast.packedGroup 6 0x1b54593834919e2416c180835f1072399c7278855242613cc7b684070e7634021afd05b05a20bbc59386a700a6131426383f10ace187c6808289225a1444138838d19ba1ec42e6915d15050d2626c826507a60c0a199c05309b24c4c9a3830399e21384680428b863a0d2482e8250828b006400a81c3031e0a2c0a2830304ca00f426c80ab11d64f3c59f8b4305490c0e26c80ab11d6045469841458032063c01e84d9066614e443084d906be051469883031ac50a2e145839b04ca00f426c817d0156535c9e78b5f16b60a921cdc28b09b205f405594d7022a358a145c05309b24c4c0eb934704923924294817d073500560e1818f0032343400a828b007a136405585291a92051c493845b21b90cce1778ae70f22131c30f86a728924c3c4c692be851700f426c853910c205146e182ef113643ac3c884c70c3e13f429986a705a2505ca2488e506ba4f1c77f414580c214a426c8e49095a20ca00ac17d0666014c0a282ef01560b446c180610a5200f426c84b3233e1e8441a84c70c3e0a2c1298014828b05f419984d9028a0bc40f183ff022a370a1ffce4d1b2105f6294803d09b248f40fb930720c204fc3d091bd150505160be843f022b14a426c86271c9204544198e671c3e21540a2417d80c214a401e84d9096636440be8d5686674c4c0eb824909b239246e142498a5200f441a896083870ccc0c780190386092468743d385e2078c72642498a4e0f4c34c803d09b209221e9c3d305a20bbc029803d0a4e1364259837f0d32444c48485670c3e4e0ca2c851119ba172c91e8c0b043a088c74143d389b22ecc6784249a22615ac667420980a639da0e1c019031e0ccc10483ff093e05dc26c8249221e352c01e84d9096613141f8856707a6361491e81c315050f4e294923307a5127e0bb84d91b2623ac91992191a6a47646b443ff89b23924124ce6710aa4f3c0554209807a13640bb82091b8a0bbc9898791221e352a104c17700c214a401e84d9097e12cc3138e49022a20cc3c8813f1c3e0bc483081f70492417c0eb82090de505de294803d09b212cc0bb43cf8b2215c2199c33300310b06160851086670ccc13283ce8667136419986791a290cce01e84d907fe372c5cf8b9b06650ffe26c8bb31bfd0f3e01e84d91bfe34345f18be706670a949eb418f803241c429c818f10c21d9c1998019197e00f426c8c7701562c2458293cf10a620d472482a4866742f40c742af84ae440489f41c383ee04fc983418f803214e443082af20e200f426c84b30a7232fc6608b0b0a4e1a64032837f222602ac647856b031e070c64142afa0e232fc224803d09b212cc66081778d324f5c88988530dd63b14a9940198032315400c8dd1079e14e41998019055e05dc5d5851d10c21682199c177003232a41998dda855f0abc1e7d19d02ed0abe00c8177055e33e465485291e8e1e4c70f8fea82ef00640bb8dd885b7074c799401980320b6c631438180be485216dc01902ee31ac8ce8177003231ac29c886105b60e046028c190d4e14a48e78c27007e21747c242db803215bc16d82eb98da02ac29c806485b70064121856e847315a4602417b862a1a6429493d7249a214c428800b0fde387c9f382eb02f6030200cc1770a72218400c82db093e13346f885211a8608e4682906520ae151c44d805f24fe0ffc6bd8dbd079e378a11cc52100c208e40558543113636f211ccbcf047217cc6bd42398a5208e22a1cd4324fe077c77d8de30ef235ec4738352899b3e1c6f843cf879e0d4a24fc53910c24674249cbe92a9d122e86880be887f33d46c88d671b7614a40308431833e07ec531921485b700640bb8431087e37c4290927f1f0e226c7b880ab1bc6350c6de814703620de416d8d7b03a653b216dc2db14ed10fe8ce8e6105e24ffc6e18a851bfe37a46c18513279510c600c8177086234146f980610a5237c4290843f015608e46bd81d31e66119e1518dbc84733e1c6a1814703f6467c8d1819b01a61e843d28567010e1efc3ea948914f605fc11c840b1bc510fe290927f03be3bec7378de30ef2226c4738d7b1a860d4c6de4431a33a34346ff838b9cc20bbc28990871b850b6ea7c87b2810b014c83c401985b6021400c8539179e056e19188610e15021629c886102ee0b6c042801902b615fc28e83230d4e4c7418d861f0c5618c47c691751e8d0e0628e8537013a16fc1a5c6491e820a5e2bf851d22fa54244c0415b97d20a5a00cc0850a720b6c430834b010a14e416d817710c2056c00c8b270bbd00662bf851d0d4e4c742718631099e3d1c00d80190f26387c5e182ff063615fc2e7415b82b634345f480ab070241a47a992291df222a46f48dc3093e35221c0c5290f26387c5e1845b20c102160bb8cb7010a32fa16dc53910c20b6c1c0838b0a7210c42e08df28863124c6f9438b8a7232ec254838a879f0fac47e438185b637cc65b89671a090b6e0bb853910c20abc1c084a9239e138c2bf86b1128216a42d7859d02e60e9c16d944e870314e46ff8065095236aa157c177055e0f3c1c08c77079f14741e78037014a1e6c77783fb8afe18621e7c06119821a6418a82a3249a548465243819a1e0ccea808202855f32fc6ff89671a19080e4808f46838f11c42184177838e31540e3820302ee37441578ca9006e0ccc05586d5246a1e6472787ff1ada))) (q (ReplayFast.packedGroup 6 0x67c1f583532796034c02f834c848714e412181450162005400c8861180a165407442438486005400c8c6d180a09a67e98c1882ef0fac0fd8176848702c400a853910c2090c123c32315be1c2a121c145016200541754105802a31ac00c8015016205140828243048e14e443080ab04d216544758c2684d3317406d85cb039647140dc8735131109261109056848f00546368015028a02ac1d78c5c848b182c15d4243802a31ac0a28015003231740558c050372182c121409584420e6c04a4243a5061cd43cc87951e32393c429854483ff01946364105802a0414635417f801600241594177862a29243d087bf0fde49540bf4105802a051408280b1003212cc121824502ee07fc61b42459822310c6ab85291b35090e54380ab0daa09c461b41ff8c1609c20c7cc0f07ea307a082c10518be312c0cf8c3a820b09a40828c42828b05140bbc01518b905160a280b1002a006409d852103be3e1c44d8f2d0e5631340bb8c2682fb0f9483d89a31075051600a814518b905de313831e828b04ec0a281c50ab10516058813b002a006425f853910c2051447b80150a72218400c80b102760514270909b18a105162548145186e06b41c8853d0a763dfa0a2c73502fa05140bb852908ba0e4461084e1008e15ac6178a0305de187c12241458e6a12fc04293131cde075c34686c10a52051444b8391185d051627f84f90d2e162495688e3028a190c82e921e82fb149c34c9091072247bc6104177914a303a0b5c6990a4e12cc1bf8a51184104ee00c801501620d3c60240b198aa00560bb80150a72006403180b102d6148404d88610b7e05f40c78533106248343ab842f1e8204ec2af8663116a1dbc53f846d1fd105f60bb85bf0a7205ac290809b10c217c439f8243031d05ae00a85390032018c05884d9195233e40ff80aa8163005400c817702d614e4430828b016105ae00c8539002a018c0bb803d09b221840b5856702fa091c34b92b12225091e906855f0b7e14cc7a08757048e3c0c39f832882fb4c8473388550a72018c26c817d1dfa066412493d719f905ae0bb80190a720054031803d25ae3734171816b106241f40fb831d0632076c0b1935e863b05dc00c801525ae0b8c0b5883103ee41f46e6853900c600f4333831882d71a5c29c8063007a13640b5817c85c700540bb92d71b9a006429c8063007a21840c7883120fa07dc1718319995233e44788061078d0b8e418821305061d5c12385332492076c27f89eb20ba4d020c7c019002a02c629c806319f202c46ed417d8a72018c65780b118e905de0bb818f002a00646ec84d9038614e403180ab02fa14e403184d910e633e20bec17d19f1070e05588eb1a6d05de0bb80151bb105de00a8019007a136429c806302ee4ac467c8061038634dc887856b1066444c70f8697086d070e8448d6d070e0b8a0bbc53900c633e40bb8dda831f005400c84d90a72018c6ec8ca919f22ea45d2911f0f69045638186bd0d9218e432c40158a72218400c8015022a070c0c743178a4217140e988d4838749fc290889b013a142c29a9185080a16fc26c8f4103861ac4846838c8387136434c8bb30d62277c6b183eb1b75063e08a80190a7221840c790710a720194660832316161c2a0c7c1150a7221843c44115822a00640c784d903860bc417783028387045429c8861003200540c785bf0a42026c26c81c30592104c7a08d0f0c92198c37e948911360c0a164c5331a1d070e3bf81c30a42136429380ab199e1a649eb8bb3028e2424429885519e20b4430f808708a63ccc14492e103320ddc0048a7a822b14e44308019002a063c0e185bf0a4202c418b82f11f0e0b242998f410be6045218bc019002a063c058853910c2070c2df852101361dfc16485330c9210bc7a086630be61bf4a44811581560184294811511360b6e6dd84311ac50b260e1852109b202ac6a581152342371416d8d84854b0b44a3041c38a42136493f81df282243ac79685670e564c8441d88351dde070c14591990d110a2e29081df1e5a504437785bf0136090e299842f1e820e4a0e1c03d0a5225820c7c0190a72063c838801510c233043538b0b05923df4418920d063a04ec73540b18d32149c26c93d710ae228437d88511c3e2ecc030837b01621e0c9269061024a0f4418c83171c5d063e00c86990a4e41c401e84d917664f5c42b88a10df631dc58282a4824f1c040934015802a14e443087670386063c00a801909b214e4430824305160bc4a9a8f6f06be0f4c26c84b306fe2d84199435f89b20d7c1e9c0ab11d6352a1afc4b306fe2ecc6ab88eb1a310a2e1e9828b21d60bbc0f7835f1b0a37ac05586d504e10d7e26c84b306fe2d841af43d3a47e0e6e23a857a8517136414584d9071b37ac2708dc4851712cc1bf8bb31aae0ebc6af4243802a070c0c780190a7221845f4828b05e2090c6ff8333807a1364293869927ae242442a861f08a64c2c19942439bfe1364121428b89b20e6c29c8861051643ac177838c87374f64a16805f015637fca7f8d48871b2fa40f78dff06bf00f426c85270d324f5c48488550c3e114ca2c8333a262479a145c4bf0cfa090e5d98dc28387090c00a41458a664ab4145868e802b051400a81c300320ccc26c90bd069302ac4758cce8667051400a85390386063c00c8861066600f426c85330156) (q (ReplayFast.packedGroup 6 0x114c34f85390102048447a81431b8a275415a82ff1cba017c03e813f028e16bc2c38d4a8287028406bc01500320cd434f80d68243048410b871f1e8e1e6c782869f0791048627180b71e8e1e5c229879b1e0a1a7c6e282b513aa4dfc17f845727c6008c00b805f2a0a04846ff851d229504861e6822b1e8e1e4c70e869f1e3a37ac24481a3250e20a46a58d850f92050c10390de810314d400a80191e8e1e54429879708a61e6c4508eef00f21a7c293950b04064a547ee84d70c3e1cac61f953902760bfc04080ab0daa39746e18d4900be0ad40a395048103085c8b493e3002e009426884d309fe0a642ba85850e9219fc31d861d0cae3a54040812082771a7c4ea818e80f701ec4b14079802a006465b846f002a006465b813b04ca1a7c19a80791be6035e35187571efa3da409589bc80f33d1c3cd88a11e0a3bbc3cb803717922f3434f85272a16080c0c7929506120c2c39586e302d619fc3a493a50af6235c46c8d7b10d61dbc314847f096e18541a282b900f2203406b877a831f080c7a3879b1dde4a5437188a11e0a1a7c5138341056205ae2268e928277005400c813b196e36f46f9869f1e8e1e6c782829e8277005400c869f016503161398dc2816709cc6de40b184e633c200fc2731949005609d80c5003e02c434f80b3002a2b6c56f88ed060a31349c385f30516317461b94730155031605880c5016504ee00a8c6b016202cc258801518d602cc2948015003e0e1c83e810598ba0e4461b40b1803e02c47d78104818b005412c8c04803f005400f8c6c8167005429c8243002a02c400f8c6d0a7221841238c18802b005405984d9260102ce05980150a720cd40628063003e0b241f78d0f015616fc7a0869f01d6416c09d8c77013614842f99387085e192466e8d01080a1bf41f5848522fe277c3b489d682771a7c3d68f568167005434f8539066a031403184d9015634341f780b3069231dca5783511a01031600a80c5007a136409d869f0a720cd40318c7707864acc791802b0ace2b0a09dc5bf0d3e14840ef95032821031600a8539066a018c0628d0d003e14e400a833500c61a7c01e84d902760fbc0b58ccf0ad6444c01581dd26c641f43ab829929be33720b5c03d09b242240eb8539066a018c66e869f070e1d5c7be8f6d0d46340401593bb035a444c51b8a4d04fe292a09dc539066a018c68740c58a72005419a80631a1a31dc059c69f007a13647a387951e464acc42985db0a9502b68fe888e803f02b400f80c502d61484059813b03a6470c1ec801b1d0a07dc0f08c4c827702b4059830d02d604ec34e801f018a2b640558c370f9e07ec62691cb270e1e9c4cc8c5c82d702b409d801f02d612c4635416b815a0cd429c80630d3a007c06285270cea05ac6088c1d26ce41b44298c151d8a373c0e883070cde0cb42ec8976827702b400f80c5027614840ef8f2d0e5602cc56c8a1a827714e4056833500c6007c0628675097e02cc186813b0b96422410781c50322006c01680e118d62b6461387cf0ad6313413e8c5d05e6263c1968a98827702b4059801f018a149c2598ad918d630dc3e785b723a6313448b8d71113a07dc62e8ff703ba09d49b140b38a7202b419a8063031d02b608280c526d6007c63580ad018a041409d81d10d3202cc29384b30156182c9b3903510a621442d887ef1c3e0c5452492df03ee002ca6081928413008c02f915912d502b6056818f803e306209dc01f18d6007c259813b016602aa0b5c01f0cea12cc608818f183902b608280c51ede02cc06280b1020a49fc00f84bf096614e405680ab11ee04ee1fa8c36815b031405881052a6a49fc00f816b18d5007e0628539002a0cd41598063003e148426c803d0a4e1a74889856725fa214c76294fc803f212426c803d0a4e1a74889856725fa21542298853106a1fbc76289e702760b8c6748cf5003e334c1348590803f015404d81cb0412036c76880ad00be007a171c567097e43b42b582e30c7a1c22171c09b00a6072c10480db1da202b42e5805f032a007c2168cec8277136497e88571142149c34e86fb1212188401e91130dd2215422988530fde279c259813b19d22cc467086eb0ab616ec42d885f079e09a60058e388277212426c803d0a4e1a74889856725fa215422988531d8a279c259813b04d10ace26c803d0a4e1a7488985670a720cd403182b324b216c425986ea8567136401e85270d3a444c4f382b31a1a15ac8448cce8567279c26c84b31a1a0dfc66e426989660dfc2b58cc682770dfc8768cd51d123362062c0c50276301211cc30d0d3a149c25992fd064e1baca178857000201a4450891d22263fdc31286211d26156c845413b8a7209a4062813b0a7202c40558065047103162938539002a279c19a869d00c6031463b4243866a018c60c413b8276090c602813b0a7209a619a824300c609a213ec7351435090e29c833500c613644f3950b18ed086613e8fdc81670414058853910c204ec178934703ba02cc2de8f430946093410c8e030d9905163539062820b0414058801500320514121852103a63ccc62e8c4d228a309c31382b3063e1f7c395883b09ee5202159c6271349051600c801501620514082824318ba30dc15980ab033e306429482bb87d605fe0fd85510f4205fc90a42b39f0e148444d8a87096602ac61b8c4d184e) (ReplayFast.packedGroup 6 0x37a41c58dd9090a0e2c6ec830d0d3a2f8c076850d240d02e600c8d0d1bfe006405c8dd9018a0ec465f40c58a3e2f8c003886f0476463a05cd5310167259c65f401f8c3e25ba00cc019015614e400380990005006600c860b003e376c7938d0e803f182c21486990a4e007c9f68c76803f0064305932b0d32149c9f68ca9160a0a5200cc01f17d6182c0038d0f0032330473082f11bd6139c2304019800e14a40a68deb17e208ac075860b01661a5c16e87292a2237149c587990faa139c0db84150032017c05c917b1e4900660db825722b60f94020938b0f26387470f901f1b0a2fbc05e81f7032e03443bb84f522920062059c1b70a52182c2a489e3266e08f46c283471a95007e34c801e816311fc24c84ab0f0d007e00f8e6105e2149c305854910a6201c76280b10a023402058c5270c1615244288e1f000e149c82893e8806b1274806401f803e00d400a8c76806b001c273863505ba149c305854910ae228418a9496803f149c305854910a61fbc9f68c77210e329200cd2290f361e04777879304ae1054174880f0ce20c4c1e54015a7161e54429860b0a9213cc0038051271606dc0a84007802a007c631801f002a006434f80b1000e00d4294802b183202cc63580c5189a01046f040c58a3a111456f8adb133e24f46f040b3802a006401a869f0056001c05983870da902ce00f80b1006a14a460c80c5021e029c059879b002e01743c093e3298a3132062c01f016200d42948c190a4a13cc623938b036e1e4c0598e1d002e016ca1680c9184e3b8461b40b3806a13cc00a801901621a7c16f4035803e005400c80b1006a31ac2bf851d000e028419a80b311e6256c8bf4035802a0064058801f000e028434f93ed015604ac3fb84d70241001e00385270189001e00380b1003e031401a810502570664087902b18d5043e0d581bd0b3230da082c0b1002a006434f80a70f363bbc3c087930fee135c00f8c3f18d648940874035800e005400c80b1003e1a7c36a8c6b0a3a16fc2bf8de11f1600d40cc84cf09ae1fda062c01f18d9001e00f944b002a0064058801f0d3e4a6c00388530b621e54762866f014e17640cc8f8b18d5001e00a80190162001c94d40b1803e02c460240b3803e2b7c56d8fcd0b7e30b48bf40b1803e02c456f8adb2a9d02c600f80b118d631b49e9903109ae187ca6340b1803e31b4a258ad9002a006405886d50166306413e8c5d0db231342899384816724d43e681048163007c636944b002a006494d885310ae3b143f788a1002a006434f938501ad020630f8079860a257433640679b9e214a01bd06d03723dfa00fc037002a006434f8067003e020403c8b0518ee330422480612126126c18683270f42493c26b88071d8a1efc3a48c3f197e09f436a8cb10346129c641876f029e1cac64787dd0b6e474c7d185e704fe247a040c01f00ce005400c80811a0a37cc33080150032424c3d388a10f421fbc76285290d3e099406b4081803e019c9ed808109c6382c30f8527002a006434f836b016102069ed801500321a7c6878dc500c2020200fc067006e005400c869f0166330400f80b300f200dc0629513197d031601b8067002a00640598cc10d3e007c00a8019006e02cc0338cc100f2017431a80c5042e149c29a869f060e138c28387bb09a2168c27e836d1ff6373c65885b706fa323a062c2650a4e005400c869f193a1b5409593668167019c00a80190d3e031409d8df30166149c00a80190a723dc447a869f04ca4e1c6f181f10ff61fe476287ef10d2035a09dd19d0189035e336866f0dc638e406b9462818b019c00a80190d3e03146f88df30166149c00a826502761f34573841c8277005400c869f0daa1574095c85310ae3b143f788a10a4e005400c869f26460c1c33782e528c61cc406bc25b02d5031600a8019066a138c9ed8e0b0c3e1b4c033801500321a7c06b86d5018a37fa06bc01500321a7c44094c31b89019e01b801500321a7c033812b01ae01e463b80610a5254044a440d781ae04ae0338037025601e45858b070b5504ae033801500321a7c29c85211ee2142c22288f501d6198c8ce8bcf0be61bf46bd948922fe378c395866f104a1b82033c03700ce04ac63b80610a52005400c869f1fa21c52095c06701af005400c869f01ae34142948eb31d9e3e5206bc09b002a006419a805709c64f6c03a954f07560eec17086a31e61020629488f880cf035c00a8019066a019c10b91690bc22f2c8174067802a006434f853911ea03ac0338df10daa02046de8fd1056a0d14a4f87fa810302046a181b3028e3e5444a87d51fa208fa040c26527b235ec0d08271290a378a033c51f2a9e138c9ed91651c162e541d08b44806f005400c8037014a1e6c77780a100f21a7c095950d002a00640408037014a1e5442987931c3e1e6c777806712ca005400c8d0f164a2c8471892952656043c371872d096e12d4a97891e8257028403c84e30243005400c83350d463db47be812b1c550206050807909c6020402e86350c0e403c268953909fa050c2b38015003200dc052879b1e0a1a7c0909421042e3c0417f85a322120d0a090c535002a006401b80a50f2a214c3cb87af0d3e14e447a8121265604ec36a82ff1a923d3c0a3822122a6360a090cdff1a96182c0c54081814201e42718535002a006401b80a50f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x251c9819267011e1a144f241398d3e04ea095c0b30ebe04ac0798539019600840318ca91962121463b85290d3e001c16a8e248257032c01080b3194a32a457984d70ebe001c82482fd194a32c4641862706f226e489b89ac81e7005405540cb816614cc00a80eb0b7e001c32d80cb00964d0c11480070b7e0b7435380f28197001c06582cf0166013c299801501d616fc7a0812189de194a079c64f0642528c45640cb81660054010853301d616fc65286271e823cdc003865b18ee223c1f980b88167005405980cb01e614e4090806302721a7c0959387015637ac687813b860a3f7c05c87f8827303cc6ed412b8a7203cc09080631bb61a7c0908dc511da343a090c0031be503ce09c80f3024214e403193870d3214842df80ab027634040f894fb0ff63374762812a827702ac34c8527000e046431d82d707ae01e209cc0f3270e3734090853900c614842df80ab19f23e1c69b81b1062a05dc05c8d6d111e04ae0e985f6824303cc00380eb000602ac5e78dd1024252c4682412180062f2434c8007023203b431d94ea81e703cc003852103d24c0a079c53901e6018c34c85bf01563e1c090812b1a0233c45908b25199e1214a338027112622542b387af0fb63e44922825519b904ae1b3830d0d32149c2908dbb171e121443791ff233207ec39585f91ac5048634c85271b9a36cc67c8d370c4e519ca61888f1126387c3d787db132a118c00582310179046634c8527061a207c45188a110021ea442b8343239608cc94d40f38d32149c290800701d6000c0558de31ba22f3c5e4848509de3c34682830d10de47fc8cc81fb0e5635ec06cc1d31e59032e00380cb009e036405984bb002a03ac0018539198232a465b8b0b160a2c240318c7704720c3426b811905ae193c02f924f0e921d0c24a876e819702cc06540d9802a02cc06584bb0006001c29c80ab198232a46588cb7160a2c240318c77061a08e47ef84d70ff2046470f81388197000c29c8cc11952329465b8b0500c61f3c63b40b3aa1e02cc5dc80b3000e196c63b8cc1059e13bc18a80b9111e54f205cce1f1ca607ca059c0150156001c32d82dd0166012c9a185212606066405c80cb1a1e3614294817f07d637aa065c00700963e1c9a182dd0cb6149c0658dbb0c4e2ecc8c784d7111e024c6808d751c3e0e02065c4b3000e0b7432d80cb09ae024c02f80d919e2125c66740d98a4e0a8c16d40cb97660c0c0bd8d628173000c05c8df2818b000c6f140b98006001c05c84d70126017c2338d048173000c682817b1af502ce00382dd015632c40108ca50c4e33045d9918f09ae224c04b87af0fb604fc23190ff1905019e2c094e68043000c65b4015800e000c29c80990239000e00380510042139c29c80c5005e03ac00180670156005405c869f01662fa449140b389ce15e40c38f29168a187ca2b402180ce14e400380c5005e02ac00a80b901663b6c6864015818a019c29c8007005e02ac05980eb000601440108cf9175601ac065933d002a4e2c34b879b0f2623143c08e1d064a1d5c6d990c905fe383433b8e1303ee35b430d88cf2525032e06288c9000d019e29c8007018a00bc05580eb00060364079869f024214dc8e680cb0256182c033412b80d63b6c5f494d4824314e400380c5005e036405980eb0b26000a079c13b01b3001c0598c771616000c06c87ff0a72001c062802f015603cc76d8cbf190606cc0598c7700d6000c30584e5013a1a7c0288c8f0b6e3d7470e8e5321be07dc82a82ff05ca094c0198137220503ce0628ca8816702dc07981210a5202cc0958539000e031401780eb00062eac6ec8143020636ca0a1c0c5175614e4003802f01d6000c02880410b161a5c99e8f7d0da214cc536954a825702e41d840f3824203cc095860b1e4e04ee00380c5175614e401780eb2a9e000a079c121000e031465480f3118504ae00380c50a7200bc07580031db6124a090c539000e0314087c02f0155035e06b866c820b095c70b82e904da0f143f38ac481af14a444c8eef01e2215c93780a7045a1522062c00709ca0d94001805105ba1a9c798865281673b6c0034003800e3b6c00140198166421a001c0191bfe006400180c5000e2fa44cb8370818b001c001865b003250e40358dd9197e14e4003802f01561a640628de9090a243a062c00709ce014425f8077081208645448d491df206bc01f8ef30f361e4c3cb87f71e46187c78287af09b61b8c99a8f0b1082159c43c80f70e6e0044388929c8033006429c80070006196c01786d50156376c34f80b900ce330205cc69f0029019e28f806b00a2139c41b80930ca227b200cc0070006196c34c80190a4e14e401780ab01724fb403340b9800e000c32d801900d6398433482f480cf14e4003802f015632a48368cb08033000c00380190cb61a642938539005e1b5405593eb0a91006600180190a4e14e4003865b005e1b5405c851f212e4d940e88db31ac63f742db80668173149c29c80070cb600bc36a8ca90d3a3f7442988571d8a1fbc45084bf01ad00660018265000e196c035809d00a2139c00c84b90fea2784705809102ba0b2c2b040198a72001c01786d519520fa47ee4003803237fc00c80031a1902ce9f089a48007259c00c80b90166001c29c80031bd232fc7e093ff1a920aac6e140b3803202cc00c80b90156) (q (ReplayFast.packedGroup 6 0x333c09f80bd1a1e0b2406281a90055031634f87610b1634343f68f66817b06bc34f913f0f2a214c3cb87af0f363bbc3c980430966149c97e82d9253a4a542c586250c42130438880d501ed02cea5e86271a1e1eb43394081802a03cc05880070a7227140478081000e0b5c0018cf901d2135c0598d0f01d61322059c043000e149c34c858b1a1a02cc0cc81af229e333a059c0e909ae54fa040c08109ae0054058800301d6001c29c89c5011e33c467c94bd0992343a040c0150162023c07488cb0101000e00180070a720d3c08e40b1811e005405880c501ae02cc0038539066a00bcaa282d700062f3c03580eb1a8602f46f99499064902f677c879b1dde001c8c783d5017902ce06b8003002a02c404780c5179e001c0358539066a00bc0758dbd016637cca4c800709de000c36886a30b2e3db2059c69f0006001c03b852714f239549f684db0c4602cc41f8817110e350c05e863f265e0c2472d40d78a72001c0588335021d03160018d04817b149c34f800700ee00fc77c87651e461e6c45084db144e19fc41f830b274102c60478003000e03ec682408f802a14a44e9808e81570c348e582330685023e00a80c5011e001c16b8539005e000c6e88d951756013c1ba8529227e1e4c70f8e250c9e017c90a80bd1ada07dc2e588ad045d023e00380c506ea0054047834f01d2135c26480e9227e1e6c777834f01561e643ea84d7000e0b3c02786b11f8e52ac21c8f31289e187c702806f231e19c406b8d590d0e1cac2a083e301621dd2047c0150006001c4b38df3011e13bc26440c5802a028400180c51b66374446584d701e20bdc75240c5800e0dd400a808f018a03a426b896701da0362078c6271de244fa076d13f0f2e399c8ee86270f361e043ef8eef01e2010c294800700ee213c33882af0bae0c3c08240d989923712062c0150a52000c6de804112ce3e146f982ff0ed902e619e87410ee1020e29080d88103000c0038539091e27146754035806a0d8a01bc1cd037500862b5815e802b001c29c8015004200bc04184b300c613bc05580c501721a7c040811905ae03b401b8d010236343c4a58ccf18b2429a08dc539000e00bc05580371a020bcc33a83f519ba074498d832d199e0c1c32340378c161a7c01b41198a72001c01780ab0d3e012c277806301da33c43138af3023234040139467214e159c4498ccf0fb6059c0f1811a8233182c0dc8f7f208503b629c8007005e12c2040c5390172018c686812b000e0b5c68685290d3e13bc0768dff01024b62076c539000e00bc05582d717c6343434f800701da0f5408c412b8d3e0da205cc00709de14e4031802f01d62eac09582d701721a5c34c8ddb0a663df43ab92d9027718cc19e88e88173001c9588dd919f20b5c09d8ba517522eac29c802f0156182c0758077117e4d9c2e5885310a221644038ec51c3e1f5c9ac81431b9a0bcc0e881bb041234dc87481b3027e283411f83370171050e3f484c1218904ee29c8007005e02ac30592f1038621cc42894bf0396387c104412b800e14e40318bab09de00bc07580031b66189c09586970d32376c3688f6d1efa45cc09cd00b08da11ac3a6412b8a72001c01780ab1bb24ac4a4140c58a72001c010802f015600540418063197e32a43058942810714e4003802f01d6000c05580b30c16020c65b8bcf2962000c4ab408380063742010c0070042031404180070042012c19a83750cb6005400182dd01325294277896d015604fc0499399254652e402f812b0daa04e4313813b029a050c6678cdd036616dc1ce414380be37940a1414d8c4e12342e582231a7a05f40cb414380be001c19a83751aea0bc401a87d906b104ee31380070cb61cd40dc84bd02b21e843e888530ad6333c294936725be24fc11f4139800e196c698856b036633c42948de51ac612342e582231b76065c20c847107fa55743be85488257001c025865b1a1a370c16e84ef0126017c0019399066a0dd415186531bfd032e2b581c0818b0bbc79d83948107001c010804b066a0dd432d800305ba020c0658bcf1a0a0264277864f0156024c951805f1bca35ec24685cb044603140cb847108d21df482140cb802a02ce0018df08107000c2948d048043001c19a83750cb6005400185390a46023c01080b3009e0b3c0558cbf18ee2c2c305812b0106320ca5f830102ce008c02f81831bca323c7e584271962330439a81390d324cac26083108107001c27780ab0c1615ac09c8cb10196214c41a808320f504e600384ef01562c2c19a8375048a194c660412b800e2c2c32d8c77073e02ac19a837511d6484ca6b8c8310a6323c180816701b63b147e581831962109c39a9199198102ce010808f002a32fc65286270165032e9958faf198102ce00380ab0c1613bc19a837529861324660408f8132001a00ac01501d602cc29980cb0256026c290842f0cc6023c0f485bf1e821d12047c539011e018c0758139027602ac34f809b0a4210bc33186491a022c9c24286fd0be645fc66e872b171904ee29c806319f104e607581390d3e026c290842f0cc616fc29986491e821bf48bf872b060a19bc05c888e827303ac6e680ab0a522eac7c385f31a6e35b40d882ba811f026c290842f0cc6023c0f480eb00062f3c3a2408f8136148421780070096000c0558de31ba2121434f81391a0a) (ReplayFast.packedGroup 6 0xc3ca66410b9fea042c01a90bd0ad623d481f91a309ae070415b81870f5a056215bc335067e0b440f4c5cb0d4e192c4588f7d0eda167c11184ab13e2197a085c1e9021605c465f41e982fe060c290809b066a0cfc15b419b8bd2179c16a85b50b6646da01ac0351fea062a0b8c51b1179042e2978f8e81df008418c40498eae1aac29989eb01dd00d601a8049021504b63c98e1f0755042e14f806d8d4a14bc05b93cd1efa1d5c1ea4049806a012414f4035a582063c01a806d021600bc47a81af02fe15ac88f913d2a3a135c30f8b63030d042e07484d702fe15ac89e812d0c3e061c1678fc680db00d4036802f11ea13bc01780b7035e0c3c0bd85330ebe1a8c3ab94f11eda3df47b394930e72142439f88b50bde17ac1e38eab04464654979406d806a1a9c07484d705ba3cc419a8861294a38dc0b8815d1dfe0d840858e6a806b00d43528ff280931ab429784eb1c4613fc19a837505ba52940b8815d29264d5a01ac03500da063c0cd817d02fe01240c341e58c4e032a0cdc19b0a6600bc5bf82db016e0b5c3ab86a303c9066e0bf819b063205ec187817d0a6602dc48886970eae0b5c0f2d409027704ec7be419b82f60c3ca79412181a6066c97c406f8b6e07ec7c9406d830601bc03680b703d2148404d85330b7e0f44a4486491e823cb433186fd0e560ccc873810480df060c9c3806d805e02dc29985bf1e821c3c1e38f7c806b079401a812100960cd443086a705ba13bc57c8115297201bc03690228243090c1eb8faf063100d619a88610242226c17784f909fe0b3c3538e25072a4ab401a412181e20b3c027833510c204820f2c33510c20794121823f01362ee4290934324fe046c10483190c4e0faca7283d10c921cac33186f083cb0f6435382dd022a0792085c64302150796353833510c2060c04d81e487b32ee404c82e109de1a9c07882cf009e0cd4430864f1c4a4a8c190803506c20c6423684690362211c7428a0905bd01262b5804887af046401082b08677012c9a1833a87ab13fc47443d38c5a1cea1e8c09b0a4210ba1e7c305113d0f0e29986a30eae22c41e189dc879b0fac8f9415582aa15321e5c4ff063504d602980db026a072c7eb43c98b8a073c06d902d12ea3e9c4fb92a905f90f1e1d48830878727ac76343b18b9614cc3ab86a313ba27ac1d843b987d60c621d8cec7276e065a1d7c1d105e6288a1d5ced902ab13fc35487571166404438b400783ce1fac1c482ed1e12163c4f4933b02aa001a01ac2ed00690dfe21a837e86b713fc33286630afa135211dc53306b5080617c89be825308b434d812b28d24e1413e8e530a3e04a203cc2db16fe14ac34d807904fa12cc476812b0402355c1c894af06310806100931b063108068768d71111e16c4729864c80f3147c34d852b047601e2034c69b061a14ac2428fdf23fe1fec3fc82011d8a387c434866f1c623904a038ff70c4201a49d2888b0c7d0e9e8ed87a0874306840db82de873f0aec8e540018a560c5493d80050002122a1cec1af05390d7e18a835e87370e446ab4393862a28ca1c6d1d30f4248521c5c02f055509060fb824087030c3434d8ff70cde4e241a192511dca503218dc31b08ed0906295824086ff017431b437d8b8e200a1bdc3a707710dc6271871a86db3de40df888f1126394c3d791a886d7223c729908686d314ac71f403b8076018415a912e833f067c10c4367833e070a1afc79f29150aee0fd81c0833f067c15d40198c3e00621accc451112362a013c69b004d0d4e843814c8103020410c4003800624da1a8c00308f50d3600188648693000c30643478006291a14ec00305390d1600187bc866f000c49c433380061092194c00328a90c9e0018ae0864b000c571431f80062d9218ec00317f10c660018de68627000c662431180062f7a187c00317b90c2e0018b468613000c596430380062f6a17ac00316f90bae0018b8085c7000c60342e18006327a16fc00319210b6e0018b8285b3000c59742d580061842164c0031ba50ae60018dde8567000c6ee42b18006330a157c00317e90aae0018c648547000c5e9429f800637ba14ac0031be909f60018da684eb000c683427180063512134c00317a109660018bd484ab000c6a7424780063532122c0031851090e0018c84847f000c5a4423d800634aa11cc0031a7108ce0018df6845f000c700422d8006365a114c0031b5d08660018d7c8413000c68f42038006337a0f9c0031b1107860018d64839b000c6c341c3800630e20e0c0031b0106ee0018d6e8353000c6fe418f8006351a0c5c00318d1061e0018dc08307000c65e417f800637ea0bec0031bad05ee0018be082ef000c637416b800631220a8c00318ad053e0018dbe829b000c6da41438006313a095c0031b1d04760018dc68237000c69941198006329a087c0031b9104160018b9681f7000c5cc40f3800632aa078c003161903b60018cd081d7000c68940dd8006339a06cc00319e5035e0018d1081ab000c59540c580062ca205ec0031a1502ce0018c1a8163000c63c408f800633ea040c52b062a0fac86680be8057000c0178d96802b078c025923d01b6172c816821d24e2538a003c38901ba079c1fc400381021a7c0798015016244fc3cd8eef0a72000c0758043000e27140478b27164a13bc0598cf1009e0b5caa293932972))) (q (ReplayFast.packedGroup 6 0x8d40c790f109fa13fc51f81a0805302e400a8075015e016c0e0802902fe16fc7c581e7031d00a679a84f3005102e600a807503ee07ec41881cc815f06640ce902b0399016e0578014806b03c402c810b002a01d405c831927161e6c7778735036e1744050833504de04540fa805b006a462c1ad4115813e0cd4137853312ea262401a82fb09fe0dfa05cc01500ea05ec00a833504de1d5c35584a5017200d2014c0290315042e02c801500ea0cd4137810b022a05fc09bc319036a172c04f8533002a14742bf917f0c92397c7a0951b084e2a9c376834d25de02a426b879708a6062ca45818e822b005403a833504de3b6c18e84548217005403a817f01cb172c0ea8f8a815f3b6c0bf4059802a01d402c82e100ea0cd413782db2a9d01d628b84dd1c45016600a80590ba201d40c1851f01ca459428f805703de02ba072c0150ba20a0419a826f13c2063c00a818b09be0c7caa7407580ea0394078c7050c95039600a833504de553a03ac0f1013e005419a826f00ea105c324866321ee546c1424075802a0cd413784ff01e200d601a864a80b3005419a826f00b2039408580751f0e060a085c01502160ac40e6817709be091a085c533002a14742df857f22fe3d04085809b07a24c4432486630dda53c436b410b8b7e3e2c28e857f22fe07ac39e829681cb139476d82b106aa202a02cc015066a09bc02c807585620c74aa740598b96027c29980150a3a0d2a00ac6a300290126960802e806b167c02440159fea0a7c00a80a1006a042c02c828300ea148c844816304560e1c1a892690f36208c07282fd11e625d44db8649259a0b544d7875710f615944e140e58632039413287571efa3db423f872b0846107c20d89ef13f226ec16a407583b62dac2c1836f248604da02cc29f021600540508035022a148c02c807505fa23cc32487571eda099c4e189bf1cf626bc13f89b480eb14cc05b87571efa3db47d6842b11b60b140d0405981420394132805906320ca4934879b10463df47b6847f0e56108c20d820080b3416caa28059060202dc3ab8f7d1eda0a0c68d80750e7504560858015014202dc01a85d10b06045410a831905fa26dc4da8f7d137e0f1c1e481b50d85045629985bf1e82160c18080b700b2416c08a88311efa11b41e38fa7209904560f38613154a42ea085c015027a0a7c0858015022a0ab40c386271c2d045600a80e9006a042c26b833510c204540ab81e902bd055e2c185af02ae05a477f876c82bf061c47a817f0382189c0db87ad03f616dc76e867082170054085813d869e0a7a085c29f05a20cd44308015006a03a426b8f3102160c6489f879b0f261e0470e88f5026607a40e0410b85a20cd4430838905da4bdc99f861f04be0d74190915d04f24c340cc856721e9005600a8085816e42ac09e4015802a02140c18387006a422401781d71f0e058c0c5831902fe05f439a8061038206b41f583cd079e07dc40d8a070495021601a80150a66058c19a83730306075c0428e6f1fb6058412884ff1e86084c77f8357063502ee0bb815f028500567fa829f021602ec7fa827b002a01dc01a8303056e3db47be86a3074a45cc26b817d1c86061a181c0b7006a036c9bd84ff076104d60e5813512f909ee01a94af0a6602dc13d87571efa1a8c1d488b1058b143c474427ba95e09ea00acff5006a00540c584ef02ce3e1c05b82b71d7a0a2a15bc053016e078c7b68f7d087a125405a84fd03410a2e7b68f7d0e8e0ea42e488b0802b00d40c581cb1f8a059c277827b02f6005213dc1351ef906868718dd51161042e05d810b034200d211dd41f0721068694688f5251a3e1c0e0817f0342078c18c873504f64a340f1831903821a9c29982ef0b120fac4d741a1a51a3e1c0bf81c103421a9c299953506321cd411d827b830e189c0aa423b8632070417785891441042e01a923d043a036c0e5928d066a0cfc299817b021505c677688990ce105561f594e4825b0e440f0410b821608ec27f804882171a9c02982f1070602d477f83ca81773fd40c1406d89fa471201ac03500da350a01ac035017601b414f803900c21a94274810a817704b40b880ba825b01b465b40bb853e01b605d806d006a00f403084e902aa04b40524155917a146c64140bb831e01b605d86a5006a01b4274803d00c2042e05287931c3e055205dc03500da042c115803d06060c4405287991c9e02ec0bf856b227a06f43d6819b8c4a18840cd41378a6620c43ab86a31efa084c22540bb807a0d3c0be80a500c21e4c70f83050175042e01a806d007a042c47a817d028e06bc77c879b0f261e5c3c08e1f0f5e04dc0bf856b239203da09bc30500c202ee7e480ba821700f4030833501d20cfc26b88f5028e3be43c987971c3e3874229915500fa070415681e880db04dc085806c827b22f427e84ff078504de0858035056e00f4030807703060a2c2b5817d026e443c72188331072061c70e8e871c9e41f40e080d30b6e069c2788fa30bce03f418c83e50e560ddc0ee82f3089d04de2b5809b096602dc26b87ad20fa070406985b7034e179c13d813d124221b4438861f030e0ddc3bb87af00aa094c07b828d027e16b4162859f026e24ea145c30f051605fa15bc07703060adc2e8856b11ea40fc8d184d7038253c43258f6d1efa167c534881d0b5d0ade04d817f02f6) (q (ReplayFast.packedGroup 6 0x14ac03c80e7038101e60608319026601bc34d802b00f2355c0b589e10b6e52bc48a80b8818301bc0158133018205b403c812880df04cc05b8349005601bc06d81cb0b9602ac0ca80e107ca1fbc173406f826602dc1a4852b0376039c07a40098b6e14ac1c685e500121f1c9aa402b807600ac18c806f0282048c44788951f2221a470f81330e6a05b47fb82f505d608f40df83790846108424184812736052c46c414180de09940158239063200849f282c880df00ec0158319026614ac0a08239045a050c03781ba828702ac0158319007605040998239037e053411680b702a200e40a3834901c246ac2b593db05910506099816d11e904a60998123111e387c849816d02d5048e8768132818300bc09990ed111e387c849818a8057048c060803b04ca04cc094802b018205040918133061a14ac07380ab073e104410c4141826614ac01394b3215a15ac26b85b7000a0822091c02b018200ec0998889061a14ac01480b702d6091407381b30282070a060c03b026600ac1868029016e030447a8123036605040f082f3065a26aa0a0c1d12149048e08d85ff041103060158133061a14ac060823d01cf05a400680118022436a060c1330a5623d4037c06f001a2afa015c1330a5608e401580e703a207740dd80c1045903d601d822c81cf17b40a640ab826613bc002402b847204cc05581510056421c3f88e672802001427282c8805708e40558151005604cc29581bb018316dc06993550f8e179400680e6815701841b4813280bf0c142e5923d181607dc1f283a7018101260258fed2971002e3588464800b14ac0578029016e0c5400287a10ff6002c02481b301ea02fc02f812306320744246832d02fa1a6c0558a2e8247012c0b68af902f903d600280e18f420c54295904f03150126057852b062a00143d0818f234e48f2009c83b10723bbc727819b0ce1002e02488f4800b0c5405780490fde002c00288f48017172c7cb8c0a800b02bc18a87ef2192001408d8055047e0c2c76281a70b96174417282e704a60f94005831903a20bcc0ca819301be03841118291131e44b41e985dc80171cd40b68f790ce208e434b861f024500160578ec5062a1fbc86481a7010e14ac0d9800b06321cd40b6867105ca0b9c9fb861f000a003c009825304b609741f683e7108a16cc0a1805501ea0ddc14781ad05de06842b582c881eb06cc07e80f50ad615b40a08149054638ca0d6c055051e0a3417782d702a1050e0d987ef062a053c1a9856b1f8e068416e814281870aac24682c8801702bc05b81d103663b1418a87ef2192069c29585cb0052174417282e70016004c12983e5108a06540c9801b01c207dc06187a50faa061c179898f143a0ebc196856b0ba6123471482aa834f147c705861f1c6219c439a831913163f640a641a18072051c8d5416983f6474c4aa40e783762afc11c40af8002060a024c00102d2060c01dc03b02d205f40b486f5038201240b485b7015e039c18c81dd09462b9ca9a824d0482046a073c0490a560e42057c4af015e15ac02381a701a616dc024852b0966039c127813f235d039e05785b7009214ac25981f71f2501260b4813280770cd40248169015e00a40c584b3007606a429590930f42063c84491d3038100ee0d48061096614ac18690930f421e9c3d188a10342061c01d82b501cd068676284b30d361a0c7bc91d30e920c640e081dd03424d8a0b4d377000205a485581ad1952424c3d388a11e0a1e84762822b21da0e020d6c001005233020b4d2c100023012057c169299605a400080af030600a428f81ad126a226c38383190e6a06a4295812d09c6382c30f836b0ce106b69ed8133030e22240be41a386321cd40df83790ce2224c3d787db215d02be0b480af03150686107829882d305a49bb829e8303071493e86ca82d3000465b415382a6076429684a70d5e153427e939105220cb419c416184ae22e20afc56b20f647d407c4157807e06f488c413d8d664f3200ac01521260b22000c001026f4a34099c0290351005600a8232822f196c0ff41158cb6062a085c1bd03560822072c0a701ca1e6a078c53521f50396183869b1dde3c143c08e31068238e430f89a8817309cc0a74075813a20f202dc00f1c71016622987af237100d634d90ed28ee07c2014c01510c600a400a81a300b200d400a8029015e02e418c805b0f2638743cd878100ea02841a880e5047601d40bf40e580b2070205cc387005102be0178365058d02162fd802e80eb005476d80290b1a00d402c805b0f363bbc28e83fa80b7045c7a3824480b341f4014c08511ea0164014805b03824a143cd87930f020602014c02902f9016e47a85cb00b600a402c807502fa4e2c3c98e1f116207dc739818a80eb016c02c818b00ea3d1c3c98e1f0b960c1477a92c680eb016c02c8029002a09bc15980e5026d016e02c80151db6016c47a817f038207ec11a8a89031d016e00a805102f60c3c325859f0746552a02cc01510c600d600a830f030605ecaa740298052005403a88f480530164050801500ea00d40148319068a005403a80a70f361e4c3c08e1d02660702014c059006a005403a805b057600a400a8075066a09bc05784fb0f421d5c35584a505061dc43a0833d0f960bfc963818a815f005403a81c080b7016401a8029002a01d405b81c103f6) (ReplayFast.packedGroup 6 0x95ca1d403b800200ec06c803d0632015402484e100bf139413a4049800200ec06c803d00920c6202ac0010076036401e831909ae012602480ed00a600047c380d70e6a0554a72820307ca14fc9bd40538002187c3138e0b04e90126000803b01b200f418c802906f206c402480d726864d6c101404980021cd40108275065e382a01ec00100760364025802905e254d4a988113091a03b413a80d703ca080a01dc00100960b3c9ff8bb921d60bbc13a80d7033200ec26b8577003a025c35f861f050e04fca9a837710ce03b201dc00121d606645dc80d727fe09d41778029007654d40e880ed0022080c8878047019620e430f946e8077000487581991772035c177802904560c6439a803b01da072c101810d0b6e0fac30f8170807700045dc80d706321cd4875819927fe09d4177910f008e15ac41d88391dde3a1c367867080573b6c13a40298002026406e4005800a08ba00cc0650351005600081150165004e3e287c30f021e642aa82e880230004076856b04e900160028011251a0aca008c0010022196ca2e80d680234a340bb4005800a00440098015138a0a549ed82b1060e0cd400a8013138a0a54272802f045201ac008804f0d3609dc3fd8341055a3a4435c8247073a04fc779920101ca187c3cb837709a61ebc2a9401580260044027867500d6155c52e40138d36000406b83070cea0cd419689c88023000434d83350cea004406b832d060e2722008c69b066a19d400884ed0aae1fd417b86af1379004634d811d09de0c1c86487811ca61e6c3fc922906820ac415687f4800b00040088c1d02ee004c604869b0009004e298940e80231abc0bb4005800a20b46284005800a1e6c77792951c621b8c3c08f0504ca0c1c4878e3924ba0d049c4825b0e26103c15e800b9dae1f92002c177240244fc615900118cd0006029803b211e02bc000800b000a005401492d51e36004c01580290016000400c80ff0c76424c3d1845300c24b5400a80051f0e4dac69d814700720044a454019803200a200ac0150053001400dd19d053d005600a8019800a4b5478d8c62802b14849ba800100161a6c18690930f4e3c147ef800500320004005869b000a01842958f87271e09a413880150101001601e800b0a4200140ef8f2d0e56000434d80ad0cdd0016005800111ea001418c93872912159c01381868017423c099400580d2000600285bf00023e1c290813700be4674946829f10c205ec0c7872f063200a447a800b031601b400d400b801613bc36880488053017c0028001251a1ac429085bf00ce002c0bd8861233a3d2c02a85bd0052380c30b406d834a034c0a3890d00da1e8404387bf14f6102c090401b8382074c00d8f33030d01b60fd8fe11219017e029817c807b14b4290878c800300f400080f300a714b498c8004807b00040c180050a3204f2002c005000232fc9bb803b800a05fa015cd9d270e0d62014c1df243e169c92c401ba48a020c2b3872b02b100668ce827c802b001400c81c5010a0c3400d85210b8a491404193d50e721cfc9cf85670ae60e2c00a82590dae0c64030803911121e843d3814f010e3c14098862d06860ab444287b9216603441bb840d01f9006e0028177052a22249ed811c80333bec38382948027146c97f856303be504479685a726bd004603e84d7055a1abc32f400d8b921c842094005a51a001405740098c5e1e2a002c03b11ea04cc00481c10156004418c873502660064006802b002609c41228315000a4e5401e80e109ae046c3f78a0300aa0bbc00d40138032004c00883190266001426b802900a6018481f8369029d014e2e882ab0ad602ea014c133062a00ac02a82ef01c21cd476287ef0ce2006e172861f0549006609984e30009004e009827d001a08f400883190266138c9ed8e0b003204aa009c00d047a004418c82f505d61cd42b581bf0266001400984d7221d0046006802b026612344c58011047a017c13e4011801a0744015848d13160bc419a81330a56172c00881910326006c1fb80b509f2001430484d7005209c4061806106bd00a6099800509ae037c19a886100da09140708e4d007a20d408d84c7059a4e32008c00d0056123409981f700a600a42b3856b0022091409f8005007a135c8584029801a00ac246802900db04cc02fc00509ae443c41a80e080a700ac4c58335026614ac13880c30072051c00284d721b9004610e8223001a00ac24682f1066a218409980110ad608fc122800500c200f407084d706d220d408d84c700aa187c98582c1077d004600681d10056123401481b3002227fa014c133048a001401e80e109ae47c2008c02b091a051c0c5400d801a0c64a9a802a801b00340dc88f4801b00ac099852b001a1cd41cd81cb01b610244b6816b00c20da402f812a801b004401581330a560034030802906d243ac09640298022014c06d87350051017e1778f3300da28aa014c40900560cd4430809b026600a405b896b0b96088c10e906b238a1004363805e801b1cd420484910019017e2218392801b04cc006802a802304cc18a81cb005614ac39a800d00c202fc3d08ec50fde19c4172861f04a600448f1819e802304cc2958735039600ac04d9395025a0bbc1688907020d0036295896d06cd0026004800d0a560044004402b826601bc015852b00be00ec099806f061a)))) (q (q (ReplayFast.packedGroup 6 0x196c03482650812130c0078567000e01aca6e8ecd053e135c77e4069836a06e4158400b801606d40d882e322a2090a005c00b00cb001c76d806c8017002c0138117064614dc7a7821f004e41940388323064a0c9c9208144801709942048151090a002c122837905fa26b41c789b0804300a414f802100ca063c03481871ede03ba034c29f076e019614f806900ca018a034c021053e06a4014824900c500860e080690042062a036c9c5053d01a614f818f291a3a1c3cc8839246e00a40c19401076e061a033c0cd072101867b6843d1ef90006000878e80bf000410340558002343a029c00119b901360008c7680970004667404980023062023c0011a1900ee0008ccc806f00046804035800233fa019c0011a1100be0008cf8805700046784029800202f2013c0010165003e0078021853e007e4e28006803b0b4c1618bad051100460de829c801f51d476d80510022430477384e5099e13e427f84e5000e196c01782f70c3e01dc0078005003a00840958e19003d0086003865b00ee0104052879b1dde1e0446e82b91c2e19b48648671052619ec4538ab6803b03cc00e8118803f0534718810e803b0e641894013873a06cc121400f932e01440358923001e024a008c01109ca17f42d44011800e265c0288ee709ca133c27c84fd0c120a64300859b0e19003e32892ac8017073c1e4897c800f0004003808f05b2035400580b10096003c008801301ae00749ed894b05e609d407694f301d61a6c853861f0bc50076000800f001602c427782d901aa036400e80eb0d46553c201401d800213bc00580b100a6001c1cc808e80270004008800b0162026c003808f05b203542908edb270e145413a80d928d203aa008c001000e023c00880d705b2035400580b10136148428a80eb0d360c6401780dd0692004c395808328e6080a009c001000e023c34d802f01ba12147da40118002001c01780dd0632003c00580b109de0b6406a81b9002603b4008801d218216bc13a813f0042036400f802701d5007e27792d90d461d5c299813a803b000400580b1002600440768007005e037418c81b90ba2003c27782d901aa007c09f802701d653c400e40278002023c34d90ed11261ebc07c837901b24f6c13a8349008e0db200fc0010026001c01780dd06321744047800f001602c427782d901aa4ad42af801d006a03aa00ed2d92a9e433a009c001000e00bc06e8319037217440478485001602c427781671d7a00d40758135051500462b390c10021003e000800f01d60b6406a86d102723df2007c001001e09d4003808f05ae0364156826b04a6009c2b3800b0162026c27785af0b52059c04480110676035a007c00109de002c05882d701b2014c16c80d523c63b6c8608e0b01da035c2b38651008a1b448058fad0345002e0008007005e037404782d901aa002c13a80511db6035c9c5879b0f02003c16b80d9270a432407582ff267a121a007c001000e023c01780dd001609d476d80d727161e5c3d7879b0f0213bc87f80ed007e003c06c938511ba3164075400f8002025c09f8051000e023c16c80d5020645e431a80eb0ace0ef2005c001000e023c89f879b008650a406c8001000e023c01780dd227e1e5c73387af014213bc16c80d5009e0b5caa2940529720074076813f02ba06bc0af80d700161d0c24a86f880170c6417c84851362022c14340078002002c06c80070f36007c01d80a70161001e000800b01b20b3c01d80b1000e003ca888274801f187ca8c80e8800f000400380ed007602c400580d9003e3bcc7778671001e035c00980010016036402782cf007602c416c80d5093212ac810809309ae03a401540138d2e497a007c00100160364777803b016219c400380ed003e3bcc89e873504ea0c640008697001603641678d5905fe0bb43c082e504a618d49d4400780021e04777800b01b20b3c003831905da083497b400780023bbc00380d70e6a3de433880010d2e002c06c82cf2291001e0008781006e080c00580d9003e0b3c01d80b105b2035400783b5076616fc0038c7106320fac00982e70d6e0bfc0fb8e6b0eb611f414c8e7f1fc9003e2df80010f0200dc101800b01b2001c000804903ce0c643c0803704063bbc00580d9003e0b3c01d80b100520b6418480c501aa39f41f5801305d21adc007825b04ba07e40fe81850b7216ec47d803320420f041c2881322c21aec30f87330ce100ce000800b01b2013c01d80b1020200cc8ab810909ae08140748274809300043c080370406002c06c801f059e001c63883191cfa0fac4bd400780020b3c16c80d504a609841748007077100de000800b01b2013c16c80d5013e17140e78d5b01b6059200fc001007602c401482d901aa06bc0ce81b5036e03b4101831901ae171417680368017007c3c0800a803f000401d80b10f3648a2005c7df0016000401d80b1003e09d4313913d01da00a40db8167009a012486581608017000401d80b10082007c13a87df1dde189c01e8001007602c4020801f04ea0cd403b87df1dde189c12b89c705ca0ba4338826d078a0a4c38986e700160afa00fc001003e3b6c06b401f8002015418c803b0162010401481b701521e6c777801f1c750156000803b0162010401481b701521e6c77782dd094a1ac4a8b861f08810126000803b0162135c074805e807b) (q (ReplayFast.packedGroup 6 0x63c7c3817f23c61cd4601829e801f003c0e0401782f60cd40ad400f803e003c01080170416072484a4021a4fe0c5a00bc01711ea007c00b87ff0033006400f400f803e005c000800f0ffe006447a400f8d62003a003c01f11360bbc27c88ab000d003e00b833510c200840178029001e39ac3b987750e3200b2017ca85003d003e00f87cd002e003c1bd4029803e1f3400b8029001f13e49bd800e805b007c91f8f6f04cd005e00f83df002d00ae4bf807b12e5008e11b897c80431af436392c508b2559200bc021003e008c35a86550a6200a40008221247e50b4426857b012a3d3c0c68433002e54b40934029803e01c410d80c88043008400f402581e2007a011c09d003f4a3401440138002311c00184e90002311c8798002801b0c8c45984ff1179001e1668362800b174400081990742383c0094001801a000400f802c80030034003800500020132002c02d0a360602000c025000e422401e800d000200ec840879b1dde0012000c001001a41f402a4001808600b4012800d0d3643843578001037a3c3c395899b006d00060ba800d0002129c0174007800e0034029400780820034016800726d201347a3879b1dde0014006802d000e4da40268f470f32393c01281ab0b6e00cc32a816309d2153c7d585672a3a179c0158735006e3fd40a94007804a16dc006822b008201140698007009a3d1c54f88cd0f361e5c22f8eef0f5e008c002c03d005a009400686af0009008e9c081570046114416a4045801a012a020c02d25820034024403da99600b2019d0ab0059001e0068006804b0094847802d801a00a2012c00d008d008e092805e801b00341158a35066a0eb401182170a6a0444198400d8066085c8b48535001a168c98b400d801a1d8c0168024801b0df410b91690a6a027427185af007a0a142e4800d21f100f60b784e306fa085c8b4853509fa0a649c887552462033c819829b054e1972019c033005a1d8c2d684e3004900ce10b86030eb645a49188073244d00b610b91690a6a508498b80332a2a11e401686028067085c8b492ed0a6a308a016c5a50a090096031829e804700cc020802d004a1d7410b91690082489c1be8022804b085c8b48041244e43e414c85c90b8e00f4011c023004901061c388c7220a018c7f88295059222bc2e5821900ce0c6201ec6a51d8500d61a3807f0216091a019c655061d008e03880170046085c8b4853502de00cc187807480671d8446982990b4a05e2012c025002e40cc99e905906e100be1128774805b14c44104027844e34b2010c51b0a62088491f8f6f038e3d3a00fd0ab005d007631a805d21f9006e29685350051005611c811b04e60952007c8f5004205fa003d377005100167fa80050066129c8768034800b3efc3ba868b0065000e00183190316001c007806b013a001402289c503c6074414f84e50aea4f6c9fa91170fea0b2c131815d01c60232002c0150316001c035800f000a08842e58677003601b432d853500d61ae4302940b0fa5006e2d19208800b005400d800500ca062a00dc1830316001c036818b0742006c0078587069a028c3cb87990f5e393c0e0818b001e161c2b38fb1004e063a00dc18b000e196c0be818b000e00540c1800f0456271414f85871db6001400d8013031e00540c5800700d64ff400f401b8316001c00d822122d1006e00a818b000e271414f84e500060c6400d8635208e13f4027843b00d6196c1108677237e0cac3e9801d05424a94146842d0325006e0c58007138a0a7c27290a30316001c10f800306320fdc4e2829f001e013c27e84cb032e064c01682d7254900560c5800f000e271414f8015066e060c2728051013a01ac9ed911d296e1fd408f8091003606240464027846a08c48a94015802a062c1158007138a0a7c00785871db60e742b38247014e1e6472787ff13a2082200ac18b000e01ac11589c5053e3b6c19b800f0b0e0e7400a87970f5e009ca4c803f0ace00f40e69153027e1ae476d831d0da2402a01ec18b0456001c4e2829f1db61394028800f0b0e0e7400a87970f5e1e647278027007e159c01e86970082454c917823104690106003806b29320cdc18f8446807b062c1158007138a0a7c76d800f0b0e0e747dc8014804f062c3ff8006803f00fc007856701521e6c3cb87810f5e454c07b805b03e5006e1dd94a88007062c003800f000627142bf829e800701a4001400ba7b60a7a001c409000e000c005806b0cb6007c334829e802b02a49c5803f048d002e003865b029a121408e811b0366041407d84090456002c0fa811912fa25d4003865b018e3e9c50888d1012e0a7c26b911e8017001c204822b23620112004c09d0a05000e00180090b06003c00582e3036a0104054879b0f021f7c77791cf053e189c01e400b80063e1c004c009002a002c001802700c6006a00ac0090029002e001822b081201bc00581ea80df002412283790362000c132806f143e099420482fa80df10245ac83970be90026032800384ca1024115818b000e003c32d8009055e001418e89c5053e161c27283970006091c08f81b103ea0bf450f400983160024034c007001e161c036400983161024115806f00d20022037c0070cb6099400f93e5053d011600394b700d900260078567000e01ac121912722d60de402282df03ee0022034c18b000e) (ReplayFast.packedGroup 4 0x5c48d81a88073000c00b810f00821a6c183803906821fec3fe87ef08a61e7471c404d8006005c15a810f0082013c026851f00ae000c00b81b309c6134498a861f0ace38c402c8892809f000c0208039021e147c02b801709ae46742689315023a187c2b381b31c62223c4498e530f5e24ac71c404da33a0472005d3770032002a016c0010036258c016897c802701dc0b9400f801e004a025d08f0031005600f801480231744008404984560e7201ac01f0069011e00f8254808b007c11e4043803e063a020c01f023500b6019802c803f009400088f50006005c00f81832a7254ec30f8929030d009600c829e803f00648f1829e800f001c0124005800a007a00ac00700290026004801e807b001c369403b8552007a01bc445003d00ce239801e805f1b9400f402d800e3e9a014c7ff003d009e097801e804745ac00f4021a3ca007a00cc01f000e018a00bc00702f9003e035801e800f0004003400d9306008c4b14007800e005c006800e802f3ddc359800d000e003e050801911e9003600f8017001a007a003d28d0d62060c000801f02f60cd4430853523ca009c1bd83bf000e0c64178849d288d001e00f853506f605ec19a8861004e47941df800f0956001a007c187003e003c47a865b0026095c1f582e90fe2394c3d7888f14ee))) (q (ReplayFast.packedGroup 3 0x7b4009c00d12fa0084000801f005a258c2508012801b006c0058009003a4a340018017090a007c115847f0042001c01a81ed001a004c00a83db12e625e46a88986803b000494688f48033002c1704015804e0f84009400980120054a65857f0a3a170c271803100022dfc14b40158096005428c829e802b4dd414f40098096002c847829f0afe147400f822b001245fc921874303d6001e014800680174ddc00c829f26ee002c9ed803d11e9002e9bb8019053e002c28f803709c646747be8f6d262a39ec030821080174ddc00c829f0a3e000c00b800b028e011c34d801d0029002e00593770006006414f804d0072) (q (ReplayFast.packedGroup 2 0xa006c00700020062003c0090002007c003800f000608a40228011007e02a43c98e1d0076008a003c009001a0284000801b003e00840128017045201145bf82db00224204003879303da38744be8013007600cc09f802f077e138c1ee802a802f005c00ec1470085005e004801f009200040508015800e) (ReplayFast.packedGroup 0 0x9468009003e0004003800d0006003c00582b1000a0052007c00d003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38419 : (runProg 6 (evenMask 217) (s38419,get4 s38419 0) p38419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h35 h38 h47 h52 h54 h72 h85 h99 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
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
  have good : Claims4 f s38419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z732,Z4917,Z732,Z732⟩,⟨(R Z1495 u85 85),Z6667,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u111 Z2430 111) u112 112),Z7806,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨(R Z164 u8 8),Z3763,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z926,Z5361,Z926,Z926⟩,⟨Z1608,Z6906,Z1608,Z1608⟩,(R Z2829 u53 53)⟩,⟨⟨Z486,(R (R Z4006 u8 8) u72 72),Z486,Z486⟩,⟨(R u21 Z1149 21),Z6062,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1893 101),(R (R Z7119 u35 35) u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z640 u5 5),(R (R Z4759 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1344,Z6319,Z1344,Z1344⟩,⟨(R u108 Z2155 108),(R (R Z7362 u35 35) u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u111 Z765 111),(R Z5090 u22 22),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R Z1525 u22 22),Z6748,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u54 Z2547 54)⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u91 Z973 91),(R Z5437 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1645 128),Z6940,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z510,(R (R (R Z4040 u8 8) u72 72) u124 124),Z510,Z510⟩,⟨Z1183,(R (R Z6133 u35 35) u99 99),Z1183,Z1183⟩,⟨(R u101 Z1940 101),Z7182,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z675,(R (R Z4785 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1377 27),Z6394,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),Z7438,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z806,(R Z5169 u124 124),Z806,Z806⟩,⟨Z1543,Z6781,Z1543,Z1543⟩,(R u116 Z2621 116)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3863,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1016,(R Z5677 u124 124),Z1016,Z1016⟩,⟨Z1726,(R (R Z7007 u35 35) u99 99),Z1726,Z1726⟩,(R u121 Z2932 121)⟩,⟨⟨Z566,Z4156,Z566,Z566⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6198 u35 35) u99 99),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2028,Z7246,Z2028,Z2028⟩,(R u128 Z3197 128)⟩,⟨⟨Z691,(R (R (R Z4811 u8 8) u22 22) u72 72),Z691,Z691⟩,⟨Z1394,(R (R Z6500 u35 35) u99 99),Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R (R Z7531 u35 35) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u65 Z866 65),(R Z5316 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z6837,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨(R u65 Z450 65),(R (R Z3975 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1036,Z5998,Z1036,Z1036⟩,⟨Z1857,Z7062,Z1857,Z1857⟩,(R u57 Z2950 57)⟩,⟨⟨Z603,(R Z4724 u124 124),Z603,Z603⟩,⟨(R Z1252 u72 72),(R (R Z6260 u35 35) u99 99),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2100 121),Z7310,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u111 Z3257 111)⟩,⟨⟨Z713,(R (R (R Z4846 u8 8) u72 72) u124 124),Z713,Z713⟩,⟨(R u91 Z1428 91),(R (R Z6572 u35 35) u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z7676,Z2348,Z2348⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z751,Z5061,Z751,Z751⟩,⟨Z1500,Z6725,Z1500,Z1500⟩,(R u111 Z2434 111)⟩,⟨⟨Z175,Z3786,Z175,Z175⟩,⟨Z931,Z5372,Z931,Z931⟩,⟨(R Z1629 u64 64),Z6917,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2845⟩,⟨⟨Z492,(R (R Z4012 u8 8) u72 72),Z492,Z492⟩,⟨Z1155,(R (R Z6067 u35 35) u99 99),Z1155,Z1155⟩,⟨(R u101 Z1897 101),Z7135,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z645,(R (R Z4766 u8 8) u72 72),Z645,Z645⟩,⟨Z1350,Z6358,Z1350,Z1350⟩,⟨(R u108 Z2159 108),Z7375,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z771,(R (R Z5099 u22 22) u124 124),Z771,Z771⟩,⟨Z1529,Z6756,Z1529,Z1529⟩,(R Z2565 u52 52)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3833,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z982 91),(R Z5460 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,(R (R Z6973 u35 35) u99 99),Z1649,Z1649⟩,(R u128 Z2893 128)⟩,⟨⟨(R u27 Z524 27),(R (R Z4048 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1195 u85 85),Z6137,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z7193 u35 35) u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3155⟩,⟨⟨Z679,(R (R Z4797 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1381 91),(R (R Z6459 u35 35) u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R Z7453 u35 35) u99 99),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z825 u72 72) u112 112),(R Z5184 u124 124),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1547,Z6785,Z1547,Z1547⟩,(R u116 Z2676 116)⟩,⟨⟨(R Z348 u72 72),Z3873,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u116 Z1022 116),Z5958,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1737 u38 38),Z7039,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2936 121)⟩,⟨⟨Z577,(R Z4178 u124 124),Z577,Z577⟩,⟨Z1229,Z6204,Z1229,Z1229⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7259 u35 35) u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3211⟩,⟨⟨Z701,(R (R Z4822 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1398 27),(R (R Z6533 u35 35) u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7544,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z904 u22 22),Z5329,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1580 91),(R (R Z6848 u35 35) u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u54 Z2764 54)⟩,⟨⟨Z463,(R (R Z3980 u8 8) u72 72),Z463,Z463⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z6022,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7076,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 Z607 108),(R (R Z4737 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6286,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2126,Z7318,Z2126,Z2126⟩,(R u128 Z3305 128)⟩,⟨⟨Z717,(R (R (R Z4869 u8 8) u72 72) u112 112),Z717,Z717⟩,⟨Z1450,(R (R Z6580 u35 35) u99 99),Z1450,Z1450⟩,⟨(R Z2355 u38 38),(R (R Z7699 u35 35) u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z755,Z5075,Z755,Z755⟩,⟨Z1506,Z6733,Z1506,Z1506⟩,(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨⟨(R Z189 u72 72),Z3811,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z935,Z5417,Z935,Z935⟩,⟨Z1634,Z6924,Z1634,Z1634⟩,Z2856⟩,⟨⟨Z499,(R (R (R Z4022 u8 8) u72 72) u112 112),Z499,Z499⟩,⟨(R u21 Z1161 21),Z6080,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1902 101),Z7146,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z666,(R (R Z4770 u8 8) u72 72),Z666,Z666⟩,⟨Z1355,(R (R Z6366 u35 35) u99 99),Z1355,Z1355⟩,⟨Z2163,Z7405,Z2163,Z2163⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z784,Z5111,Z784,Z784⟩,⟨Z1535,Z6767,Z1535,Z1535⟩,(R u116 Z2581 116)⟩,⟨⟨(R Z296 u72 72),Z3840,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z995,(R Z5495 u22 22),Z995,Z995⟩,⟨Z1653,(R (R Z6983 u35 35) u99 99),Z1653,Z1653⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u91 Z546 91),Z4128,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1199,Z6145,Z1199,Z1199⟩,⟨(R u101 Z1988 101),(R (R Z7206 u35 35) u99 99),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u54 Z3175 54)⟩,⟨⟨Z683,(R (R (R Z4802 u8 8) u22 22) u72 72),Z683,Z683⟩,⟨(R u91 Z1385 91),Z6470,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z7502,Z2276,Z2276⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z829 u72 72) u112 112),(R Z5191 u124 124),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1552,Z6800,Z1552,Z1552⟩,(R u116 Z2686 116)⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R u116 Z1028 116),Z5976,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1761,Z7045,Z1761,Z1761⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z591 u44 44),(R Z4363 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1236,Z6246,Z1236,Z1236⟩,⟨(R Z2060 u72 72),Z7281,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z705,(R (R (R Z4831 u8 8) u72 72) u112 112),Z705,Z705⟩,⟨(R u27 Z1402 27),Z6538,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,(R (R Z7643 u35 35) u99 99),Z2329,Z2329⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z910,(R Z5345 u112 112),Z910,Z910⟩,⟨(R u91 Z1590 91),Z6861,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z473,(R (R Z3988 u8 8) u72 72),Z473,Z473⟩,⟨Z1135,Z6041,Z1135,Z1135⟩,⟨(R u37 Z1878 37),(R (R Z7086 u35 35) u99 99),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z611 108),(R (R Z4751 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6310,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2140 u44 44),Z7337,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z721,(R (R (R Z4887 u8 8) u72 72) u112 112),Z721,Z721⟩,⟨(R u21 Z1461 21),(R (R Z6596 u35 35) u99 99),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2376 u112 112),(R (R Z7735 u35 35) u99 99),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u111 Z760 111),(R Z5085 u124 124),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1513,(R (R Z6739 u35 35) u99 99),Z1513,Z1513⟩,(R u121 Z2523 121)⟩,⟨⟨(R Z193 u72 72),Z3817,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z964 91),(R Z5422 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1641 128),Z6935,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u54 Z2862 54)⟩,⟨⟨Z506,(R (R Z4032 u8 8) u72 72),Z506,Z506⟩,⟨Z1168,Z6106,Z1168,Z1168⟩,⟨(R u101 Z1933 101),Z7174,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z671,(R (R Z4780 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1363 27),Z6372,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7428,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z798 u8 8),(R Z5135 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1539,Z6771,Z1539,Z1539⟩,(R Z2592 u118 118)⟩,⟨⟨Z317,Z3859,Z317,Z317⟩,⟨Z1006,Z5521,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6993,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u91 Z555 91),Z4136,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1208,Z6186,Z1208,Z1208⟩,⟨Z2011,Z7230,Z2011,Z2011⟩,(R u128 Z3187 128)⟩,⟨⟨Z687,(R (R (R Z4807 u8 8) u22 22) u72 72),Z687,Z687⟩,⟨(R u91 Z1390 91),Z6496,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2294 37),Z7512,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z840 1),(R (R Z5295 u112 112) u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1559 27),Z6823,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1032,(R (R Z5993 u35 35) u99 99),Z1032,Z1032⟩,⟨Z1831,Z7057,Z1831,Z1831⟩,Z2946⟩,⟨⟨Z596,Z4539,Z596,Z596⟩,⟨(R Z1248 u72 72),Z6256,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2067 57),Z7299,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3246 128)⟩,⟨⟨Z709,(R (R Z4840 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1422 91),Z6562,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2339,(R (R Z7654 u35 35) u99 99),Z2339,Z2339⟩,Z3488⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,⟨Z920,Z5352,Z920,Z920⟩,⟨(R u91 Z1597 91),Z6893,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2813⟩,⟨⟨Z482,(R (R Z4000 u8 8) u72 72),Z482,Z482⟩,⟨(R (R Z1145 u85 85) u118 118),Z6048,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1889 101),(R (R Z7109 u35 35) u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z628,(R (R Z4755 u8 8) u72 72),Z628,Z628⟩,⟨Z1324,(R (R Z6315 u35 35) u99 99),Z1324,Z1324⟩,⟨Z2148,Z7351,Z2148,Z2148⟩,Z3319⟩,⟨⟨Z725,(R (R (R Z4902 u8 8) u72 72) u124 124),Z725,Z725⟩,⟨Z1477,Z6608,Z1477,Z1477⟩,⟨Z2380,Z7757,Z2380,Z2380⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z735,Z4927,Z735,Z735⟩,⟨Z1496,Z6716,Z1496,Z1496⟩,(R (R u111 Z2431 111) u112 112)⟩,⟨⟨Z165,Z3764,Z165,Z165⟩,⟨Z927,Z5362,Z927,Z927⟩,⟨Z1617,(R (R Z6908 u35 35) u99 99),Z1617,Z1617⟩,(R Z2830 u53 53)⟩,⟨⟨Z488,(R (R Z4007 u8 8) u72 72),Z488,Z488⟩,⟨(R u21 Z1150 21),Z6064,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1894 101),Z7126,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4761 u8 8) u72 72) u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1345,Z6320,Z1345,Z1345⟩,⟨(R u108 Z2156 108),(R (R Z7364 u35 35) u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u111 Z766 111),(R Z5093 u22 22),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1526 u22 22),Z6752,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u54 Z2548 54)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3825,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z977 91),(R Z5439 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z6944,Z1646,Z1646⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z511,(R (R Z4042 u8 8) u72 72),Z511,Z511⟩,⟨Z1184,(R (R Z6134 u35 35) u99 99),Z1184,Z1184⟩,⟨(R Z1957 u118 118),Z7190,(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R u121 Z3144 121)⟩,⟨⟨Z676,(R (R Z4787 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1378 91),Z6454,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z7442,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,(R Z5174 u112 112),Z809,Z809⟩,⟨Z1544,Z6782,Z1544,Z1544⟩,(R u116 Z2627 116)⟩,⟨⟨(R Z326 u5 5),Z3864,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1018,(R (R Z5690 u112 112) u124 124),Z1018,Z1018⟩,⟨(R Z1733 u38 38),Z7010,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u121 Z2933 121)⟩,⟨⟨Z567,Z4168,Z567,Z567⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z6199 u35 35) u99 99),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2032 u38 38),(R (R Z7248 u35 35) u99 99),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u128 Z3200 128)⟩,⟨⟨Z698,(R (R (R Z4812 u8 8) u22 22) u72 72),Z698,Z698⟩,⟨(R u27 Z1395 27),Z6510,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R (R Z7533 u35 35) u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z878 u85 85),(R Z5326 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),(R (R Z6839 u35 35) u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2738 101)⟩,⟨⟨Z455,(R (R Z3976 u8 8) u72 72),Z455,Z455⟩,⟨(R u21 Z1053 21),Z6000,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7066,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 Z604 108),(R (R Z4733 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1253 u72 72),Z6262,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2106 121),(R (R Z7311 u35 35) u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z3292 128)⟩,⟨⟨Z714,(R (R Z4847 u8 8) u72 72),Z714,Z714⟩,⟨(R Z1446 u124 124),(R (R Z6577 u35 35) u99 99),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R Z2351 u38 38),(R (R Z7688 u35 35) u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z752,(R Z5070 u124 124),Z752,Z752⟩,⟨Z1501,Z6729,Z1501,Z1501⟩,Z2450⟩,⟨⟨Z176,Z3787,Z176,Z176⟩,⟨Z932,(R (R Z5400 u112 112) u124 124),Z932,Z932⟩,⟨(R Z1630 u64 64),Z6920,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2850⟩,⟨⟨Z496,(R (R Z4014 u8 8) u72 72),Z496,Z496⟩,⟨Z1157,(R (R Z6068 u35 35) u99 99),Z1157,Z1157⟩,⟨(R u101 Z1898 101),(R (R Z7137 u35 35) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z647,(R (R Z4767 u8 8) u72 72),Z647,Z647⟩,⟨Z1352,Z6362,Z1352,Z1352⟩,⟨Z2160,Z7401,Z2160,Z2160⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z777,(R Z5100 u22 22),Z777,Z777⟩,⟨Z1530,Z6758,Z1530,Z1530⟩,(R u116 Z2570 116)⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,⟨Z985,(R (R Z5474 u22 22) u112 112),Z985,Z985⟩,⟨(R u128 Z1650 128),Z6974,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u27 Z531 27),Z4052,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1196 u85 85),Z6138,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1974 37),Z7194,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3158⟩,⟨⟨Z680,(R (R (R Z4799 u8 8) u22 22) u72 72),Z680,Z680⟩,⟨(R u91 Z1382 91),(R (R Z6460 u35 35) u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R Z7455 u35 35) u99 99),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z826 u112 112),(R Z5187 u124 124),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1548,Z6787,Z1548,Z1548⟩,(R u116 Z2677 116)⟩,⟨⟨(R Z349 u72 72),Z3874,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u116 Z1025 116),Z5962,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1755,Z7042,Z1755,Z1755⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z587 u44 44),(R Z4180 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1231,Z6210,Z1231,Z1231⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7263 u35 35) u99 99),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z3233 u64 64)⟩,⟨⟨Z702,(R (R (R Z4823 u8 8) u72 72) u124 124),Z702,Z702⟩,⟨(R u27 Z1399 27),(R (R Z6534 u35 35) u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7555,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z906 u22 22),Z5338,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1584 91),(R (R Z6850 u35 35) u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,⟨⟨Z469,(R (R Z3982 u8 8) u72 72),Z469,Z469⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z6030,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u108 Z1862 108),Z7083,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z608,(R (R Z4738 u8 8) u72 72),Z608,Z608⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6294,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2135,Z7332,Z2135,Z2135⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z718,(R (R Z4874 u8 8) u72 72),Z718,Z718⟩,⟨(R u21 Z1455 21),(R (R Z6593 u35 35) u99 99),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2372,(R (R Z7703 u35 35) u99 99),Z2372,Z2372⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u111 Z757 111),Z5076,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1507,Z6734,Z1507,Z1507⟩,(R u57 Z2490 57)⟩,⟨⟨(R Z190 u72 72),Z3813,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z941 27),(R Z5418 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,Z6926,Z1635,Z1635⟩,Z2857⟩,⟨⟨Z500,(R (R (R Z4023 u8 8) u72 72) u112 112),Z500,Z500⟩,⟨(R u21 Z1162 21),Z6094,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1903 101),Z7150,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z668,(R (R Z4771 u8 8) u72 72),Z668,Z668⟩,⟨Z1356,(R (R Z6367 u35 35) u99 99),Z1356,Z1356⟩,⟨Z2168,Z7409,Z2168,Z2168⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z787,Z5113,Z787,Z787⟩,⟨Z1536,Z6768,Z1536,Z1536⟩,(R u116 Z2582 116)⟩,⟨⟨(R Z297 u72 72),Z3841,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1000,(R (R Z5500 u22 22) u124 124),Z1000,Z1000⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6986,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u91 Z548 91),(R Z4131 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1200 u85 85),Z6162,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z7207,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u54 Z3176 54)⟩,⟨⟨Z684,(R (R (R Z4803 u8 8) u22 22) u72 72),Z684,Z684⟩,⟨(R u91 Z1387 91),Z6471,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),(R (R Z7503 u35 35) u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z830,Z5195,Z830,Z830⟩,⟨Z1553,Z6804,Z1553,Z1553⟩,(R u116 Z2689 116)⟩,⟨⟨(R u1 Z411 1),Z3880,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1029,Z5982,Z1029,Z1029⟩,⟨Z1762,Z7047,Z1762,Z1762⟩,(R u121 Z2943 121)⟩,⟨⟨Z592,Z4407,Z592,Z592⟩,⟨Z1238,Z6250,Z1238,Z1238⟩,⟨(R (R Z2061 u72 72) u112 112),Z7295,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R u128 Z3239 128)⟩,⟨⟨Z706,(R (R Z4834 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1403 27),Z6539,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2330,Z7644,Z2330,Z2330⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z911,(R Z5349 u124 124),Z911,Z911⟩,⟨(R u91 Z1591 91),Z6872,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩,⟨⟨Z475,(R (R (R Z3990 u8 8) u22 22) u72 72),Z475,Z475⟩,⟨Z1138,Z6043,Z1138,Z1138⟩,⟨(R u37 Z1879 37),Z7087,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z612,(R (R Z4752 u8 8) u72 72),Z612,Z612⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6312,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2144 108),Z7343,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z722,(R (R (R Z4898 u8 8) u72 72) u124 124),Z722,Z722⟩,⟨(R u21 Z1467 21),Z6605,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2377 u112 112),(R (R Z7739 u35 35) u99 99),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z5086,Z761,Z761⟩,⟨Z1519,Z6740,Z1519,Z1519⟩,(R u121 Z2529 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3818,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z967 91),(R Z5425 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1642 128),Z6936,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u54 Z2863 54)⟩,⟨⟨Z507,(R (R Z4036 u8 8) u72 72),Z507,Z507⟩,⟨Z1180,Z6108,Z1180,Z1180⟩,⟨(R u101 Z1935 101),Z7177,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z672,(R (R (R Z4781 u8 8) u72 72) u124 124),Z672,Z672⟩,⟨(R u27 Z1365 27),Z6377,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z7432,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z799 u8 8),Z5144,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,Z6773,Z1540,Z1540⟩,Z2594⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3860,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1011 u52 52),Z5538,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6999,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z557 91),Z4140,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1210,Z6190,Z1210,Z1210⟩,⟨Z2016,Z7238,Z2016,Z2016⟩,(R u128 Z3188 128)⟩,⟨⟨Z688,(R (R (R Z4808 u8 8) u22 22) u72 72),Z688,Z688⟩,⟨(R u91 Z1391 91),(R (R Z6497 u35 35) u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2296 37),(R (R Z7513 u35 35) u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z5313 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1560 27),Z6827,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2696 116)⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u116 Z1033 116),(R (R Z5994 u35 35) u99 99),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z7058,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 Z598 108),Z4568,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1249,(R (R Z6257 u35 35) u99 99),Z1249,Z1249⟩,⟨(R u57 Z2070 57),Z7301,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z710,(R (R (R Z4842 u8 8) u72 72) u112 112),Z710,Z710⟩,⟨(R u91 Z1423 91),(R (R Z6569 u35 35) u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,(R (R Z7658 u35 35) u99 99),Z2341,Z2341⟩,Z3491⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z921,Z5354,Z921,Z921⟩,⟨(R u91 Z1598 91),Z6899,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2815⟩,⟨⟨Z483,(R (R Z4002 u8 8) u72 72),Z483,Z483⟩,⟨(R (R Z1146 u85 85) u118 118),Z6054,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1890 101),Z7110,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z634,(R (R Z4756 u8 8) u72 72),Z634,Z634⟩,⟨Z1329,(R (R Z6316 u35 35) u99 99),Z1329,Z1329⟩,⟨Z2150,(R (R Z7353 u35 35) u99 99),Z2150,Z2150⟩,Z3321⟩,⟨⟨Z726,(R Z4906 u22 22),Z726,Z726⟩,⟨Z1483,Z6622,Z1483,Z1483⟩,⟨(R Z2381 u112 112),(R (R Z7770 u35 35) u99 99),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z738,Z4975,Z738,Z738⟩,⟨(R Z1498 u85 85),(R (R Z6722 u35 35) u99 99),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R u111 Z2432 111) u112 112)⟩,⟨⟨(R Z166 u8 8),Z3776,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z929,(R Z5370 u124 124),Z929,Z929⟩,⟨Z1620,Z6909,Z1620,Z1620⟩,Z2836⟩,⟨⟨Z489,(R (R Z4008 u8 8) u72 72),Z489,Z489⟩,⟨(R u21 Z1151 21),(R (R Z6065 u35 35) u99 99),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1895 101),(R (R Z7128 u35 35) u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4764 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1347,Z6328,Z1347,Z1347⟩,⟨(R u108 Z2157 108),(R (R Z7368 u35 35) u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3604,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u111 Z768 111),(R (R Z5095 u22 22) u112 112),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1527,Z6753,Z1527,Z1527⟩,(R u54 Z2558 54)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3829,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z979 91),(R Z5441 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1647 128),(R (R Z6950 u35 35) u99 99),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u116 Z2891 116)⟩,⟨⟨(R u27 Z518 27),(R (R Z4044 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1193,(R (R Z6135 u35 35) u99 99),Z1193,Z1193⟩,⟨Z1958,Z7191,Z1958,Z1958⟩,(R u121 Z3149 121)⟩,⟨⟨Z677,(R (R (R Z4792 u8 8) u72 72) u112 112),Z677,Z677⟩,⟨(R u91 Z1379 91),(R (R Z6457 u35 35) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2258 108),(R (R Z7444 u35 35) u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z815,(R (R Z5175 u112 112) u124 124),Z815,Z815⟩,⟨Z1545,Z6783,Z1545,Z1545⟩,(R Z2646 u99 99)⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,⟨(R u116 Z1019 116),(R Z5798 u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1734 u38 38),Z7014,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨Z570,Z4172,Z570,Z570⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z6200 u35 35) u99 99),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7249,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3203⟩,⟨⟨Z699,(R (R Z4813 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1396 27),Z6512,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R (R Z7537 u35 35) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,Z5327,Z883,Z883⟩,⟨(R u27 Z1571 27),Z6840,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2740 101)⟩,⟨⟨Z459,(R (R Z3978 u8 8) u72 72),Z459,Z459⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z6006,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1859 108),(R (R Z7073 u35 35) u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z605,(R (R Z4735 u8 8) u72 72),Z605,Z605⟩,⟨Z1254,Z6264,Z1254,Z1254⟩,⟨Z2112,Z7312,Z2112,Z2112⟩,(R u128 Z3294 128)⟩,⟨⟨Z715,(R (R Z4855 u8 8) u72 72),Z715,Z715⟩,⟨Z1447,(R (R Z6578 u35 35) u99 99),Z1447,Z1447⟩,⟨(R Z2353 u38 38),Z7695,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z753,(R Z5073 u22 22),Z753,Z753⟩,⟨Z1503,Z6731,Z1503,Z1503⟩,(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨⟨Z181,Z3789,Z181,Z181⟩,⟨Z933,(R Z5415 u124 124),Z933,Z933⟩,⟨(R Z1631 u64 64),Z6921,(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2853⟩,⟨⟨Z497,(R (R Z4016 u8 8) u72 72),Z497,Z497⟩,⟨Z1158,Z6072,Z1158,Z1158⟩,⟨(R u101 Z1899 101),(R (R Z7139 u35 35) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3105⟩,⟨⟨Z650,(R (R Z4768 u8 8) u72 72),Z650,Z650⟩,⟨Z1353,Z6364,Z1353,Z1353⟩,⟨Z2161,(R (R Z7402 u35 35) u99 99),Z2161,Z2161⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z781,Z5104,Z781,Z781⟩,⟨Z1531,Z6762,Z1531,Z1531⟩,(R u116 Z2571 116)⟩,⟨⟨(R Z294 u72 72),Z3837,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z989,(R Z5479 u22 22),Z989,Z989⟩,⟨(R u128 Z1651 128),Z6976,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2895⟩,⟨⟨(R u91 Z541 91),Z4107,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1197 u85 85),Z6139,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z7196,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u54 Z3166 54)⟩,⟨⟨Z681,(R (R (R Z4800 u8 8) u22 22) u72 72),Z681,Z681⟩,⟨(R u91 Z1383 91),Z6464,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R Z7459 u35 35) u99 99),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z827 u72 72) u112 112),Z5189,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1549,(R (R Z6797 u35 35) u99 99),Z1549,Z1549⟩,(R u116 Z2680 116)⟩,⟨⟨(R Z350 u72 72),Z3875,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1026,Z5966,Z1026,Z1026⟩,⟨Z1759,Z7043,Z1759,Z1759⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z588 u44 44),Z4307,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1232,Z6226,Z1232,Z1232⟩,⟨(R Z2058 u112 112),Z7266,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z703,(R (R Z4826 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1400 27),(R (R Z6535 u35 35) u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R (R Z7634 u35 35) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z908 u22 22),Z5340,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1585 91),(R (R Z6854 u35 35) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z471,(R (R Z3983 u8 8) u72 72),Z471,Z471⟩,⟨Z1132,Z6034,Z1132,Z1132⟩,⟨(R u116 Z1863 116),Z7084,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z609 108),(R (R Z4739 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6296,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2136,(R (R Z7334 u35 35) u99 99),Z2136,Z2136⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z719,(R (R (R Z4885 u8 8) u72 72) u112 112),Z719,Z719⟩,⟨(R u21 Z1456 21),(R (R Z6594 u35 35) u99 99),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2374,Z7721,Z2374,Z2374⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z758,Z5077,Z758,Z758⟩,⟨Z1510,Z6737,Z1510,Z1510⟩,(R u57 Z2497 57)⟩,⟨⟨Z191,Z3814,Z191,Z191⟩,⟨(R u27 Z945 27),(R Z5419 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1636 128),Z6930,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2858⟩,⟨⟨Z501,(R (R (R Z4024 u8 8) u72 72) u112 112),Z501,Z501⟩,⟨(R u21 Z1164 21),Z6096,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1904 101),Z7161,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z669,(R (R Z4772 u8 8) u72 72),Z669,Z669⟩,⟨Z1357,(R (R Z6368 u35 35) u99 99),Z1357,Z1357⟩,⟨Z2170,(R (R Z7425 u35 35) u99 99),Z2170,Z2170⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z793,Z5115,Z793,Z793⟩,⟨Z1537,Z6769,Z1537,Z1537⟩,(R u116 Z2583 116)⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨Z1001,(R (R Z5503 u22 22) u124 124),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6990,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u91 Z550 91),(R Z4132 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,Z6170,Z1201,Z1201⟩,⟨(R u111 (R u101 Z1999 101) 111),Z7213,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u54 Z3178 54)⟩,⟨⟨Z685,(R (R (R Z4804 u8 8) u22 22) u72 72),Z685,Z685⟩,⟨(R u91 Z1388 91),Z6486,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),Z7504,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z833 1),Z5199,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1554 27),(R (R Z6820 u35 35) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2692 116)⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u116 Z1030 116),Z5986,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1763,Z7054,Z1763,Z1763⟩,(R u121 Z2944 121)⟩,⟨⟨Z593,(R Z4460 u124 124),Z593,Z593⟩,⟨Z1240,Z6252,Z1240,Z1240⟩,⟨(R (R Z2062 u72 72) u112 112),Z7296,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z707,(R (R Z4836 u8 8) u72 72),Z707,Z707⟩,⟨(R u27 Z1404 27),Z6540,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,Z7646,Z2332,Z2332⟩,Z3472⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3747,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z914,Z5350,Z914,Z914⟩,⟨(R u91 Z1592 91),Z6889,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2806⟩,⟨⟨Z480,(R (R (R Z3992 u8 8) u22 22) u72 72),Z480,Z480⟩,⟨(R (R Z1143 u85 85) u118 118),Z6044,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u37 Z1882 37),Z7089,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z618,(R (R (R Z4753 u8 8) u22 22) u72 72),Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6313 u35 35) u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2145 108),(R (R Z7344 u35 35) u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z723,(R (R Z4899 u8 8) u72 72),Z723,Z723⟩,⟨Z1470,Z6606,Z1470,Z1470⟩,⟨(R Z2378 u112 112),Z7742,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u111 Z763 111),(R Z5088 u22 22),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R Z1521 u22 22),Z6742,(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2537⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3820,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z970 91),(R Z5427 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,(R (R Z6937 u35 35) u99 99),Z1643,Z1643⟩,Z2869⟩,⟨⟨Z508,(R (R (R Z4038 u8 8) u72 72) u124 124),Z508,Z508⟩,⟨Z1181,Z6114,Z1181,Z1181⟩,⟨(R u101 Z1936 101),(R (R Z7179 u35 35) u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z673,(R (R Z4782 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1371 27),Z6378,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2200 108),Z7434,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z801 u8 8),(R Z5162 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,Z6777,Z1541,Z1541⟩,(R Z2616 u52 52)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3861,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1013 u52 52),(R Z5568 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7001 u35 35) u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z560,Z4152,Z560,Z560⟩,⟨Z1219,Z6194,Z1219,Z1219⟩,⟨Z2017,(R (R Z7239 u35 35) u99 99),Z2017,Z2017⟩,Z3194⟩,⟨⟨Z689,(R (R (R Z4809 u8 8) u22 22) u72 72),Z689,Z689⟩,⟨(R u91 Z1392 91),(R (R Z6498 u35 35) u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2299 u47 47),(R (R Z7522 u35 35) u99 99),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z5314 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1564 27),(R (R Z6830 u35 35) u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R u65 Z441 65),Z3886,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u116 Z1034 116),(R (R Z5995 u35 35) u99 99),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1855 108),(R (R Z7059 u35 35) u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u108 Z600 108),(R Z4684 u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1250 u72 72),(R (R Z6258 u35 35) u99 99),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2086,Z7305,Z2086,Z2086⟩,(R u111 Z3251 111)⟩,⟨⟨Z711,(R (R Z4843 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1425 91),(R (R Z6570 u35 35) u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,Z7661,Z2342,Z2342⟩,Z3493⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3760,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z922,(R Z5356 u112 112),Z922,Z922⟩,⟨Z1603,Z6901,Z1603,Z1603⟩,Z2824⟩,⟨⟨Z484,(R (R Z4003 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1147 u118 118),Z6058,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1891 101),Z7116,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z637,(R (R Z4757 u8 8) u72 72),Z637,Z637⟩,⟨Z1330,Z6317,Z1330,Z1330⟩,⟨Z2152,Z7354,Z2152,Z2152⟩,Z3322⟩,⟨⟨Z727,Z4911,Z727,Z727⟩,⟨Z1489,Z6624,Z1489,Z1489⟩,⟨(R u111 Z2427 111),(R (R Z7774 u35 35) u99 99),(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z749 u47 47),(R Z5014 u112 112),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R Z1499 u85 85),Z6723,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R u111 Z2433 111) u112 112)⟩,⟨⟨(R Z167 u8 8),Z3784,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z930,Z5371,Z930,Z930⟩,⟨(R Z1628 u64 64),Z6911,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2841⟩,⟨⟨Z491,(R (R Z4010 u8 8) u72 72),Z491,Z491⟩,⟨(R u21 Z1152 21),(R (R Z6066 u35 35) u99 99),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1896 101),Z7129,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z644 u5 5),(R (R (R Z4765 u8 8) u72 72) u124 124),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1348,Z6354,Z1348,Z1348⟩,⟨(R u108 Z2158 108),Z7371,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u111 Z770 111),(R Z5098 u22 22),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1528,(R (R Z6755 u35 35) u99 99),Z1528,Z1528⟩,(R u54 Z2560 54)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3830,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z980 91),(R Z5452 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1648 128),Z6951,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u116 Z2892 116)⟩,⟨⟨(R u27 Z522 27),(R (R Z4046 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1194,(R (R Z6136 u35 35) u99 99),Z1194,Z1194⟩,⟨(R u37 Z1961 37),Z7192,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z678,(R (R Z4795 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1380 91),(R (R Z6458 u35 35) u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),Z7445,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z824 u72 72),(R Z5180 u124 124),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1546,(R (R Z6784 u35 35) u99 99),Z1546,Z1546⟩,(R u116 Z2674 116)⟩,⟨⟨(R Z347 u72 72),Z3868,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1021,Z5954,Z1021,Z1021⟩,⟨(R Z1735 u38 38),Z7037,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2935 121)⟩,⟨⟨Z576,Z4175,Z576,Z576⟩,⟨Z1228,Z6202,Z1228,Z1228⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7257 u35 35) u99 99),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R Z3209 u118 118)⟩,⟨⟨Z700,(R (R Z4816 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1397 27),Z6526,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7540,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z898,Z5328,Z898,Z898⟩,⟨(R u27 Z1572 27),Z6842,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2748 u85 85) u118 118)⟩,⟨⟨Z462,(R (R Z3979 u8 8) u72 72),Z462,Z462⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6008,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 Z1860 116),Z7074,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6270,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z7314,Z2117,Z2117⟩,(R u128 Z3299 128)⟩,⟨⟨Z716,(R (R Z4857 u8 8) u72 72),Z716,Z716⟩,⟨(R u21 Z1449 21),(R (R Z6579 u35 35) u99 99),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2354 u38 38),(R (R Z7697 u35 35) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z754 111),Z5074,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1504,Z6732,Z1504,Z1504⟩,(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨⟨(R Z188 u72 72),Z3810,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z934,(R Z5416 u124 124),Z934,Z934⟩,⟨(R Z1632 u64 64),(R (R Z6923 u35 35) u99 99),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2855⟩,⟨⟨Z498,(R (R Z4020 u8 8) u72 72),Z498,Z498⟩,⟨(R u21 Z1160 21),Z6078,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1901 101),(R (R Z7143 u35 35) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z665,(R (R (R Z4769 u8 8) u22 22) u72 72),Z665,Z665⟩,⟨Z1354,(R (R Z6365 u35 35) u99 99),Z1354,Z1354⟩,⟨Z2162,Z7403,Z2162,Z2162⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z783,(R Z5108 u112 112),Z783,Z783⟩,⟨Z1534,Z6765,Z1534,Z1534⟩,Z2577⟩,⟨⟨(R Z295 u72 72),Z3839,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z992,(R (R Z5492 u22 22) u112 112),Z992,Z992⟩,⟨(R u128 Z1652 128),Z6980,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u91 Z544 91),Z4126,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1198 u85 85),Z6140,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1987 101),Z7205,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u54 Z3167 54)⟩,⟨⟨Z682,(R (R (R Z4801 u8 8) u22 22) u72 72),Z682,Z682⟩,⟨(R u91 Z1384 91),Z6469,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z7462,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z828 u72 72) u112 112),(R Z5190 u124 124),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1551,Z6798,Z1551,Z1551⟩,(R u116 Z2683 116)⟩,⟨⟨Z352,Z3876,Z352,Z352⟩,⟨Z1027,Z5974,Z1027,Z1027⟩,⟨Z1760,(R (R Z7044 u35 35) u99 99),Z1760,Z1760⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z590 u44 44),(R Z4314 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1234,Z6238,Z1234,Z1234⟩,⟨(R (R Z2059 u72 72) u112 112),Z7270,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z704,(R (R Z4827 u8 8) u72 72),Z704,Z704⟩,⟨(R u27 Z1401 27),(R (R Z6536 u35 35) u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z7641,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3743,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z909 u22 22),Z5341,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u91 Z1586 91),Z6857,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z472,(R (R Z3984 u8 8) u72 72),Z472,Z472⟩,⟨Z1133,Z6038,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7085,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 Z610 108),(R (R Z4747 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6308,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2137,Z7335,Z2137,Z2137⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z720,(R (R (R (R Z4886 u8 8) u72 72) u112 112) u124 124),Z720,Z720⟩,⟨Z1457,(R (R Z6595 u35 35) u99 99),Z1457,Z1457⟩,⟨Z2375,(R (R Z7733 u35 35) u99 99),Z2375,Z2375⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u111 Z759 111),Z5084,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1512,Z6738,Z1512,Z1512⟩,(R u121 Z2516 121)⟩,⟨⟨(R Z192 u72 72),Z3816,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z954 27),(R Z5421 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z6934,Z1640,Z1640⟩,Z2859⟩,⟨⟨Z504,(R (R Z4028 u8 8) u72 72),Z504,Z504⟩,⟨Z1167,Z6102,Z1167,Z1167⟩,⟨(R u101 Z1932 101),Z7173,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z670,(R (R Z4778 u8 8) u72 72),Z670,Z670⟩,⟨Z1358,Z6370,Z1358,Z1358⟩,⟨(R (R Z2193 u44 44) u47 47),Z7426,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,Z5134,Z796,Z796⟩,⟨Z1538,(R (R Z6770 u35 35) u99 99),Z1538,Z1538⟩,Z2587⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1003,(R (R Z5507 u22 22) u124 124),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6992 u35 35) u99 99),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u91 Z554 91),Z4134,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z6178,Z1206,Z1206⟩,⟨(R u101 Z2000 101),(R (R Z7229 u35 35) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3181 u64 64)⟩,⟨⟨Z686,(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),Z686,Z686⟩,⟨(R u91 Z1389 91),Z6494,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z7510,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z5282 u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1558 27),Z6821,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u1 Z417 1),Z3882,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u116 Z1031 116),Z5990,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1818,Z7056,Z1818,Z1818⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 Z595 108),Z4508,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1242,Z6254,Z1242,Z1242⟩,⟨(R (R Z2063 u72 72) u112 112),(R (R Z7298 u35 35) u99 99),(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨Z708,(R (R Z4838 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1421 91),Z6546,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2335,(R (R Z7652 u35 35) u99 99),Z2335,Z2335⟩,Z3475⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨Z918,Z5351,Z918,Z918⟩,⟨(R u91 Z1596 91),(R (R Z6892 u35 35) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2811⟩,⟨⟨Z481,(R (R Z3996 u8 8) u72 72),Z481,Z481⟩,⟨(R (R Z1144 u85 85) u118 118),Z6046,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z7093,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u121 Z2982 121)⟩,⟨⟨Z621,(R (R Z4754 u8 8) u72 72),Z621,Z621⟩,⟨Z1307,(R (R Z6314 u35 35) u99 99),Z1307,Z1307⟩,⟨(R u108 Z2147 108),Z7347,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3317⟩,⟨⟨Z724,(R (R (R Z4901 u8 8) u72 72) u124 124),Z724,Z724⟩,⟨Z1476,Z6607,Z1476,Z1476⟩,⟨(R Z2379 u112 112),Z7746,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z764,(R Z5089 u22 22),Z764,Z764⟩,⟨(R Z1524 u22 22),Z6746,(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2541⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z971 91),(R Z5431 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z6938,Z1644,Z1644⟩,(R u54 Z2875 54)⟩,⟨⟨Z509,(R (R (R Z4039 u8 8) u72 72) u124 124),Z509,Z509⟩,⟨Z1182,Z6130,Z1182,Z1182⟩,⟨(R u101 Z1938 101),Z7180,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z674,(R (R (R Z4784 u8 8) u22 22) u72 72),Z674,Z674⟩,⟨(R u27 Z1372 27),Z6379,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R Z7435 u35 35) u99 99),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z803 u8 8),Z5163,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,Z6779,Z1542,Z1542⟩,(R (R Z2618 u35 35) u52 52)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3862,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1014 u52 52),(R Z5591 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,(R (R Z7003 u35 35) u99 99),Z1712,Z1712⟩,(R u121 Z2931 121)⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,⟨(R Z1223 u22 22),(R (R Z6197 u35 35) u99 99),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2019,Z7242,Z2019,Z2019⟩,(R u128 Z3196 128)⟩,⟨⟨Z690,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z690,Z690⟩,⟨(R u91 Z1393 91),(R (R Z6499 u35 35) u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7523,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨(R u65 Z859 65),(R Z5315 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z6833,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨(R u65 Z443 65),(R (R Z3974 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u116 Z1035 116),(R (R Z5996 u35 35) u99 99),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1856 116),Z7060,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2949 57)⟩,⟨⟨Z602,Z4688,Z602,Z602⟩,⟨(R Z1251 u72 72),(R (R Z6259 u35 35) u99 99),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2093 121),Z7309,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3252⟩,⟨⟨Z712,(R (R Z4845 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1426 91),(R (R Z6571 u35 35) u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,Z7665,Z2345,Z2345⟩,Z3495⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3762,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z924,(R Z5360 u124 124),Z924,Z924⟩,⟨Z1606,Z6902,Z1606,Z1606⟩,(R Z2827 u53 53)⟩,⟨⟨Z485,(R (R Z4004 u8 8) u72 72),Z485,Z485⟩,⟨Z1148,Z6060,Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z7118,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z639 u5 5),(R (R Z4758 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1331,Z6318,Z1331,Z1331⟩,⟨(R u108 Z2154 108),Z7360,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3325⟩,⟨⟨Z729,Z4912,Z729,Z729⟩,⟨(R Z1494 u85 85),Z6666,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u111 Z2429 111) u112 112),(R (R Z7785 u35 35) u99 99),(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38419 ok38419)
