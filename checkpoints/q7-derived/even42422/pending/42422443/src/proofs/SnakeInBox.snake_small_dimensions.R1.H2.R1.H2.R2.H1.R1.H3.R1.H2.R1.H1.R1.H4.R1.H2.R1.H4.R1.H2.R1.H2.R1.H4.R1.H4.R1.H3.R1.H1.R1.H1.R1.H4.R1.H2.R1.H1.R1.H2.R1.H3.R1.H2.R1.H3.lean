import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s25371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412426952121298173980) (lf 57349) (lf 57349)) (node (lf 1941677) (lf 8781496930589865377800) (lf 1941677) (lf 1941677)) (lf 14430134423) (lf 68726792364093)) (node (node (lf 96767761850504) (lf 1135039060378615872) (lf 96767761850504) (lf 96767761850504)) (node (lf 1564857) (lf 990876586591076366) (lf 1564857) (lf 1564857)) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 33537051025421) (lf 16576544782) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187757) (lf 8191201133424225517600) (lf 106115557187757) (lf 106115557187757)) (lf 6778593321) (lf 3342667)) (node (node (lf 106113677910161) (lf 1153024867290284083) (lf 106113677910161) (lf 106113677910161)) (node (lf 1468229559387750406) (lf 9445795936206219739228) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 2056437) (lf 131951597060120))) (node (node (node (lf 188423) (lf 1080969474154692636) (lf 188423) (lf 188423)) (node (lf 34637904994319) (lf 76971182768140) (lf 34637904994319) (lf 34637904994319)) (lf 1117010369560772760) (lf 9445872510601273245884)) (node (node (lf 2080579607) (lf 98418102820912) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 999902477677985806) (lf 8120639541) (lf 8120639541)) (lf 70925010329633) (lf 3375385)) (node (node (lf 103914386186381) (lf 84670381948954) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228243487) (lf 846773492338098224) (lf 4228243487) (lf 4228243487)) (lf 1958123) (lf 3277149)) (node (node (lf 15369347241) (lf 999920075568562268) (lf 15369347241) (lf 15369347241)) (lf 1794255) (lf 8389566517) (lf 864785696119324716))) (node (node (node (lf 110512261177481) (lf 1080989266169593896) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369129474381430824) (lf 8191075021639542636556) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 31338296188937) (lf 1062947927477813256) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 8707583863400931000346) (lf 1531963) (lf 1531963)) (lf 1153045214564941984) (lf 3457327)) (node (node (lf 52229017165839) (lf 1062947929088426016) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862567457) (lf 9445732861622180626480) (lf 70922862567457) (lf 70922862567457)) (lf 9298226494919463764140) (lf 3309933)) (node (node (lf 15503515783) (lf 693629111150690312) (lf 15503515783) (lf 15503515783)) (lf 909391) (lf 2089207) (lf 1135009370343440442))) (node (node (node (lf 112160656195725) (lf 1117024660526923820) (lf 112160656195725) (lf 112160656195725)) (node (lf 1466419) (lf 990868890010124300) (lf 1466419) (lf 1466419)) (lf 139103053717661) (lf 141303956250849)) (node (node (lf 102815008792731) (lf 1112510063635562508) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 1071941381092147226) (lf 68723839311931) (lf 68723839311931)) (lf 909415) (lf 3326269)) (node (node (lf 999903581619609754) (lf 1071953475719815216) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7121298999747529801888) (lf 8781713131959281877052) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8855513644349823500462) (lf 3187075)) (node (node (lf 15704899756) (lf 6493974564656153624584) (lf 15704899756) (lf 15704899756)) (lf 14430134419) (lf 16980598971) (lf 131956831551590)))) (node (node (node (node (lf 9518673074317735018500) (lf 9150341751067296202780) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12685025453) (lf 1062924286098538504) (lf 12685025453) (lf 12685025453)) (lf 14430150857) (lf 139105067049149)) (node (node (lf 679955) (lf 1117024662405972040) (lf 679955) (lf 679955)) (node (lf 1564851) (lf 846764694902669326) (lf 1564851) (lf 1564851)) (lf 9371954918371161194702) (lf 3293453)) (node (node (lf 4093911069) (lf 129750358917134) (lf 4093911069) (lf 4093911069)) (node (lf 139100906021021) (lf 990879885126402080) (lf 139100906021021) (lf 139100906021021)) (lf 1621361843396739112) (lf 3260753)) (node (node (lf 106113677893777) (lf 120958292295760) (lf 106113677893777) (lf 106113677893777)) (lf 5436416009) (lf 2056439) (lf 837755302262030364))) (node (node (node (lf 91269532549255) (lf 8486457122796149047324) (lf 91269532549255) (lf 91269532549255)) (node (lf 11879702695) (lf 1071933684510212108) (lf 11879702695) (lf 11879702695)) (lf 6376104027) (lf 115457138711704186634747966)) (node (node (lf 10268893319) (lf 74774776758280) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 120952453726222) (lf 3825541145) (lf 3825541145)) (lf 70925010214945) (lf 3195163)) (node (node (lf 121506840682637) (lf 1062947928685772826) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 8781496952580097933360) (lf 17114341567) (lf 17114341567)) (lf 68726792478821) (lf 3211615)) (node (node (lf 15302230184) (lf 1071986461069115443) (lf 15302230184) (lf 15302230184)) (lf 1810637) (lf 16712114357) (lf 900815592649981998))) (node (node (node (lf 900812294652502150) (lf 8264952087519248678956) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030849705) (lf 792710505600253964) (lf 132503030849705) (lf 132503030849705)) (lf 68725718605909) (lf 70926889590849)) (node (node (lf 10268893321) (lf 135799081385996) (lf 10268893321) (lf 10268893321)) (node (lf 12819341499) (lf 8117360110635189665818) (lf 12819341499) (lf 12819341499)) (lf 15772459235) (lf 3326257)) (node (node (lf 52228882882575) (lf 1112519960582537248) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788228421268288241712) (lf 990895278289190972) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13503516619794991923246) (lf 3309935)) (node (node (lf 3288670217) (lf 74772159512584) (lf 3288670217) (lf 3288670217)) (lf 7449731087) (lf 13872528070710259515448) (lf 1116998270368809024))) (node (node (node (lf 25840603750407) (lf 8264979113515059462196) (lf 25840603750407) (lf 25840603750407)) (node (lf 417811) (lf 1152998479011381260) (lf 417811) (lf 417811)) (lf 9298167940976811344028) (lf 9482770506747171569856)) (node (node (lf 981871590655615122) (lf 1071933684510515212) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064438813) (lf 8781641055673546145818) (lf 33539064438813) (lf 33539064438813)) (lf 135255904018658) (lf 3522881)) (node (node (lf 18144022470681) (lf 1153018270221000752) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602263833815416992) (lf 1062970465587003472) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141303419363565) (lf 3441021)) (node (node (lf 1417261) (lf 8707583853505326350344) (lf 1417261) (lf 1417261)) (lf 1531287651155091538) (lf 16846250171) (lf 1144052853481914492)))) (node (node (node (node (lf 73733) (lf 6862999529118679597084) (lf 73733) (lf 73733)) (node (lf 130304812916909) (lf 8781641045777941495816) (lf 130304812916909) (lf 130304812916909)) (lf 15101239449) (lf 141304224522429)) (node (node (lf 945853788618670227) (lf 1080990369439334496) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 1062937480237678606) (lf 1564823) (lf 1564823)) (lf 9371954918370892693662) (lf 3244303)) (node (node (lf 51131384602653) (lf 1112477079225761818) (lf 51131384602653) (lf 51131384602653)) (node (lf 7084401006900703232156) (lf 1153009474127659040) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7315742819) (lf 3375445)) (node (node (lf 7084274890716363292816) (lf 129749620490291) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 745551) (lf 1859795) (lf 131951865495580))) (node (node (node (lf 9740205152082650513412) (lf 1080990364875931676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 693631313797922828) (lf 16040583343) (lf 16040583343)) (lf 6107586587) (lf 141304358887647)) (node (node (lf 14429708439) (lf 806232303356608520) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 140746078945294) (lf 12416622761) (lf 12416622761)) (lf 123710025212065) (lf 3440927)) (node (node (lf 990895282853224602) (lf 1112519960179884058) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819226783) (lf 1062946276331094064) (lf 12819226783) (lf 12819226783)) (lf 13429788191944845590572) (lf 3514795)) (node (node (lf 6912548903) (lf 5682227753418909384712) (lf 6912548903) (lf 6912548903)) (lf 14832738445) (lf 16443547861) (lf 954862086713409588))) (node (node (node (lf 221195) (lf 1080969475228434476) (lf 221195) (lf 221195)) (node (lf 132503030833321) (lf 8781442889593360089100) (lf 132503030833321) (lf 132503030833321)) (lf 12839366271999406669852) (lf 141304359002361)) (node (node (lf 12416393353) (lf 792710503654096908) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 846761397710192666) (lf 138001394393243) (lf 138001394393243)) (lf 15906676963) (lf 3473719)) (node (node (lf 122606352326811) (lf 1112492473865175088) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744801) (lf 1153024867290447932) (lf 141300197744801) (lf 141300197744801)) (lf 132507192058031) (lf 3391859)) (node (node (lf 97318121824393) (lf 5903651732698609958920) (lf 97318121824393) (lf 97318121824393)) (lf 1513262256791076936) (lf 8523849851) (lf 131954818285640))) (node (node (node (lf 9961593105864873598986) (lf 8265006135112823734324) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1482805) (lf 9445723834631716569100) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 3162371)) (node (node (lf 1286173) (lf 1153019920293822476) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 792721500716531744) (lf 68723839311925) (lf 68723839311925)) (lf 8121016421) (lf 3227975)) (node (node (lf 35736342732825) (lf 103362079621180) (lf 35736342732825) (lf 35736342732825)) (node (lf 14228750536) (lf 1071978764487606352) (lf 14228750536) (lf 14228750536)) (lf 140753663541484) (lf 3441023)) (node (node (lf 59927477723149) (lf 8117360100739585015816) (lf 59927477723149) (lf 59927477723149)) (lf 1810645) (lf 70926889607277) (lf 1080956279746527256)))) (node (node (node (node (lf 73735) (lf 8264979100320919928860) (lf 73735) (lf 73735)) (node (lf 15906218125) (lf 693631310173945868) (lf 15906218125) (lf 15906218125)) (lf 16711753881) (lf 9445872513900345131196)) (node (node (lf 10182981046451145162756) (lf 1135039062794535012) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 9076653869361316282518) (lf 990888681219162126) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010329693) (lf 3178773)) (node (node (lf 51131384569869) (lf 846775146571595802) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592287) (lf 9445723845626832846880) (lf 4362592287) (lf 4362592287)) (lf 16846266603) (lf 3539287)) (node (node (lf 8265006124671624741008) (lf 130849266335795) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1486246157188972554) (lf 8121131093) (lf 837756401773658142))) (node (node (node (lf 92918464454791) (lf 1080958479172468766) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416622125) (lf 6493974566855176880140) (lf 35737416622125) (lf 35737416622125)) (lf 16846135515) (lf 9445881521099734106334)) (node (node (lf 1677910025) (lf 98415418146824) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 6493974574551758274586) (lf 12953526425) (lf 12953526425)) (lf 17248821469) (lf 3277089)) (node (node (lf 18144022454287) (lf 87966299349024) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738356162593) (lf 8707854091473201627184) (lf 35738356162593) (lf 35738356162593)) (lf 139104127590573) (lf 3178861)) (node (node (lf 11342766215) (lf 630578719991365640) (lf 11342766215) (lf 11342766215)) (lf 6376005711) (lf 1040503) (lf 864793392700719162))) (node (node (node (lf 1206988891270258698) (lf 1080981569856520236) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8855301943827497320616) (lf 8191201122429109239820) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 139103053766869) (lf 141304358969537)) (node (node (lf 85232590831888008332066826) (lf 1112492471449255948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 9445579727140221845530) (lf 1548349) (lf 1548349)) (lf 1941733) (lf 3440955)) (node (node (lf 122608365592731) (lf 135801497845808) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197728417) (lf 9445723861019995635772) (lf 141300197728417) (lf 141300197728417)) (lf 131407411994799) (lf 3252619)) (node (node (lf 101716705222793) (lf 8117261021547782684680) (lf 101716705222793) (lf 101716705222793)) (lf 1728595) (lf 8523833403) (lf 1117015862554853472))) (node (node (node (lf 97317584773257) (lf 1135039059975962682) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098981675520925874) (lf 9445804899425009385484) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 69825364451415) (lf 3178761)) (node (node (lf 51129505521691) (lf 98417028366350) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570745373) (lf 8781442900588476366880) (lf 68723570745373) (lf 68723570745373)) (lf 8121016361) (lf 3195211)) (node (node (lf 10625756950164884652056) (lf 1062952878165819452) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 6912925769) (lf 1153052355081388112) (lf 6912925769) (lf 6912925769)) (lf 140753663525040) (lf 702645114417414168)) (node (node (lf 11879686285) (lf 846751502105542664) (lf 11879686285) (lf 11879686285)) (lf 1761367) (lf 70926889492541) (lf 1080990364607496216))))) (node (node (node (node (node (lf 155653) (lf 1080950782456741916) (lf 155653) (lf 155653)) (node (lf 12684992653) (lf 9445579717244617195528) (lf 12684992653) (lf 12684992653)) (lf 14967038103) (lf 114852675792889672658419772)) (node (node (lf 792721505079361672) (lf 1080987069293789256) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515687) (lf 1062934181702746126) (lf 1515687) (lf 1515687)) (lf 105785658228184424664121374) (lf 3195149)) (node (node (lf 51129237069837) (lf 120958292295694) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399665309) (lf 8707709967489032486944) (lf 103916399665309) (lf 103916399665309)) (lf 8120770601) (lf 3178833)) (node (node (lf 88521223381137) (lf 1153024870713393212) (lf 88521223381137) (lf 88521223381137)) (lf 1468229559387799558) (lf 2007267) (lf 1134990678645768216))) (node (node (node (lf 319495) (lf 9298023790048298139676) (lf 319495) (lf 319495)) (node (lf 61026184060943) (lf 990868890009583628) (lf 61026184060943) (lf 61026184060943)) (lf 1117015867253129368) (lf 2089087)) (node (node (lf 5838725143) (lf 806221308240166920) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 1062952873400696846) (lf 4362543145) (lf 4362543145)) (lf 70925010313297) (lf 3424537)) (node (node (lf 121506572230797) (lf 135800021450778) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341871) (lf 8117414165925346115632) (lf 8523341871) (lf 8523341871)) (lf 1925347) (lf 3293533)) (node (node (lf 15369412777) (lf 1062970470351863900) (lf 15369412777) (lf 15369412777)) (lf 1925327) (lf 7852433461) (lf 1008900884195442732))) (node (node (node (lf 756688309946753158) (lf 1080990365681238056) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1369129474381414440) (lf 8707583855704349605900) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 14698569883) (lf 2105473)) (node (node (lf 10330428900450345598984) (lf 1071931485487259656) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11584834534455804051482) (lf 8781370839695903424538) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6778806307) (lf 3178801)) (node (node (lf 17044242358287) (lf 1112518861070893088) (lf 17044242358287) (lf 17044242358287)) (node (lf 35737953509409) (lf 8781713125362212110384) (lf 35737953509409) (lf 35737953509409)) (lf 9298240007367613317292) (lf 3342701)) (node (node (lf 1035923583082487942) (lf 720650709317566472) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 647183) (lf 2023655) (lf 900825488254632000))) (node (node (node (lf 112161729937549) (lf 1135039059036438572) (lf 112161729937549) (lf 112161729937549)) (node (lf 434227) (lf 999876089399083020) (lf 434227) (lf 434227)) (lf 139103053652125) (lf 141303956250817)) (node (node (lf 102814874558611) (lf 999897532962947084) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064504365) (lf 1153006175592775706) (lf 33539064504365) (lf 33539064504365)) (lf 843815) (lf 3350935)) (node (node (lf 999903581619609750) (lf 1071955129416925232) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9445602264933595545776) (lf 9445795918614033694780) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9372026984762365821102) (lf 3219847)) (node (node (lf 128655344124076) (lf 6936696422425988169736) (lf 128655344124076) (lf 128655344124076)) (lf 981902380739747986) (lf 17114816747) (lf 136355549151352)))) (node (node (node (node (lf 1204359) (lf 1080958479038251036) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 1071931485487497224) (lf 11879686285) (lf 11879686285)) (lf 16711868629) (lf 141304224719069)) (node (node (lf 10403111059) (lf 1135039060915486792) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 87966299193358) (lf 1466535) (lf 1466535)) (lf 8265145767599913156766) (lf 3326221)) (node (node (lf 6241394717) (lf 135805524606990) (lf 6241394717) (lf 6241394717)) (node (lf 106115557073053) (lf 999887084515360800) (lf 106115557073053) (lf 106115557073053)) (lf 1621361843262521384) (lf 3293521)) (node (node (lf 123705863938193) (lf 135804450734160) (lf 123705863938193) (lf 123705863938193)) (lf 598025) (lf 2056419) (lf 864776900026302492))) (node (node (node (lf 1122313) (lf 1080981568782778396) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 5903651734897633214476) (lf 12819243183) (lf 12819243183)) (lf 6241869907) (lf 115457138711704186634616894)) (node (node (lf 10671546515) (lf 135798812950536) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 122052099571726) (lf 8120639529) (lf 8120639529)) (lf 12987084341976450596896) (lf 3244315)) (node (node (lf 121508719763613) (lf 1112518860668239898) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 9445579739234849751088) (lf 12819325103) (lf 12819325103)) (lf 1639378441399517284) (lf 3277151)) (node (node (lf 15302295720) (lf 1071986465699643500) (lf 15302295720) (lf 15302295720)) (lf 1941709) (lf 16980549861) (lf 837768496401563700))) (node (node (node (lf 900812294652559497) (lf 1080962878158569516) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 106114751783057) (lf 8117360102938608271372) (lf 106114751783057) (lf 106114751783057)) (lf 68725718605853) (lf 70926889394241)) (node (node (lf 101715631349897) (lf 806229005090111500) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559963) (lf 8191147086930162090010) (lf 105016045559963) (lf 105016045559963)) (lf 15772475619) (lf 3424565)) (node (node (lf 52231030431759) (lf 846773490995847216) (lf 52231030431759) (lf 52231030431759)) (node (lf 96718788228421268288241696) (lf 999902477678149692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13503584176538449985582) (lf 3342703)) (node (node (lf 3825541129) (lf 990866690986328072) (lf 3825541129) (lf 3825541129)) (lf 16040845519) (lf 17249018101) (lf 1135012668878323776))) (node (node (node (lf 9961448981879698046982) (lf 1080966177230372916) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482931) (lf 8191345237617185357836) (lf 1482931) (lf 1482931)) (lf 9298167940976811278492) (lf 9482770506746634698944)) (node (node (lf 981886983952629915) (lf 1071955127001006092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860077) (lf 8707863086577828479002) (lf 68723570860077) (lf 68723570860077)) (lf 1108016365720846502) (lf 3547567)) (node (node (lf 35736342749209) (lf 1153057306105086000) (lf 35736342749209) (lf 35736342749209)) (node (lf 15369674953) (lf 1071977664975962192) (lf 15369674953) (lf 15369674953)) (lf 132507192107185) (lf 3539325)) (node (node (lf 33538393350157) (lf 8781370829800298774536) (lf 33538393350157) (lf 33538393350157)) (lf 14832804051) (lf 16846119099) (lf 1080949682676662296)))) (node (node (node (node (lf 106501) (lf 7379508363183486566428) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 8707863076682223829000) (lf 130304007577741) (lf 130304007577741)) (lf 16711852185) (lf 139104664395965)) (node (node (lf 1946361875) (lf 1135039062526099552) (lf 1946361875) (lf 1946361875)) (node (lf 2023615) (lf 1071944679626637326) (lf 2023615) (lf 2023615)) (lf 9371950412022486253726) (lf 3260687)) (node (node (lf 4093878285) (lf 792718200235491354) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401697964) (lf 8191345248612301635616) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13355992209000642732130) (lf 3424597)) (node (node (lf 8264866511433774596240) (lf 129754385449040) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 876623) (lf 1859763) (lf 1134992877669023772))) (node (node (node (lf 9740205152083657170950) (lf 9150620974244193681436) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176731410598) (lf 8117261023746805940236) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 8255135771) (lf 141304358887615)) (node (node (lf 14429642887) (lf 806241099449761800) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 999920069864292366) (lf 12416622745) (lf 12416622745)) (lf 17248821471) (lf 3490079)) (node (node (lf 990895282651873420) (lf 806241101060374560) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 1071953475720052784) (lf 17114325167) (lf 17114325167)) (lf 1639378441399468076) (lf 3539297)) (node (node (lf 6912532515) (lf 5903588682303826657288) (lf 6912532515) (lf 6912532515)) (lf 15906480269) (lf 16443547829) (lf 1008905282241953844))) (node (node (node (lf 1155085) (lf 9298023798844391161900) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 9445525676248111906828) (lf 106114751766673) (lf 106114751766673)) (lf 12839492374438441861148) (lf 141304359002353)) (node (node (lf 828750302635278472) (lf 806241099718197260) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325083) (lf 8117414153830718210074) (lf 12819325083) (lf 12819325083)) (lf 1876195) (lf 3506487)) (node (node (lf 122606352326807) (lf 96762392371248) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557171361) (lf 8191345264005464424508) (lf 106115557171361) (lf 106115557171361)) (lf 140203907735759) (lf 3424627)) (node (node (lf 12416589993) (lf 6493947543058389352456) (lf 12416589993) (lf 12416589993)) (lf 184723389923400) (lf 8389615723) (lf 1135017066924834888))) (node (node (node (lf 88520417976457) (lf 9298023803242437673012) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966136882) (lf 8707863078881247084556) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 53332690034775) (lf 3227907)) (node (node (lf 2214830107) (lf 84665818103822) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311901) (lf 8117360113933724549152) (lf 68723839311901) (lf 68723839311901)) (lf 6913040457) (lf 3293511)) (node (node (lf 53330676293661) (lf 135802303152188) (lf 53330676293661) (lf 53330676293661)) (node (lf 15302492360) (lf 1153043558988234832) (lf 15302492360) (lf 15302492360)) (lf 132507124990128) (lf 3539327)) (node (node (lf 1351139265865949196) (lf 8707655911099364409352) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 16443482325) (lf 68727732019293) (lf 1080958478769815576)))) (node (node (node (node (lf 1543626759) (lf 1080966175619760156) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 720652908340822028) (lf 130304812884109) (lf 130304812884109)) (lf 1117015867253227720) (lf 9445872513900345000124)) (node (node (lf 10182981059645553180690) (lf 1117024664419237990) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1515577) (lf 1153018270220419086) (lf 1515577) (lf 1515577)) (lf 53332690051105) (lf 3195157)) (node (node (lf 88521223397517) (lf 1112492472388780058) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523358271) (lf 8707863089876363362336) (lf 8523358271) (lf 8523358271)) (lf 1941739) (lf 3178845)) (node (node (lf 8265006124671490523280) (lf 130853897093200) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1695949) (lf 8121131061) (lf 864777999537930270))) (node (node (node (lf 110510650499207) (lf 1135039058096914462) (lf 110510650499207) (lf 110510650499207)) (node (lf 11215908654132681343016) (lf 6936696424625011425292) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14832853147) (lf 9445881521099734106302)) (node (node (lf 2214797321) (lf 74774777298952) (lf 2214797321) (lf 2214797321)) (node (lf 12416524441) (lf 6936696432321592819738) (lf 12416524441) (lf 12416524441)) (lf 15101304993) (lf 3457315)) (node (node (lf 52229017165851) (lf 98417028759584) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222010417) (lf 8781641067768174051376) (lf 35738222010417) (lf 35738222010417)) (lf 9298240007368016167084) (lf 3195245)) (node (node (lf 15503532199) (lf 8117197971152999383048) (lf 15503532199) (lf 15503532199)) (lf 7449747535) (lf 974951) (lf 900822189719748666))) (node (node (node (lf 9887652997285959254020) (lf 1080987067414741036) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8855234388183685070992) (lf 8707709956493916209164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 121510733455517) (lf 141304358904001)) (node (node (lf 85232590957989897477251082) (lf 98415686582284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026805) (lf 990876586591518746) (lf 35738222026805) (lf 35738222026805)) (lf 2007269) (lf 3522875)) (node (node (lf 855771900802187414) (lf 990890336124108848) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115288670369) (lf 8707863105269526151228) (lf 106115288670369) (lf 106115288670369)) (lf 140203773452463) (lf 3375481)) (node (node (lf 828759099802173576) (lf 8191047997842755108872) (lf 828759099802173576) (lf 828759099802173576)) (lf 5839167571) (lf 17114833147) (lf 1135030261064368224))) (node (node (node (lf 87970662154376) (lf 8265042170506912530496) (lf 87970662154376) (lf 87970662154376)) (node (lf 516153) (lf 720660604922314766) (lf 516153) (lf 516153)) (lf 52232909938719) (lf 3211529)) (node (node (lf 1946378253) (lf 98418102239246) (lf 1946378253) (lf 1946378253)) (node (lf 95509714830349899919622172) (lf 9445525687243228184608) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6912811049) (lf 3244363)) (node (node (lf 10625756967207516225564) (lf 1112518862949941308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1468229559387799624) (lf 8707863122861712195676) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 679987) (lf 810731505474502680)) (node (node (lf 15906250925) (lf 8117414143935113560072) (lf 15906250925) (lf 15906250925)) (lf 6376054867) (lf 70926889361469) (lf 1135039057694261272))))) (node (node (node (node (node (lf 90119) (lf 7379454319987958022172) (lf 90119) (lf 90119)) (node (lf 15906349229) (lf 990866690986868744) (lf 15906349229) (lf 15906349229)) (lf 1108007568553951382) (lf 114852675792889672658288700)) (node (node (lf 1204243) (lf 1080989268317077576) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 1071941381091704846) (lf 1515671) (lf 1515671)) (lf 140202833862815) (lf 3244301)) (node (node (lf 51131384569883) (lf 135804450734094) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021045) (lf 8781496943784004911136) (lf 139100906021045) (lf 139100906021045)) (lf 1621361843396968520) (lf 3211601)) (node (node (lf 106113677893785) (lf 1153024867290767420) (lf 106113677893785) (lf 106113677893785)) (lf 1646665) (lf 2007251) (lf 711654512695427100))) (node (node (node (lf 10134560903) (lf 8486403079600620503068) (lf 10134560903) (lf 10134560903)) (node (lf 11142112670088899641358) (lf 999876089398542348) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1117015867118911640) (lf 70927023726687)) (node (node (lf 10268893331) (lf 74770213355528) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 1071960072789655566) (lf 4362543129) (lf 4362543129)) (lf 53332555735073) (lf 3522841)) (node (node (lf 121508719730843) (lf 990890334647713818) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575611) (lf 8191201142220318539824) (lf 12953575611) (lf 12953575611)) (lf 2056427) (lf 3342685)) (node (node (lf 12081004712) (lf 1071977664975962163) (lf 12081004712) (lf 12081004712)) (lf 1925339) (lf 16980582645) (lf 131952939237420))) (node (node (node (lf 900803498022609030) (lf 1117024660258488360) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 106114751783081) (lf 8781370831999322030092) (lf 106114751783081) (lf 106114751783081)) (lf 16846119067) (lf 70927023841345)) (node (node (lf 88520954929289) (lf 1071955126732570632) (lf 88520954929289) (lf 88520954929289)) (node (lf 11585104751533025091634) (lf 6936768489915630878746) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 6913024035) (lf 3211569)) (node (node (lf 34636696870927) (lf 1071944679626792992) (lf 34636696870927) (lf 34636696870927)) (node (lf 70922862534705) (lf 9445795912016963928112) (lf 70922862534705) (lf 70922862534705)) (lf 1957999) (lf 3211631)) (node (node (lf 1384489) (lf 792708304429236232) (lf 1384489) (lf 1384489)) (lf 7449862223) (lf 2023639) (lf 1008911879311720512))) (node (node (node (lf 918828892453732493) (lf 1144046258291195948) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 483379) (lf 1062926485121794060) (lf 483379) (lf 483379)) (lf 9298167940976811344076) (lf 9482770506747171700960)) (node (node (lf 120409073885339) (lf 1062926485121556492) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064504349) (lf 8191345245313766752282) (lf 33539064504349) (lf 33539064504349)) (lf 7449927779) (lf 3375425)) (node (node (lf 999903581552459926) (lf 1153018270220443696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9445602264933595480224) (lf 9445804925813288452156) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9372026984762097385646) (lf 3375485)) (node (node (lf 15704998060) (lf 720650712538939400) (lf 15704998060) (lf 15704998060)) (lf 1744981) (lf 17114816731) (lf 138554572406908)))) (node (node (node (node (lf 1196166) (lf 9297933718055750565916) (lf 1196166) (lf 1196166)) (node (lf 15906250925) (lf 1152996279988125704) (lf 15906250925) (lf 15906250925)) (lf 15101239497) (lf 141304224653533)) (node (node (lf 14161207443) (lf 1135039061720793172) (lf 14161207443) (lf 14161207443)) (node (lf 1466519) (lf 990879885126008846) (lf 1466519) (lf 1466519)) (lf 9371954918371161194654) (lf 3162383)) (node (node (lf 33537319477261) (lf 130853897093134) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472861) (lf 1062937480238071840) (lf 139101174472861) (lf 139101174472861)) (lf 1925227) (lf 3342673)) (node (node (lf 123708011454621) (lf 122057803939920) (lf 123708011454621) (lf 123708011454621)) (lf 5436416009) (lf 2056403) (lf 900805697045331996))) (node (node (node (lf 9740061028098481635332) (lf 1080987066340999196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040468655) (lf 6493947545257412608012) (lf 16040468655) (lf 16040468655)) (lf 6241869851) (lf 141304358985967)) (node (node (lf 14429642899) (lf 806229004821676040) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 129749620490254) (lf 8120639513) (lf 8120639513)) (lf 15101321437) (lf 3277083)) (node (node (lf 121508719730829) (lf 1071941381091909658) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325087) (lf 990888681219424304) (lf 12819325087) (lf 12819325087)) (lf 1639370194860933164) (lf 3318163)) (node (node (lf 15302295724) (lf 1112519965682810988) (lf 15302295724) (lf 15302295724)) (lf 1679501) (lf 16980549845) (lf 864790094165835828))) (node (node (node (lf 106507) (lf 8264979109117012951084) (lf 106507) (lf 106507)) (node (lf 132503030849681) (lf 8191147079233580695564) (lf 132503030849681) (lf 132503030849681)) (lf 68725987057749) (lf 70926620958785)) (node (node (lf 10805780617) (lf 806232303625043980) (lf 10805780617) (lf 10805780617)) (node (lf 12685107355) (lf 8781442897289941483546) (lf 12685107355) (lf 12685107355)) (lf 128658297356515) (lf 3359031)) (node (node (lf 86441664369572614550798358) (lf 846775148047990832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115691421857) (lf 1062952873400860732) (lf 106115691421857) (lf 106115691421857)) (lf 13503584176538181550126) (lf 3482023)) (node (node (lf 11879653543) (lf 1062924286097997832) (lf 11879653543) (lf 11879653543)) (lf 15973728463) (lf 17249018041) (lf 1144019868133081152))) (node (node (node (lf 9961593097067773902854) (lf 9297996781644673400884) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1532083) (lf 8707854071681992327180) (lf 1532083) (lf 1532083)) (lf 9298154428528259072156) (lf 9482770504547611443392)) (node (node (lf 981886983818403986) (lf 1071933685114978316) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977645) (lf 8781713113267584204826) (lf 35738221977645) (lf 35738221977645)) (lf 135255434215590) (lf 3162439)) (node (node (lf 53328528793625) (lf 103359462211635) (lf 53328528793625) (lf 53328528793625)) (node (lf 15369674957) (lf 1153042459476590672) (lf 15369674957) (lf 15369674957)) (lf 141303419363505) (lf 3359103)) (node (node (lf 59927477755949) (lf 6936768480020026228744) (lf 59927477755949) (lf 59927477755949)) (lf 1745107) (lf 9372081034554964132026) (lf 6346391613663047041048)))) (node (node (node (node (lf 1105927) (lf 8264952078723155656732) (lf 1105927) (lf 1105927)) (node (lf 12684992653) (lf 8781713103371979554824) (lf 12684992653) (lf 12684992653)) (lf 16711950537) (lf 139104127525053)) (node (node (lf 5704687641) (lf 1080990369707769956) (lf 5704687641) (lf 5704687641)) (node (lf 1368215) (lf 846773490995822606) (lf 1368215) (lf 1368215)) (lf 1843297) (lf 3293455)) (node (node (lf 6241361933) (lf 806241100657721370) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808194401697948) (lf 8707854082677108604960) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16040960235) (lf 3359063)) (node (node (lf 8265006124671624773784) (lf 129750358917200) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 647179) (lf 1728691) (lf 1144000076923781148))) (node (node (node (lf 9740205152083657170948) (lf 1135039057962696732) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1450033) (lf 8191048000041778364428) (lf 1450033) (lf 1450033)) (lf 14967087323) (lf 140204578824415)) (node (node (lf 7895918115861830975622) (lf 1112492471180820488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 1062970465587003406) (lf 16711622837) (lf 16711622837)) (lf 15101321377) (lf 3178785)) (node (node (lf 990895282853224588) (lf 1112485875721568288) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 1153018270220681264) (lf 17114325151) (lf 17114325151)) (lf 139104127639781) (lf 3309929)) (node (node (lf 6912598055) (lf 6493884492663606050824) (lf 6912598055) (lf 6912598055)) (lf 1695823) (lf 16443416757) (lf 1116991673299042356))) (node (node (node (lf 1206980094170578948) (lf 1080973873275011116) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132504104607913) (lf 846753701128798220) (lf 132504104607913) (lf 132504104607913)) (lf 12839492372788973043740) (lf 141304358969585)) (node (node (lf 1269787) (lf 846753699786547212) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 8191201130125690634266) (lf 16845856923) (lf 16845856923)) (lf 16443613413) (lf 3522871)) (node (node (lf 122608365609119) (lf 98418102501424) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557105825) (lf 8707854098070271393852) (lf 106115557105825) (lf 106115557105825)) (lf 140203907735727) (lf 3473779)) (node (node (lf 11879653513) (lf 6936669400828223897608) (lf 11879653513) (lf 11879653513)) (lf 184724396580942) (lf 8389615675) (lf 1144024266179592264))) (node (node (node (lf 97316510998665) (lf 1135039059573309492) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685090997) (lf 8781650055176219508748) (lf 12685090997) (lf 12685090997)) (lf 53332690001951) (lf 3318163)) (node (node (lf 18143888236557) (lf 98416625664014) (lf 18143888236557) (lf 18143888236557)) (node (lf 33538661785629) (lf 8191147090228696973344) (lf 33538661785629) (lf 33538661785629)) (lf 6913040425) (lf 3342663)) (node (node (lf 53330676293657) (lf 999902477677985843) (lf 53330676293657) (lf 53330676293657)) (node (lf 15302557896) (lf 1071986461069115472) (lf 15302557896) (lf 15302557896)) (lf 1153054011731837104) (lf 3309953)) (node (node (lf 1450157) (lf 8781442887394336833544) (lf 1450157) (lf 1450157)) (lf 2007253) (lf 68727731888189) (lf 7379508360984463310872)))) (node (node (node (node (lf 2617368583) (lf 9297996768450533867548) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 792710503452491788) (lf 1433647) (lf 1433647)) (lf 1008923978503880856) (lf 9445872513899808129212)) (node (node (lf 10182981059645553131524) (lf 1135039062928752742) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4362543157) (lf 103359462211598) (lf 4362543157) (lf 4362543157)) (lf 70925010329681) (lf 3227925)) (node (node (lf 103914654638235) (lf 84667764465690) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341791) (lf 9445732852826087604256) (lf 4228341791) (lf 4228341791)) (lf 16040943843) (lf 3195229)) (node (node (lf 1306097771362959395) (lf 130849870561360) (lf 1306097771362959395) (lf 1306097771362959395)) (lf 1794253) (lf 8389566565) (lf 1134993977180651550))) (node (node (node (lf 110512261111943) (lf 1080958479843557416) (lf 110512261111943) (lf 110512261111943)) (node (lf 1369121227842879528) (lf 720652911562194956) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14967070931) (lf 9445881521099733975230)) (node (node (lf 3825475609) (lf 135798813491208) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 720660608143589402) (lf 16711622825) (lf 16711622825)) (lf 141302345474209) (lf 3375405)) (node (node (lf 18144022421519) (lf 87968916832288) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221944865) (lf 9445723854422925869104) (lf 35738221944865) (lf 35738221944865)) (lf 8855504637150434525356) (lf 3244397)) (node (node (lf 11745419399) (lf 8190984947447971807240) (lf 11745419399) (lf 11745419399)) (lf 5436465167) (lf 974935) (lf 1008908580776837178))) (node (node (node (lf 95118293082253) (lf 1080989266438029356) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855301943827497320592) (lf 8781496932788888633356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 139103053766813) (lf 141304224751809)) (node (node (lf 85232590957988797898440714) (lf 135799081926668) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026797) (lf 999883785980477466) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 3277117)) (node (node (lf 999887088878043286) (lf 999897535378866224) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197695649) (lf 8781650081564498575420) (lf 141300197695649) (lf 141300197695649)) (lf 9372026984762366017742) (lf 3424633)) (node (node (lf 12550791341) (lf 8707556831907562078216) (lf 12550791341) (lf 12550791341)) (lf 12470404365078758055954) (lf 16980599019) (lf 1144037460319125600))) (node (node (node (lf 96766755176584) (lf 1080987068756918336) (lf 96766755176584) (lf 96766755176584)) (node (lf 93696104730989123072213014) (lf 792718200033984526) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 69825364451359) (lf 3227913)) (node (node (lf 4093878299) (lf 103366105989134) (lf 4093878299) (lf 4093878299)) (node (lf 95509714816837451367415836) (lf 846764696245076000) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8121000009) (lf 3260747)) (node (node (lf 88521357631633) (lf 1071960072789655603) (lf 88521357631633) (lf 88521357631633)) (node (lf 1468220762757857286) (lf 9445732885811436437596) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 111830139851395718072385586) (lf 837753103238774808)) (node (node (lf 1548461) (lf 8191201120230085984264) (lf 1548461) (lf 1548461)) (lf 12618104422856248672278) (lf 68727329366109) (lf 6641539521041959993372))))) (node (node (node (node (node (lf 155655) (lf 8486258964412544385052) (lf 155655) (lf 155655)) (node (lf 15906218125) (lf 999873890375827464) (lf 15906218125) (lf 15906218125)) (lf 15101255893) (lf 141304224768221)) (node (node (lf 221203) (lf 1080990367828721736) (lf 221203) (lf 221203)) (node (lf 2023609) (lf 792721498568917006) (lf 2023609) (lf 2023609)) (lf 140202699579551) (lf 3260685)) (node (node (lf 2214830093) (lf 129754385448974) (lf 2214830093) (lf 2214830093)) (node (lf 103916399599773) (lf 9445579730438756728864) (lf 103916399599773) (lf 103916399599773)) (lf 1621351947657871400) (lf 3244369)) (node (node (lf 123705863938201) (lf 1153057306910392380) (lf 123705863938201) (lf 123705863938201)) (lf 663625) (lf 2007219) (lf 810733704497758236))) (node (node (node (lf 11208302727) (lf 9150485866255372320796) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567662002214) (lf 1062926485121253388) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1794139) (lf 69826438225983)) (node (node (lf 10671562903) (lf 98415417606152) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 1153024867290284046) (lf 8120705081) (lf 8120705081)) (lf 70925010313249) (lf 3162395)) (node (node (lf 103914654638221) (lf 1112510064575086618) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575599) (lf 8707709976285125509168) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3162463)) (node (node (lf 125356406571176) (lf 1071977669606621276) (lf 125356406571176) (lf 125356406571176)) (lf 128657491869900) (lf 16712114405) (lf 1144008873016803372))) (node (node (node (lf 900812294115631238) (lf 1135039058768003112) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318524493969) (lf 6936768482219049484300) (lf 97318524493969) (lf 97318524493969)) (lf 1810525) (lf 70927023808577)) (node (node (lf 10805780631) (lf 98415686041612) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 792718202181648410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15504023779) (lf 3309873)) (node (node (lf 52228882915343) (lf 1071955128343183392) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862469153) (lf 9445804919216218685488) (lf 70922862469153) (lf 70922862469153)) (lf 13503584176538450182222) (lf 3285391)) (node (node (lf 2751782921) (lf 846751500762988552) (lf 2751782921) (lf 2751782921)) (lf 6375989263) (lf 2039929) (lf 131954281414720))) (node (node (node (lf 112161730035853) (lf 1080990366083891246) (lf 112161730035853) (lf 112161730035853)) (node (lf 417827) (lf 1071933684510752780) (lf 417827) (lf 417827)) (lf 8265136760400524181660) (lf 9482770506747171700928)) (node (node (lf 837756402579759250) (lf 1062947927746248716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 8707854079378573721626) (lf 68723570860085) (lf 68723570860085)) (lf 131407143526567) (lf 3440961)) (node (node (lf 1318945) (lf 1153019922709741616) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 999920069864292432) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9372022478413690945710) (lf 3416479)) (node (node (lf 15704998062) (lf 8191075019440519381000) (lf 15704998062) (lf 15704998062)) (lf 6241820755) (lf 17114816699) (lf 1135043455203901560)))) (node (node (node (node (lf 872488965) (lf 1080959578549895196) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 8707854069482969071624) (lf 103915728511117) (lf 103915728511117)) (lf 16711950549) (lf 141304224653501)) (node (node (lf 14161240211) (lf 1080990368768245846) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 999887084514967566) (lf 1564839) (lf 1564839)) (lf 9371954918371161129118) (lf 3211535)) (node (node (lf 51129505521677) (lf 806232304564568090) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905906333) (lf 1071944679627030560) (lf 139100905906333) (lf 139100905906333)) (lf 7449976939) (lf 3342675)) (node (node (lf 106113677861009) (lf 135804584968272) (lf 106113677861009) (lf 106113677861009)) (lf 1646729) (lf 2056371) (lf 1008892088102420508))) (node (node (node (lf 9740205143286557491204) (lf 9371954881531346681884) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 6936669403027247153164) (lf 16040452263) (lf 16040452263)) (lf 6376087579) (lf 141304358985951)) (node (node (lf 10671546503) (lf 1112473779482869768) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 130849266335758) (lf 12953526453) (lf 12953526453)) (lf 141302345490653) (lf 3326235)) (node (node (lf 990879889489084556) (lf 1071955127940530202) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325179) (lf 999895880608383024) (lf 17114325179) (lf 17114325179)) (lf 1639378441399517228) (lf 3342687)) (node (node (lf 3154452519) (lf 630578715562180616) (lf 3154452519) (lf 3154452519)) (lf 15906611405) (lf 16980549813) (lf 900818891184865332))) (node (node (node (lf 122891) (lf 8265006130714777223212) (lf 122891) (lf 122891)) (node (lf 106114751766697) (lf 8707655913298387664908) (lf 106114751766697) (lf 106114751766697)) (lf 12839492374438441861204) (lf 14167680482238421467232)) (node (node (lf 12416458905) (lf 1112477078286237708) (lf 12416458905) (lf 12416458905)) (node (lf 16845873339) (lf 9445525683944693301274) (lf 16845873339) (lf 16845873339)) (lf 1876069) (lf 3424567)) (node (node (lf 105014166282395) (lf 846773494955343920) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 1071960072789819452) (lf 106115691323553) (lf 106115691323553)) (lf 140203907735787) (lf 3359091)) (node (node (lf 11342766217) (lf 1071931485486956552) (lf 11342766217) (lf 11342766217)) (lf 1513262256791076936) (lf 1153058410315284664) (lf 1008916277358231624))) (node (node (node (lf 9961593105863866925062) (lf 7379562419573154644020) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466515) (lf 8781641047976964751372) (lf 1466515) (lf 1466515)) (lf 9298167940976408625308) (lf 9482761497348356702400)) (node (node (lf 981886983952621714) (lf 1112519959240359948) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 6936768493214165762080) (lf 35738221977629) (lf 35738221977629)) (lf 135255904018598) (lf 3211591)) (node (node (lf 53330676293663) (lf 103366106153020) (lf 53330676293663) (lf 53330676293663)) (node (lf 125358554317000) (lf 1062971565098647632) (lf 125358554317000) (lf 125358554317000)) (lf 141303419347121) (lf 3383707)) (node (node (lf 59926672416781) (lf 792708306576998408) (lf 59926672416781) (lf 59926672416781)) (lf 14832804051) (lf 2072701) (lf 6641539518842936737816)))) (node (node (node (node (lf 1006706695) (lf 9297969746852769595420) (lf 1006706695) (lf 1006706695)) (node (lf 15906349229) (lf 9445795890026731372552) (lf 15906349229) (lf 15906349229)) (lf 15101141145) (lf 9445872513900345131228)) (node (node (lf 10182836931263069306884) (lf 1117024664285020260) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 2023575) (lf 96762392346638) (lf 2023575) (lf 2023575)) (lf 53332690051153) (lf 3326223)) (node (node (lf 6241624093) (lf 1112485875318915098) (lf 6241624093) (lf 6241624093)) (node (lf 4362592315) (lf 8781641058972081029152) (lf 4362592315) (lf 4362592315)) (lf 15906726115) (lf 3408215)) (node (node (lf 8265006124671624773776) (lf 135805524607056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 876635) (lf 9224480056518695862450) (lf 810734804009386014))) (node (node (node (lf 84122371432583) (lf 1144046257217454108) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189365801) (lf 8781343810401557757964) (lf 26941189365801) (lf 26941189365801)) (lf 14832853203) (lf 140203773386943)) (node (node (lf 1253401) (lf 74772159815688) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 1071977664975962126) (lf 12953526441) (lf 12953526441)) (lf 141302345490593) (lf 3211553)) (node (node (lf 1302559) (lf 1112492472791433248) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8191345257408394657840) (lf 1581121) (lf 1581121)) (lf 132507057823917) (lf 3441003)) (node (node (lf 11745435815) (lf 6936606350433440595976) (lf 11745435815) (lf 11745435815)) (lf 663631) (lf 991351) (lf 1144013271063314484))) (node (node (node (lf 1206988890263601156) (lf 1080980470344876076) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7084346957107568115856) (lf 8117414146134136815628) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12839492374438441811996) (lf 141304358969569)) (node (node (lf 85231410240267290920763402) (lf 846775145632071692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029082) (lf 8707709964190497603610) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443613413) (lf 3359035)) (node (node (lf 122606218076311) (lf 96765009854512) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197728433) (lf 8781641074365243818044) (lf 141300197728433) (lf 141300197728433)) (lf 132507191861423) (lf 3539315)) (node (node (lf 12416524425) (lf 693629114774667272) (lf 12416524425) (lf 12416524425)) (lf 184724396580936) (lf 8523833451) (lf 131956428898400))) (node (node (node (lf 97317584773261) (lf 8265006138411358617658) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443220149) (lf 8781713105571002810380) (lf 16443220149) (lf 16443220149)) (lf 69825498701855) (lf 3383707)) (node (node (lf 33537319477275) (lf 135800021008398) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810925) (lf 8707655924293503942688) (lf 68723570810925) (lf 68723570810925)) (lf 8121016393) (lf 3162443)) (node (node (lf 10625612834976808796184) (lf 999902479355985980) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15302557900) (lf 1153051255569743952) (lf 15302557900) (lf 15302557900)) (lf 140753663541424) (lf 131956831207435)) (node (node (lf 12685025453) (lf 9445525674049088651272) (lf 12685025453) (lf 12685025453)) (lf 16443482325) (lf 70926889492573) (lf 1080973871932833816)))) (node (node (node (node (lf 122887) (lf 8265006121918684200988) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 846753699786244108) (lf 26941189316623) (lf 26941189316623)) (lf 1117015867253227672) (lf 9335178535360133824700)) (node (node (lf 10182981059645553180676) (lf 1135043461646352504) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 3825639449) (lf 990895278289027086) (lf 3825639449) (lf 3825639449)) (lf 53332689952801) (lf 3326229)) (node (node (lf 121506840682651) (lf 98416626106394) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341883) (lf 8781713116566119088160) (lf 8523341883) (lf 8523341883)) (lf 16846282987) (lf 3244381)) (node (node (lf 12148121769) (lf 135805658841168) (lf 12148121769) (lf 12148121769)) (lf 1925325) (lf 8389566549) (lf 131952670801960))) (node (node (node (lf 92919001391241) (lf 1080973873006575656) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369129474381430828) (lf 8117288045344570212364) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16846151899) (lf 9445881518900173848766)) (node (node (lf 3825410057) (lf 990890333439754248) (lf 3825410057) (lf 3825410057)) (node (lf 9150449853405299277976) (lf 8117288053041151606810) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 17248821409) (lf 3440943)) (node (node (lf 34636831121423) (lf 135800424103968) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862567473) (lf 8707863098672456384560) (lf 70922862567473) (lf 70922862567473)) (lf 9298240007368015970476) (lf 3260781)) (node (node (lf 15503581351) (lf 8781280757807751200776) (lf 15503581351) (lf 15503581351)) (lf 778319) (lf 2040055) (lf 1035930178541109306))) (node (node (node (lf 94568470151309) (lf 1080990365949673516) (lf 94568470151309) (lf 94568470151309)) (node (lf 8855301943827363070096) (lf 9445579719443640451084) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 123709890928797) (lf 141304224686273)) (node (node (lf 85232590957989897410068490) (lf 990890333708189708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738222026781) (lf 1062934181703188506) (lf 35738222026781) (lf 35738222026781)) (lf 843875) (lf 3309885)) (node (node (lf 8191210140627843104918) (lf 1062947930162167856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 9445732868219250393148) (lf 141300197630113) (lf 141300197630113)) (lf 9372026984762366017710) (lf 3449251)) (node (node (lf 12483674284) (lf 8781343808202534502408) (lf 12483674284) (lf 12483674284)) (lf 14430150867) (lf 16980599003) (lf 131956697333860))) (node (node (node (lf 96767761850508) (lf 1080990367291850816) (lf 96767761850508) (lf 96767761850508)) (node (lf 1515699) (lf 84667764260878) (lf 1515699) (lf 1515699)) (lf 69825364418591) (lf 3326217)) (node (node (lf 6241361947) (lf 12013142030) (lf 6241361947) (lf 6241361947)) (node (lf 95509714830349899516968988) (lf 8117414157129253093408) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8120999977) (lf 3293515)) (node (node (lf 106113677910173) (lf 1112519962461585468) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468229558850879494) (lf 8781713149551467921500) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 2023669) (lf 900803498022076440)) (node (node (lf 1417357) (lf 8707709954294892953608) (lf 1417357) (lf 1417357)) (lf 14967038163) (lf 68727329235005) (lf 8264852999531353325596))))))
set_option maxRecDepth 524288 in
private def p25371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31a61db83c3076a0efc55583c1155e32dc53f849518d232ee17d82c10a4232c265cc1ff177531a61ca8391066e066405b8c68996f046c22080eb18520b045588cb5867e0bea1c0c3b707860f04557838115620cfc11f8cb3843a31e21c0c3b7078601cc4e4801907822abc1df8aab076a18c4614848d074a10fc1fc8cb30ace13741c58380996723fc11882d7196307fc0f24c459892311260dc1ed072a0e4c60d8c1d1551306e1da83950726312460d8ab0995f14840f14cad8226045c53046c98dc61b22655c19703260ae41b14c1b8bf2306a649c085016e025a646c1c9005930f62e384cf0a15214e0e487508d6f0edc35b874187862a7235bc3c3077e0edc55583b70d6e0f0c556473190a6208a35bc74107860edc1c9839103da1cc419e8c3d026e2aa430081110a5e1cec39f87630e8e1adc36e872105fe115404a8176987b0cf40f683c107860edc1da8393072204245548aaf0c0214bc39d873f0ec61d1c36286dd0e420bec22982c1092a129c5588631091e0e94646473187860edc54546b38e621aca3a0c3c3077e0edc55584ad07820f0c1df83b7076a1d0461e8aab155e10d41d88c50987b0f0c1db839314422ab45458ab103de17e460a8c3c8e830f0c1db8aad07820f0c1df83b7076a0e4c0f68cab0a5e1ce439f87610e8e1a9c36e87410762240447f8aab155e2a2c21a8c49067a04dc0848be705f629fc160812301da11ac047860b19251d061c981ed195614bc3a0872d0d120f0c1db8a21187a2a2a655c5ef07860efc1db83a9155610d4654c3f108c9329e62a8704994b1cec3b1870498cf19ac6338562993f0ea464f469b8cf600d63b1869a806700d40008032994702dc0cc4ca185220d8264fc46507ee0fbc6494c9d8eb21a7264dc523074d326629285230b2d325e0bb8c958d4e1d8435a4c4d8c6231325fcc43517f1324e1d38c918a3e14742cb4c8f867a05ea646c23f191708740f34c89871e0dca643c2c103cd32162698597087e147c1d34c8385820792640c44101d530a625b8c288c6f18dc2474c7f8b06162c30f4c7d886a11ac23385ad0c3217840f34c7b8c62158a2d2c5a50c3d31e62908c7783fe078263ac73b0a5d31ce15c836098e312642294c6f856e0d8a636c39507221ce43a087610e5a1a9c34480d90006016a635c351033131a6043801101ba0b6c04b4c67843a0cdc11f4c65874a079a631c3e508a9318622080ee98bf07fc0ef4c5d8e8e1b7262dc6e30d1531661f88466987b0e5461e4be7872a0e445f34c5783fe019a35cc7470d7130961ca8391184931563b1871c98a714842b14c25984a1ce2628c521074d313e0ff81a4989b12cc2474c4b886a123a624c4350c6212bc2474c478a420782622c4b1076204a421a848f08ce11ac31a85ad0c31310e0888452986f003c61b4c41858230fe29081e6987b043402c4c3b888203a2429c85300ba1f2a61cc00f00ad30de1c98c1e986b17142e08488986704ac0cd4c3180ae1a043b086a701f62f9a617c00f006130b616680ea9857004c02a4c2781ea309c60446ad8e8e1ab2614c631091d309e3408c258ec21a9c5f34c2383fa06a2610c22d03c1307e60a8056983b18040f88119183714bc5c6805898333014391435186a20d7414c4c1784de003260acb8d0a5d304e0f78bb5801e07245da4c118bde14ba2aac66f0aaa19a2607c72d0d8d3036386872507a20e442284c0b8766019a604c04d0026041c02a4c078026016c5c6852c980b1cb43a04491875a019a246c49107421232601c3a3074a122a2a9c5530a9e0e9a5e6c5c1065e2f3231ec5c10c7930061c7837497ff0af40ed4bfd84d60acc13c4bfb8d1a1d8433c4bf9896211aa5fbc70107312fd61e88bf38d161b8c3864bf18eb219f25f7c68f17db1d8c39d476f8652196c1b342c784ca0b1a3b6c76f0ed92fae2df82bd0b9d2fa6217814701b12f9e04380d897cb2e7c39c4be397221a023b5c6f10eb21a42374c6e90dd61daa365c75f0d951b5e3b786d697c306ec2764bdf8b7e173a5e4c5bf17912f76066819497b70fac2cb4bbd8666158212ac2b7065209541b146b1829a09f45de86b097b3045c5194bd78b82176c31c4bcf8b862f3a5eac6e70ebb1d7c3ae453784d60abc13c41618a6e06aa0aec15d052205825e9c0ff14552f463b186b697972f2c06146a38ebe1a8a3a7c5bf0b520ad42e746778cee1d3c2be4bcf898e13b25e6c5e70c791b3633b86cd04f92f2e351875f0dcd2f262d285ce858b099416247158ede1c525e3c5db0c752f1628d81e08c4310ec074461d8c42160430e4b9d8b5a187a1b4c27d173a1b921b2c36905020d925e1c12900c119d633a8734978308641d98062977f09f435f8bbd8ebe1b3a5ddc3ad00c52ee610580628d831d343604bb784de02ac5c444ef837613ba5dac057176708f45d8c6830ec61b123a8c38b0ea12ebe0e4823c975b114c5d5c68717531d1c3904ba7840e14f25d2c2cb029e039a5d1c01f1743088c037476788820e9a02bc04d00ad1d4600c803080df013c037471787fa15f438b87670ea12e7e3b086ec973b1dbc3664b9b817605e25ccc01f00dd2e5e3408b958ec21a325c9c0c505312e463b086a6971f1aa43b1868e971b1d04396868897170f6c1fe4b898b8606ec14c4b87865e179c16b4b85875a0dca5c1c4f311110a7614e82db0691) (q (ReplayFast.packedGroup 6 0xe1426e8bdd019a012412a856098530f2c5a78c2784462e623bac76100b21a045c88b950eea2d2c603c1470e4e2fa6003806c8eeb173c3b084b1086a035402c87750d012f8628782230a952f1e2e7876100b21a045ca876313f2005c036806f043a088c5a78c3f171633a45684b8b826e03540a38b87169612c421a83cb091d2e0e0e881d90531235600b8681172a01ba3b1c741153a1d8c07880130ec2016c3408b91023e2b440438727169612c40098ad1010e03c402d868116422e443938b4b086a1dd65ca801f173201b409b821d04462d3c1e58637187e123c2f386c68ec708d43a085ce8ec32d340f481ef1642173c6108b4f07922a723afc051184d1d660268c068eaf004c6184755876e23523a9c3b719991d361db8cca8e6f07bc61b472d879630a231bc3cb0c6d1c9e0288be88587099416143fd8b7a0ff2315c5bd171517262db85c88b7316e431546298b7218a206fc05101bd035e02880d681bb014406e40db80a2036a389c4f11705036602880d880e3013c038427384c609ca035c04f00d501b6027806c853b0c5c14e4055809a015202cc04d00b1016e026805a8e1f0edc65b46eb8796312236dc6eb0db51a9637586a48df71d7c37d46738ebe19ca371c75f0e251b8637186e08d5f1b8c357469f8dc61a7a34bc6e30d2d1b4e3b186d2833b1d340ce46ff8e5a1dd236fc72d0dbd00263ac80088de31d6437846cf8ec21b3a338c7610ce11bf63b087268afb1d5c2be46fb8ea615f237cc7550af9144e39b851287bb1c3c1ee43998dfa0e6237bc6fb07311b4e37c83988da31bfc1cc46cf8dee0e6213ec6d304f91aee368827c8ce71b3c13e419d8d760672004c673001119c6338800897330f0c0278b988e8f170c5f047018b822f1a12ac65b04a913be2e184ee8c73170431c46418b82190231dc5c10c7518fe2e0863e812309bc048427984d609e2276c5c309d913a62e184e889d7170c27544058b8a1012346c20117891a2e4fc8019001e01344b9896f00aa1a2c34086e30ec21c0437a868d07322e640368429043a04dc5a581e1096a300c1ff839f0a4614941fc859706fa0e141fa83708e571d1c3954c31809a30c2678c1f503c133be4b781e9035206942d9827899db07d40d44ceb835206942d9853699d310ec6714ce787520fdc672c4db06ed338e25d8c58997710e465d4c59875231622e7cb210e6a29542e78a9c99c30e6c1d084668e931cb43a44cdf8752336e1f883768cfb18942a545cf8b9e19f461ec3a907e21a0e1c783708cfb19f425e83f1075203c466d467d809e27e400780550d061d8c33d868b0dc61bd400f867d071630f21adc35b0dd933762f081e48b9f2d342e78b210e6a337452a46ed804a1bb266ec3a901e212ec1f88cdb88ce10ec07d8ad0987b0df401783f9016e12ec1f8841c8b9f173c54a8c3d0e6a287a61eca9d11aa271c61e8cd780f2335a61ecc3d1539333e270837e987b23541c789c691ab013466745cf8b9e330a39dc07319a91bb601382988b9f173c5908385003e013c1e987050e061d8c3b0873b0d1a1bb45cc837f043a23545238129092207a41d484bb07e211bc615c3770bde2f0e267853291ab0e141e987050ec61a0c02c81e903c213842908b288a0b138428245cf8e6a173c33e8a548e6b0ea403b8bc28cfb19f41c789f88cfb0e1400f804f001e015434586810d061b8c3b087630dea1a3433d837d06fe2e640368c2f0642028c4b6897109c2336a2e7c385003e013c1e9870b0e061c1c39687610eb21cd434686ed0cfa2e64036837d06fe04dc19080a307f216f461585cf00f201dc4db88d507520e1425d83f109c2336c01980b706ee30f420f4cdb836a072c66cc27d0d9e1d7c35f82268b9f33542e7838f136d23661e584350962122a2e7c3f919aa0ea41c284bb07e2004446c802f016e066420f835b0b9e169c1bb4c2b870a0f4c38287630d0630aa669c3e519a5335e06681d50095333e0078cce8cff1b8c33f4ccf999e332a66ac3a91785334e1fc80b70839334608f8620999f1c1463a8054999b0e1c1e94ccb87120f4a664c21d03c1331e2ee8cc58b561862661c3a907e20dc2610c521184133063008452997f00646174cbd8b56187a65dc4370b2d32de1df83c116e11b5613e86eb0da9169633585a50cd91aa63b186a897a3148c0f3471d97a21c72650c67b18eb1d8c3414c6d8d061d8c33d8c4498d30d1c2fb87ca988b003c4294b8784da2e1a612c6010a5d306e00781c900ae2ec412142b98572328406942d784da0cb416b47218c021f2a36ec4a708a51b1e13682d68d6f1d8c2f78c748d4f1ae40bb4395867a08fa1c9c5250b2d0e061e183b7153a1adc1e183bf076e2aac556838102a229fc07e83b707860efc555815114fe04dc0f68393072a2aa430086a6872b0edc1e183bf15560f04557839502a229fc09b81ed07260ec40948bf90bde1a9e612852e872b054453f813703da0e4c5108c6d0a5e0e541c880590d121a0439687610d8e1a9c06d82c105c208fc34ec21d187d0e061e083c3076e2abc1df8aab0d6e0ed41c081131442311408b8aa887030f0c1db8aad03da0f0455783bf15561adc1da83930722306c5108c451552180429787390e761cf439f87610ec61d643a386a70dda1b1434e86dd0e42114c24a8cb7070231a44e48cbd066e32ea65ec0cd0331) (ReplayFast.packedGroup 6 0x188c3b080f10db51d860f484908db7046c0c58ad1010e1a2c39382c1169632c41d183a5091d19160fc805e8b9f0eb4030459d80d229542bec0770a5307e45dd451180d229540f48bba889703c402f431b80d229545a6816716921cec1d8812913f2173c11183e70d1e1a545f6844b0a1e14bc296859d0635112e0f4806687cf005c5d0406980d22a721a2c4e10a91061e2b3848d09ba05361fc8382811310a45fb4069878605345a48b4d030e022403483450361036e21680da80d32d340c38089029a2d2403481b087bb1b6c3b9408983de19145904069829a2d2408a8b4d08962c840f7868717521a24602814d169201a424a8089054714bc0c9c39708a502260348b4d029a30c45a4406988962c845a681ef0d0e2ea43428bf10d1230140a68b4900a6004c03485330a5e133c1cb845507ca300465b40698026112c5908b4d03de1a145f8868117222e543448c0f18b6061c0a68b49009a059c4b689710bee17cc2fe8b5103261d84288852907ba0a8c10e8c3f05821a2c568857d05aa0b4c3968b4b043e25bc4b983e7010a023c044806910021be626984db0b2d02264b689710012067404486f88e5b110439642a380e201bc11e823f003a006c18c82a306d20d2a2bec14d1692061c0c9844b16421a045ca8c5b187e0b4c07280e30e5a2d2c1f3c96f12da25c44b9800d002a1bb45cc808900da0a6c10f82210afa052436a43dd969a2c840f78cca81130f9c1fd808907b9332e0298cb793f201f400b8c1b03920cdc651802c8ec305345a48187169a17dc5a8819318b601345fb444b830e05342258b4c88fb18c4335444b809a2d24322844b0a1a08b467840c5818a2e0a225c689180a316c29785f716a22fdc0c9c42708521cb45a54187829a2d245a6804d169e143c0c381370ec2064c59081ef04460164038868f17da1b4c225852e832704543b0850f009a20bc23e8739032601623b0c50f009a1a0423ec47d19d62b4223ec1511995064e03c850f12de25cc0f481d50352133c29585f716a20d7c65b876104ad061e5a68b4f029a2d244b68971030e2c840f781930363045402c4193844607bc28786890d0211f46028c0f0e922e54297823d047e2f842a4806f00e217dc2f981b106320a8c2dc801b0ce61dc20c3cb4d169e05345a48193030e333408a882f00b201e40ea81e9035206942d98cef0a6e032c0c84ccd8a1e3332675c42d0d9d3336340804d096a332e5a584290d9d1a2e216818d810e03720c3cb4d169e03c40c6818703161a2c4178059196f143c0f481d50086095c0258015043a0e142708c7d86fe1524624c7490de51a2e5a68b4f0a1e05345a48689180a1a2c2978c318bee12fc5a8468b8d161a025e3c4bf0ae11a2e5a681e9031606340788b4f0a1e05345a4804d0d9e10a45a584b70d1615c40ea825e8327064c5a74b8b8c46151a3bac1d50085064e5a6814d16922e2c3ba8bc71872064c4fc4bc783d22f1c08a882e979b33245cc4bc780f207546758196971703c43ba882f00b201e44b7897303d207540d281a90b662ff40cc804306b70d3c1ad482f93f220ae00780548eeb007c287804d0d121a043a48b9f0d9e10a45a584e10a8e0e0c31183f90919053654e83c302991d8e21787568ec3029c065833104520a62374c01700d91ace0f78c388c8b07a4610419380f203340c945d1802e01ba0a6c14d15390c6e3a48c0f047e08f42a5831b054619142e8834b0c431ba430244e7873e079a0a6c76104aa05341a2c1370d020a7e5ca829e829b12ec3b083450299130e21b843909a6165a0a6cb4d0ec2173c0a68b4b09862d3c273843b15a2051c03680710002087402b8681187e2e4431044e78ec2095435987610b9e1d8c3448c0f09ce08fc19b8bdc89cf1a045c88b4d0ec2173c0a68b4b09862d3c10e8c3f0c422b4400984e68c430b045c5842f00da001c06f44e78b9e08745a68761029a2d2c2618b4f187e1484110821f0ec6188416a82d3010a022c04784e70d6f0ea41d344e78a421a246028681009a25bc4b6897112e60e6c23584670bde16b400f85330a5e165c338806d099e144426684e70292067414c829b0d751ace3b085cf046a1d8c02989f900fa065c19b8c1a898711f412a414d8ec205341a2c68f04fb31d412ac01300ad05365a687630ec2173c2618b4f0dd62d44238825502ce25b44b886b700de01c4000801d0036015c3448c0f047e0c641a2827d0d6603ec0a646b789622d343b187610b9e130c5a786eb043a14841d48c7c898710d4258850f0446130c247862317c21d143a58c750d2e196e02b800100dd130e1cd8c2917f21adc34742558ec201643408b9504aa04dc14fc01f00d9095625d877515a210ec3b18621053e2d342e7876100b21a243a48681172a2e7c5e3800b0116023c075825500b22d2c23e8b4f0d022e7c5ca801f17321014036821d0a42196c261856709ba0e0c23f8475105d130e2618bcc8cb720b423a882a8987196c5ee429f969a173c3b080590ec61a243a48681172a2e7c3428c9d178e1dd4568843b0c42002c042801304aa2d2c602804d12da25c41cd801f173201b4338821f0442052425d846b08ce17bc1f2853301320274261829f033a1aea23ec681172a1a243a4804d0a1e088c5f0807108fa1b3a12ac4b11852122c247862317c22d3c29083f9003e2e641be8383043a))) (q (ReplayFast.packedGroup 6 0x346c6c78dbf8d2e1c926dec1f9018136de06083ad06e20f9400c801100d22bf41c58d790cf619e462a8b9f1a3636da6ddc08712e136e64fc806915fa006400883851af219e45ca8b9f1b1e36de5a583cb1b5b333c5a74cc78a4a0e9a64fc7490d2932360fc808097cf005c5f343b58022005c6bc867b0cf21aa45ca8be686d730f41da80c1075a25bc4b98c8d15a2048c21d83a707e231641b8837708da12e41b58cc6991b27e40348afd1b5a2c8405d8011076a021c0348afd003203041d6896f12e60fc4646837106ee19ec33c83850d522e7c6ce8ccf16962d3c2568435193e0e9c2d585dd0a6a324430c83ff1a1536d609c86e89b5b03041d68dad15a236ce0918d869b5b27e454e8019078636b21dac0c1076a2b440918d050181361e0fc8066876b0ed46c34db1875a36be03a8bb8876b0ed400c8daf1b5a2c826d7c01900d22bf405d8011191a01a457e867b0cf21aa45ca8be7153936b60348afd0176004404380c104162a7409c806d0d1e1a4401a8bf1012e36ae0168271038a06926d4c4ad08c9368e287852c81a30eac1b9837109a2356c6d18d228193034406482989b4f31d460445119722144234fc69f0e49369625684669a37126c68d4da3888a0e9a6d0c67b18ea20aa6cfc42f0ebd367609d842f01b1366e0838d938a1e1d626c0c4b908c915ae083856b1af108361d5820c8183030454e4d11885a04e406c8179992a05e252ac6f906e525c621681391a0e0362060ca55002603024b6cc910ecd03060348afd14aa36045a48d8b15a2007c08780550d022e546c78b4b08820f0c0368137026a03a4042800b12da1a1464e80c112e20f9404c80b71b2525c652a80691b0204d457e8b49021e01543408b95003e362c5688d8f169611041e1806d026e03a404780eb018225bc4b9837505aa1be24b6c06913f22bf452a8d811692007c08780550d0a2fc41c58d78818329540348afd1b022d2408780c0905f1b5438c40c1870a007c1e1806915fa25b44b8838f13f23444417800f0d021a145ca8b9f17e201b41bf802f188a04f409f81b509c2030466c46c18d82089a6ccc13700d9365e6c781791b2b1ae43494d93808a01240ea807e9b1f0f1c6c74be782722f9c0364d91810e02626c7c14100d936361ff83e29b0336046614d8b803e0f0c09c80f51b1301b45cb80549b0f30f44fc420d89b208326c0cd8114a9361600b802e9b030e140348afd075236043408c089b070dfc3b5806c9b03007c1e1806915fa2e545cf806d06fe04e40a084e115a22d2c5a78d7f8a421d9a6bec4cf06ed35ee5f88d79817600ba6bbc1e103ca06dc19582329aeb12642274d7380e601826b8c3b3040e019a6b7c1470ead35b61e3814700e135ae25e846a9ad3138442f4d67878213841bd4d65819a1dd26b1c0fb00a9358604380fb0e4d135e0d281a909ae09e26afc37f1abb087426e85609ab7146428b8d229ab3045402a4d5787560e9a6aac3c70ba1354e0fd853c9aa30eac6a54d4f8826066a69fc3c71a7d353668a806e9a9713641b94d4986fe1dac5cc4d47840206a26a2cc39194230ba1b5c3ab09a213541b58cbb08da14d41d34d438886165a6a0cd41188915ae6508054841b1454106856a9a83328461c4d3f828e01b237dc4d919bd144e37d85128b5b08042d64d3d972e2e6269dc68f18ea016269cc2b10b6a09e2697c07704262eea034c069040234ba69bc00f18da016a69ac68100b534ce26c83769a630f2468a85d08c830cbc2f38640999f0f046674d2f8b5a01a2696c5150ad715ac29e43e787920f9a695c6ad073134a663680549a4f10bc5fb86af01b134960f485ad89b2146c2d681ad03520ac413c4d2387da0fd42cb4d21885a037268fcb950d1a347610e8b989a3710a42284b9381962e4a68ccc5b00a9345e16a81329a2b08743464d1386561b1a688c9f911aa20ba072c0e503c916b61d584d50a8216b41bb4d0f8dde31d402a4d0d8b5a186a3a0c54108c20dda034c74100d1342e318848880d301a454e4d0987321ab465bc08701fe036218dc299015702ac057800c80d30c6c0348a55196e05f4682c3ad18ad32de0348a55196e173a681cb9500d932de18d8cb71a0604dc0348a551a0a007c09b8d078d5a1a4c0364d0581e2046c3a28ad09a0710b42148ad102a22d2a680c3b118ad33fe2fb853299fb002c0224cfb83fe018a18dca9d00d229541d6831b19f303c462b431b80d229541d6831b18ad1d9e1e5876699ef01bc67ac695181e08f218dc06914aa0c6c4fc8cf380e632e2677c3e50d051d862fb852e863701a452a811b15a2021c65b842d0636005c3b0805d0a42332a666c1e1043a01bc34786a919061a2a665ccb103c20874160806f171e037265bc06914aa2d24618c3b1175f04a462b48018d1e1aa43a2c08701b10c6e18d8a9c8b3b033402545118e361142225c3e506e10c6e5a7806914aa167459085110e8a0c6c0ff844a8e8b088c0348a5500e627e41f38695181e2eba18dc31b00d2173c52a431b969a2d3c18d859d164214440348a5502362b4411187448ec301a452a876117751d16043842d009e143c3698bf70d9e1d1435787390a961a2c393852f0bb20c7c2fb8773858a0f742dc476180d207fc52a46db8da61a3a288cb4f0b3a2c84111831b169a143c0348a550a2201cc4fc83e70d1e1a5435487490a96) (q (ReplayFast.packedGroup 6 0x142411d8e308a13004c02d86890cea1422202c437086a32ec1468c17080a00f420e429187420e9421d8439015604ac094845d08b610dc21a826d1c0a2e1c36385990cd60a441498281046206642b68cbb04f2159c03e84c7080a391c20e4e4f8d5a1a1c02d43f39976182c1f9846880d7005c035445987e632ea055c459087610d40558e4d82ca0cb6198832d187d02ae05584589c9707d46104e498e0a1d4a420c3bd07a513fe42084fe9c8f01040d54e31945a28740438e309c8b0edc1e94e43874a0e84720c5c30b82157271fc017006138f608080589c77005c31e4e31949a38c45234e39851a38de0148c1688b3116471ac3f108d138ce0438e3181fa38b66b68665971e1c9a32ec55b0aa2199222cc19508b21974716841e9c5f2e6448348419082211428088969083140c27e88408d871bb402444ff907e221427f8888847708ec3618c0f172a1c2c5cc8753144138b621b84351c571014059c0b3015a0032714c50f07761b3a713c0171a061a02712c1ef0a5d388e09b848a9c4301cc0224e1f822a2f9c5d584509c3b10a41dc86d283370d7c066819a88df007c1bf419b80f2066a234c469073a11ba1dac0f30769386e07a81ef00b102be05780a700893866312848280cb04b41078064982b305402d4e17803e0df270ac44102a2122a709c68b013a0b9c22a4cb7885a32da708c51b03c9383e37087249c1b1abc3924bf397e60f52705c39f1ab30b340f24be780263562399c01906f91a9605d80f3010e026434c8b9517222f9a2a1c2cd01d90dae1d9836a8a7714ec1cf85428957030c25586a50e653826050816d0185177e2ee85df074d381e19186288c8f0ec409484668b330c94363434b8bc21b1c195868c86330c641a543498b32191c1a485c89c0b038416b4e038e0e0f4a31ec3bd07a6377403745db8bb618f2638c42918e11b6e0278147085e1b6c0364e0180ee019230cc43507960e9a261c4c313da0e14034861903ea27ec1db8e01136e12445dd807713c6271c6ec801f0e0604c45ca8b9f1b1e333c4fe8d7f140138063a987050e0631d45cf8c211402333c0008d588c3301a41db83850c3226dc0fc87350922278c078812313aa271c09c8087003e01b434786910d521bc42a680d9199e27f42138a011bff0f2c628461983ea01a41c286190df627fa30cc5270ea61c143818c75173e339c6f88c210c3228040788ccf000201526fecdd91bf71c1c5f88d789bf3003c6ac4b5787760f4a261c38500d22d5c2618df5165214840ff81e1043a2a546fbc74d185337745cc44c380d2291c6dd875503d203c426181151645130e4a8894d19ce1bec66f84c30c312d5e0348b57070a07e45dd8077184237d46638b0496af0e140348c2916ad0f3e24b83ce96af07d46108df514ba1d545ab811514b930a661480689beb00646f98cce98530e146638c288c330fc42368c59097218642928cdc985307d46108df1185237ce5cf87030e9930a600c83b706fe30a40788ce3199e2c126f8c1f5074a10ec21c81e103ca08ac3634c2989c230a26f7c5ef08c937b628685ef0a7d18ee36787390a5d12266018489066a18ea2bdc57b07f937ae08f8de98876119a5eac3a508cd0d265ea83489bcf12bc6854d79802235e26f2c00f1bc7043c02a40cf9baa0f42063c0cf018e0a62685c3cb1a15378668186789bbf0e645d4844e97b70024342451986be066a28bc5190a2e0fde1fb8bda84bf0d7c12f4ddd8d2e1c326edc13900d9376625283d09baf333c28786f69bab19fc3864dd396c22d8c5ad8b550c620f2c21a84889ba318c42464dcf803215ae007856a9b9b110c1f14dcb8de21c1a6e4cbf300a9371e2968dbd994a1d4a5c6c00f0a5a2e3402b4dbb801e1d4c6bdcbf300ad349e21686d299df021c6934cc7802200643a98d7b0e0d30a652e875514012e865ca86c2969f0f1c0a0807096932e545904afd801601221a2c44102c5030603a864480d30d140348afd01822d3c1d88b48969f030467c83449693042c5a44b4d838a096a5a5c43f198d134621f843d09a12c8600f83c300d91bde37886f688970e142254ad1844601c254ec3c9174125ce1d8812300c125be10381e08bcf088c5cc86910de2333a2a9c5f7094e115a2a6c0871b390cbe2f3832f0c750dae03a821300c50d161b58b490aa60e3c06083ad06e22e142d8806915fa2a7400f83c31b762b44677896f12e60fb41a28c9116950d1606083ad06e20fb454e83c312de25cc5a78dbd1642088c2a68b9901a21a545a687490a1e0d122a6ca9d169e03041d68dbd1642088c5c283c312de25cc1d083a3079a30a4347869518aa1d24270854d0a92188c1cb850f08aa2d342f784d105aa17b26dec0c100ea36f4031436986d20d226e2c5251a45370e0a0849b1b2d135628e8d2289a3134426a859693f318c4249455393f201a457e8553169e36de00c80110716370a2a9c0c106d627e46db8a9d0aa60eb41b883e500d22bf45a48019078636ec5688dc516971d9c6e08b4a9b8b03041d68371170a25bc4b98dad8992147c691455380d22bf45a48019078636ec56880bb002203041d683851af219e45ca8b9f1b1e1ba41be8b4b026e0fe4220848b09260e9c6d68b4901820eb428a85530c622d345a8861d0bee105c3fd4dc39af236e633c8b9f199d36de4fc836b16922a746dc8db69b83) (ReplayFast.packedGroup 6 0x2d7c62a8b95173e04f41d68e6906e60f942d8845708a217f42f9842b07da25b42378e1716ca139438b434394be0e3c5014339954e030408d8b0714be280c1b58b2b02462d641e1801f00d23adc3818b95153a2e645b2821d0a2a25ba060c069018234045ac40c194be280c5538ee1160e12941de833916be0f543818b9514be280c0608b2b154e0ef41a18ba316c90d0e52f8a031ae22a9c1de85210b9e01d42bc83870796357a19cc3bd02820a7e75b83bd053d006e58384a502823bcc2238471098210a41de804f14be280c4c089850f9e0f4403a87050e0638745958365172a1bf443d806d00e2120c19c83430446175c00d87711c0d3bce1de838507a20a7e14f8702879f0ee41e74edf802e363a71dc6770eca18122a6c0f30a99371610c854094bf01a41c68a5f1c76371456c8ef3160e046c76f4ef39c76371456c806914be2a9c00b8ef50cf22fc45ca87071b1e0f446ec8b5f092a3bc45ac844118b138ee03483bd154d37166e28a5f1de61c1438186a9172a3bdc5ac8ef9160e01dc5538b2b01fe1a2c00b8e3b00de0f9c160805d043a32bc5b24ef99de61c0c5ca8db5154d3bde779870717e2297c77a8ef69b2303cc6c84ef7960e04a476f4ef5803235e2779c3d300d13bc6091811b16b212945834e779cee1d326e2ccb914bd352e1d68c5094bf297c595806907123bc252fcd4b16c63bbc52f4c9b874e326c6e24ef19c9637d45b24b4d843a2d32777c00f188a32847384eed88520efc3674eeb8716375a6a5ceeb071600641d5802b002200c40e484c31a953bae0348bf10e0e1d32774c43b023e338a773c49f07ad3b9621484549dc72f9c52f4e5b88a20ee45d48e5a9dbf3b7c5534d33875634ca6f4c3b11bd13b8603985ce9dbf2c1c71dcc570b9e07fc1cf81e100e601a410e8e3b14053b761f88e68890305041e3849b0852120276dc3bd1bb13b661e3806c9daf048c6054d97870e333a314c38b199d15960a08d9689d30f2c27443dd863e176416283dd0c51157e2b283a30abd27ee08a811313f53b56201848a9da717543024bcb81f603fc53641658162059218cc0a1054a2f2c18c4da181f62b6a2cdc12b1b410a862cd82a08c7f0ccc31f4ed1954e051c5af4e279c4e20aa751c3c91d452f6e5ed80569b43184423545b98bb216e2339c00f002e3684018401b8036007433942b5856a09e2767c3c31abd3a7e30a853e9763090c5d8805889033a7c2404ecd86160d92765c7531c461c0a764c071174208fa763cc751c913b1608780589d8709d40eb81a4985330a43a94ec18406391a75fc12300cd3af61de801703923a622a1c43b0a853aee3098596985b10ec0928c2c99eb0f9c1118cf48b332e542cc4e4f878e393a75ccc910c313ade25283d49d6b08540314eb3842a019a758c3891af12e6e0858b9a9d2f0cfc74b4dd580320e246ea874c9d473a8c037459d80f21672757c1e904a93ab616981de9d57007c6674ea9858232c2653cca708a504f600d813d00d93a9e1d88bb89bc337840174ea5802e35e2751c6950e92152a750c4c709d13a7e397869700d93a7674a87049d370ef400b83d31bab37540184e99871a0f4c6ea8c2e997f0e243a68dd5197d36e600c838b1b721d4274bc5fb05f53a5663a8be698670d546194e93824e083c02f4ccb83fe332a748c203024e017a626c3cb18993a3e6e5837c9d1b073c0d24bab97560162745c2170a3635625f9cbf317cd3a2624b83b907a93a1e300850f18293a161dd83d49d070b340f14e238786388a6afc01f172a2e7c6af806e9d030cf41214e7f885a03e406c4e7d875a1a0a73dc111093610a46604e79821a016a73bcca50a59388e5cf8b95003e385c03683f91c4539d600c837e9ce717bc2954e7183de015a737c00f021e34a268cc4531a321c92736c08f07c52f8e5f180548c57183c29d45c9814618aa150c2a10b9139ae045832d02c539a61d683709ccb004c7324de9824637a2733c29503b5399602a8e63876e1012701c017077a00bc5f88e029cc3044c0838b029cbf040422d4e5d802e0ef4067c0cf005d396e38483d097eb2fd402a4e59848e077a72bc3a906ed395609c80d69ca70f0c70b4e51877a0f42727c1470dd10dbe1d4836e9c8f0ec409680669c7316dc15680a10ce5197e37c83768aab1d544ff4419802e3784018423b810e004c72780dc830b30fc5c38562815707f40f040a987e202ac1ce845d18ae0612052c0a9014a00320c2ce3908ba19747238437087210ec21a839d06ee37c437c82970526390c32f807d02ca065a055c65d083202ac21c843b08d208ec0c28555187d391e06680aa9c7302ac0668e31851638e2702c3bd00dd301e117823105311976095861108d110660558419198502ae67380aa8b331c0c1e9445b97222e541e38c06880b31d438283d284772e1c2cc8668815702ac22d84050475142610081e4880b17142df841e8523007c31e423b88720a4461f823b045e10dc37c8c3d1c7108ee1488c3f015604ac22e8405047606ac116822f074a142465d827f03b51426116822f099a2ffc32e423b852230fc055812b08ba101411d81aa880b14dc13c82b50aa908ee0eb81c5074a10ec055812b02520a440f281e908b630fc118822d045e087422e80f1086a10142c984cd05321bb426e855b0aa21974006866b0b8e02b419b841d070a)))) (q (q (ReplayFast.packedGroup 6 0x10bc6958d609e8f08746b24f4583aa33b2619c4bb019a01e461940dd810e03727a1c1cd0452095a7a0c50f0a553cfe08980689bc3005c6f04f3d826e3c0a79dc4bb1e1d3ce6135826d06213cde1cb844e9e6b07d40f24f318a1e3cc2799c40302a61232798c5f902263052797c4cf18453cb6089805a9e5730e46508d849e5316fc2e0866c9e4f0ef460e4f25888a03ba791c1511e051b6e08c86da9a0704dc6814f21821e1b762fb86dc8727079c5e883929e3f0eec60e4f1d873e266278dc4330e89312e2588c4a9e3312fc3354d21823e348278bc359023a06520cec1b303393c5608a85f718292f6e1df8bda9b3b07246dc4be381ea2f8c6ce4dd189663742789c43b01dd367607a8d9c97672ecc7384f1185c208fa787c12b08d13c3629281e0855f0abc14c43d789520f5a785c26d187d3c2673180569e0f1c14722403f807e1092754cea90d153c164cc80689e072664166811d074a03aa60ccc190a6531ae25f8c6a9e0317142e0848c9def07b477b4eff89c2141a77ec1e90a5d3bee19383629df316fc2114ef78c0214ca779c33705f53bc619f8b1081ef04ec07b4c978276325c2a640f781ee05da754c50d1d51037616080dc9dc7143c1e086ce9da3143c1e086d29d7f07b4300863a9d7308742af460b8c163ae2740c1ed1d013a7e1ff8d0a9ceb014473a4e9383da1804743c50f0a5d3a0e0f68e81072a071410e86350a5a133c73cc1ff035118d62868c76854707b43008111054517b631a85ec9ceb10b47144cef80a233ba735c08b001938f613581aa89e31f8c27887e09c3f075c0e78298814f029c14c439583da0e5270ec4e1110d30960f68c248e8b03cc3a24df5885a37d231dc50f0c751b8637087429aa7354c2994e178762381e0918c569beb03e42284da987623afa6c6c1fd00d11c6e776871b1cf535ee25683b1086a04b42334d6f811603ba6b2c2cd03fa077a6afc051085e34ac2a64d539aa6090a6acc2030242382c0334d5397da1b126a1c1231a4310ec0754d13897211625edc05117b51c76088849b1cf61c74647461388b2119c3098cba88b311ac22c84689a2303ec0838115157d33ae13581ac95ff04540898afe983b35ec1e944858a36354a20fc485090e107a58ec49709462c725fec10f1a352fe64eb854d140d2f6e21786ce977b10b42148adc974b09bc13680ec96fb127c2548b7c97471434367404383ae010a5c9c5b317f911162228d4296cb079468981e0869706b41a5854096c731d43828e8881631714058829896bf0ebc30a812b17f119f607d80d6878b0f1433e4b599dda1c0a062c07901891b6e0f88e8686930f1c36d42a7854e0d224b8c0f912e103961d280e496a303e46884b2b80a233aa32dc3bd0cb50c660b58318960f39ac0ae4ad9885e35ba11dc0fb04752a9e1c68df494bf013460e4a03801e39e2352c0110d4926a60f88e3c815312f4054419d84ce06724d2c0771d2511be1e1846e8b730c7c2dc499983fa356232ec4bd0cb901961d8806486970c141a54987887a3632396c1510e591a2e07f868a8a13146c2844985875a0dda4c1c523099925f62cb8277035925861d78e9e925b01e46b248c38932386243dc22d1d05099613482651a411ea65de855c869f053c1a78196801300244cc409d80260152004c00911d202744d280130f522514461870518ea21ea461c09d134a210461e838d118521ee02a80f101f633a449647a9801223a4009804f04d2099c6048681003e19c2131c4350962119a04ec87b001223a43d4826904ca098c4b0870500262f9c08a86810d0a2e4464e868b013a24b41f28d33135207c44be8d59073e0dc41c2884092c3002474a88e890f70024474877184fa392234cc5ef0a650ca663a832888970e1466142fd83de0952004c77112c21ea41348999077a00240008011118612445dd80f100e6251461e89a512e224b4090897d1cfa0e3c1f28b851aa2133c4d481ed05f900264cc83bd04d2099443d80f1003e00244d28123025224b44a281391a0e035a004c01f10f603c44cc83bd0f52013c22580091185112e5dd83ad04d2099c1318073128a19c434c8703013a112c6ec4981873e31da3b8c771002236c446147718f521dc400b89808ee31ea43b88981918625be03a8bba8ee3013c43d800984d2099c33880090d321aac3b8487b8f5212423b8c26501e221ec4a2812902361dc243dc26904c61f5605d80968f5307fc3d442fd8c02099413182fd0f771b7c62e87230e7e11541cb85308f5323a40f48013003e013c134826717b51dc6496868b13491c5e1db83891ce917f621a8da88be704745d240c58be6011406280468be7009c0128b931706012a2ebc1510bad179e0fb82c90456077a2ebc441023a03a2245c4291c3d0d0e62d8be68037006c5a84339803e179a0a6c4dd029a122a00dc387154e006c194c70510810306346821d1851006e52f8a03003630f45ac401b98ea3b8c1a18b510bae030400d8ad914be280c4c38983154e0ce409b81391da22c1c25a80cd0332012c02282b706b61bb4595832706520c943d487d50f76088c1ee433981820ce22ebc0c100362b6452f8a0300e62c1c0348aa702720ce61de801f0b3201b200dc01b01830e1c034401b8686030408d8b07154e01a477883bd02462d6419c8b6301e2261c4c18981130a376400d87050e06) (q (ReplayFast.packedGroup 6 0x4ec3f7426182ea09cc1308e6900fd09ce13d809907ca09cc25c895a84e724cc13980f101f20a7448a427392ba09cc49942a1802a003214ec289051a09b4137816301cd09ee259809884c300ec60b4175813212e4259809912ba256c499810b02ea02ec459826107ca09ce60b80151b8223ea130c16d05120a34136826f071e0dc40b1839d01dd05d6499810b092a305c00a856511f505b64ae893305120a34135891502be04ec3cb409992660a2413f828d04d60b7417288d301320d840ba84a512b6041c60480130d0a32741308787024a2454043809702da2132130c93305ca234c144827f01320d8416e817506ce12944ad8611093e257460486811722041c32182d91142164c145826104da09cc3c487c1024a168448a867d031a04dc21884330dd638ec4b184eb09ca1efa139c93305ba0b9404c8175094a256c144827f06ce0d84308864305b209cc3ad8765054209ec3f386630fc909ce49982e5051209fc04c836105ba05d41b384a512b6184424f864305b21b5c3b685b904e61da413d87e90ede1f9213dc5a11da509ce32186cb0eba0a84308827b05b209ca13dc7e90cb21f9a139c5d50b420b1413d827282eb0a2413f83670c860d8416c833711a624cc136826b0f7a1ecc0ba87db0baa168416180f106160a7429386030ed21d943ae86d70eda0b9c604812f0d0e035435c82c7063a05ea173c2c304d61ecc13687bd0c86049448a808700262f8c2dc87dd0cb20a843ec42c38f1e043c07a895b05de245214ec26d0fae0794290857282eb1844186895b021e1e3a04cc93305ca234c16e826d04d60b9c4a6845d0132256c252810f0f7a1ecc3c783170c0a1f6c18786210a6a0a7437286d702ea0b0a29ac58f0b0e09b432186170a6a0792310c9330132256c25282dd05ca234c087878f05ce253422e86050fb60c3c675460584d61ecc13687bd062e234c499895b021e1e3c2c3827f0c42181414e46218baa1b9436b82c702eb0354097409992660b7417288d305ce11744a6826d04d6111c04c87bd0f6605d42ea85a10c92188414e46498b0e09fc302c6430c922f7c3ec41758fb6184430a85790fad0266223894d04da09ac254816f02ea05cc4b38611062a0c4c09281e9122a01640098757010e1a0434284311722327433e8099012e0a742d186e70dc60fa222ec94d04da09ac3dc87ad0f8a12a4252849f12ce256c30887cb0baa168430287690eca1d743b682a10b721f243e686550f8d0b9e49982e511a60b74136826b021a207c3cc87b90f5a1f1417182e70952129424f80590f96259c4ad895d0d121834231845d180a257c7438dff12c51e6617288d312660b743cc816f18121a045a488fa8f3309b413587bd05b61eca172c2e5129a0a2413f836105ba24cc136826b0f32256c25287bd0f660b6c3e2479985ba0a2413f82e506c225344998109103e0a34136812310921ef43dc816f02b61e62424c2dd051209fc1728361129a24cc084881f02460a3413588490f661eb40b7884d82b61e5a424c2e305b607fc3d0481f84da09ac3c4878705b61e2a172c2dd05ca04b41d8806085cb256c16e893304de173c0068121002a245404388fb077a25c216ec93305ba0b9403f808111f60ef44ad810b182e005401d83ad06e20f946e0895d102a245440cc08712e12056220812117490bbe21d8ba485cb0b74760807e85bb24cc16e84a512b60b7e61e808085bb2534144827f06c209b413582dd10e221dc17282e3103e38a442742dd84da09ac16e886905de0bb440c8e2910990b7613582db05be0b7442488151c53017403f4005800a38a27cac4cf07ca0dd222bc11108ad39ce308806886df0ea41f885fd1ce60dba265c4cb09d53e4e5b6849b16e53c7e0078f1e9f2339d43814f8f89de3a840d44e778a1e39da7a5cda3180a3d2a7c6c3e51cd112261d184ad07fe12227c5c00f005e328412a4987811e261a6f7c3a919ce395c26784d30a5632ec6f74f89822a3dea739c4cf1ce512161d584848c5300643144d5f9abe28c27bcc13b0a9a10bc7bc4e65822a39925f9c4a517e53e1e0fb8f5a9b9f0e246e74f85885a03e436e4eeb80320f047754ead8bf23ab27c1c2cd0269115e30084568e5f1abc3974f8189520f527bec38f1ef93dfe7228dcb199d3df606480449dff0e1c77f4f7b870e39927bcc6a90e52120a7bbc39709052b4e07d8ad29ed704547b54f759282250c14c467d810e19f212dc25b04ae0d5c2b84ebb8c123aea5bec4a516f93dce2538b66907f222444384f9107d3dc608980fb13a93ab61a082fa83a706a40e6c1d3039a0a62115c22b1d592fa609c8be91cfd3dbe290861881db023c0764f6d801a06f414c4311859a0c424f1c1070226278a7b5c11316a9337666e8b648a7f07ec29f4f698bf631c27b3c13b14fd18ae108862a88db0e942364de1878e37827b2c1391cfd3d8e71f8b4d969a174212cc21d038a096270cc3c9085e051c70c4f61899e3d127afc141164105660ac86369d73137475c4f5d84d606922a1c1250a853d6e16681de855f09ac1574f59845a30fa7abc63118a53d5602b8c750e0a1a045ca83bd1e561ba40b68e5098a708b46294f53973e1a020b4c3bd0e0a1c0c3838c75172a2fc441586e902d236127a8c25706be15c27a7c26d03cd3d3608c810115b53d2e3858b569e932ea422a4d2b809a) (ReplayFast.packedGroup 6 0x9be4208703172a0ef413782a100dd195635480d88c93049c6b842a7888209b413782a68c0b0f2c63d42c38c2a3c3a146c515075e18620b8c2c30c360b944af8171077a013c01b860513460a34460864911ce2f9c3408b951c5d19261368073061638bc494868f085a1b4c2868cb08c430f9473e428d85160a340158e368c0b0a2c1468e370586186c172895f02e200dc39d88e71c5e004c3478c7500ae180e0f485a082e30874111817086170eb408d806085cb0a2c146826f001a09ec01442c38586241c18588a71aa20b94272c03d182d0c2e185831d118d0c2e1c688fb04de18140e482a11a890b9613584d903550b0e14e8906854f0544077427d843a3c2a073c27d0e0901c611a828b04fe09ac0f48602806f139401b826d00e2087407388c7044630fc47540e78c3600dc16188f9120e07bc153870518ea016470d80f101ce23d2153c2c311f21d3415388a6858701c410e861b006e09b4111817103de30fc7a789470a1a0e7c1d282e500ae386c00082c3125d0b961de868918ea3014382852f1d6e0f542f789a7092a32a20b8c26d187e26aa038c61b09ca00dc11a85a103d205c4473894100e2241a0b8c171185223e20b9c7050e0631d45ca865a82e300dc11a85a103d205c40388173046a16841ca81fd11f905ce6d386c480e30ef40b9865b00e21a2463a8c0f0e0a08fc0b783d482e71a3c34a8b9518ea303c3818059047e05cc1ea4171806e08d42d081e909ca0a2414688cd118e0ef41728ec900e20cf45ca88d70e063adc1ea88df02e20c2a172c8c702720b920b8c17102b5186e13685088c0b07a4163460383b606922eac063073e32c22dcc03903b51686145828904da15960ef81e50a4208ca29ac01109d707246ea44e5806e107e11a8289051609b420f85210466317a22ec23506dd10c65d08394883f09b4658436f810232e2170c2f105c221aa18ec219058d0bbe5ca82738e061d4a092c39708a900de01b827305de0492153c3b71d6e30f4481412584f6049418e82a7118d0c761b783bb06390dbe453826106cf003c1c68c1c863b0c34486426184d607a418681a5121a305c0e283bb002a3a62092c1251812098409c82dc84c3049400f8261063a0d9c00783891ea90d9e16188ac863b0494130801f05860dbc63a8c3d0e0a0c7449242c3877a039c07880590d0231d45ca870500da363c09b83671d6e0b0a130c1e904c238c220ac0290019103610e81de86df098410481e91232043402c436784da09bc789416d83ea077a092c12502da0b9e105826082db0d9c1de816d003e2e54136826f00da01bc09b821d18ca03ba0b6c2e7024a05b41b78367172a0ef413688ad002e01bc10e8131041e077a1b7c0e7124a24a42c7858704da09ac2e78491041e094c30f89190c02044440e881705b6208a1b3c16d0cf21c0c1b3831d117e005c75843679b62049218bc0751776173c107813082db0494173816d053e22b418ac389198d0a7e1d88dae824b0b9c46582e501ce03c414f812511ae2d2435a8c3d04fe0a34136826b00f6228c06980bb0efa05dc16d877a853f0ef414f88de85cf0ef418a836711be0b9c1de831686cf0a2414680d502b604e41de808706ce39fc35687091d6d0d9e079813901aa0d1445f80750f0a04c41078260868b0ed435283851f190c761de8eb6862f1c0c75b4315862a0ec45dc826d041639647ae431585120a3406a815b11ce04e418688eb16422e5418587031d090c361368f5886172e54381868f17da12a424f88f111c61bac475850f16ae0e141b742ef853a00da173cb9517222fa2172c13704da09bc46388cb028203bc22088e281cf0a24146826d04de039c1a28ba485bb2d2434042c784d613640d642c384da09bc4928c61134109ce1398037054f305c145828d1b6200a2139c03704f609ca14ec26d03f6384213dc1f504c109ce458838d119a22c447c800f04e6071474d42739eba07a4793426183aa3d7210dc6010fa505d61c6809681330e34451409780262fd201bc933012e00dc4698c090d022e544ae89331ebe23ea01bc933012e257401b8099092a0a24146826d04de23ec0b18141003e2c843478c550d5205d42a68565122a02540778d43084e11444ad417584da09bc07880f301ce24520b6c12305dd057e1db8389003237f204bc387076e025c4ad893311f63764386826d04de1a5c3578be91642245409b8c60812f12b404c403784c205d44b3828904fe0d9c04c893304da09ac01b87ab0f5a1ebc18b8341082e103420a894d0ef61ec43da816d02d60a9c2608797083e1eda01bc03711660a2413f817506ce026424a89330b1e161c136826b0106057c2568273102a025c18a8f390436185a04bc05d012d09ce4ad89670b1e161c135894d0c360d042fd8872812f256c48a842d01e224cc136826b0262004405d80870626025c2f78c9d0e3e114a0afc083116624cc144827f051a09ac4ae84c104f6048c069891502be02ec139427b92ba24cc144828d04d60bbc48a815f027603cc3fe4261806e0e34459416d895a05c40b6403784d60e3c01b83870f5d05c609282ee806f0e3c0ba828904fe0d9c499826b00fe00dc1c3886e806f259c135826f001a23ec01b8171070e1fd20b8c26f001a0ef400a8341129a05c40b5806d172a1c0c1c3826b1db6204c096895a82eb05d4130808084e7))) (q (q (ReplayFast.packedGroup 6 0x354400d8447168a187410d47fd959e27dc59a8a9b0ab22d041db80190712021c07f842d080e0044146807d00ba05f4734812707ca006c3fe83f91ca61bbc62a80350d52384a3fecacf1806182a37bc75514a5101e4fb840714a60eb41c2828d166a1bdc59e8aa7168e0e846a583cb16822a6c2ac8acf0f87046c62b43a1875a0a341d083a50f8634cc6b8821909b2049c2a085df1a191f0e1d283a1166a2a9c5a385790ea61c0c7678a9a8def101c52983ad051a259c4b584bb07e204a42348647130a33842ef84370df1101e1468b350eaa045407d8b3d1dd22b3a146cb35051a294c57d84071b9e27da203c7f5166a0a345298afb15360ef45f9428d851a15dc59a8afb0dee27dc1c78b8505f30be45a3428d966a101c2e78afb0f8625cc0968acf075a30f41f889f706ee05e45a086e3051a17f428f8cc48f872cd459e838715f6101c2e78bbb1d9a1f0c0af89f68f8712942e780f11cfa0e3c1f287cf0f86303420886970efe05ac5908a9a8feb30f459e46f79b6e2d1a203cb3515f6259c4b58a9b010201fc1de83ad187a39f459e83e507da0fd40858407003e37045a0896d10322b3a203c3ad071e0dcc5a38b350aee0be675083871c390bde1d1839f074a124c247840706e10bd60258047004e0322175c39d0736388a174c6f70e2d0b8e17482e305ee0bd440e42e985d2204417c886c85d30bac17488168fdf0b541c947e9803e363c5ca8703070a3b9a3f3cee71bba363a3eecbbb025202020bcc13b02f11e261d787888fb7004c6b147d383ea3d0a315c4a5163917661e48be0861701cc185431f863e1762262c56f0c550676262819c8f7314843dc47cd806e24ea3c3c1711325182e07f8ccc830f0f2c0c345558782375a067c0cf00d113ae04380ff1c59127e316855c819f033c2aa8a5b093e36c4593449f870e033c61e8b550aaa296c1d68e7d07da0fd41f2838f076e25ec4bc823507a61c1462a86a9093e2c0c08584a51a36114406b842d15ae25b43e68aa2893f25ec4bc80730f0e033471087d115ae012c0dc80250af232dc09b8c6a819f033c58189ff0aaa296c00884eb0afa2c9a067c9ff00320e241db8dfd0aaa296c1d6897b12f22d5406783f1092a127c25480d7003617f46db8b611ba60ffc30545558aaa3e245aa47cd86722d822aac7cd187a15523e6c7cd16061f4c07d8ad68fa703c46748f6a8f9b059c730464580ee046c3224773803e18c41e585630aba087426e8d48819f01a400c80ce88670f1c02786ce82f3153424f80f3017605e21ddc3c916561a046f18001000625c20b4c35f1e31035e0348ec702d22d4c06b8be714b105a661e816882470e3c6a840d7954207fc0b480d716b60ecc03180731602048c61e8b5282471f340b4836b164a01a41dd8eb70e062e5461340d780d21f341dd81690fa62c043ed8b530762018c033807501e2048c5928ad5010e04e4568868f0d2a2e5435487490e06035c3a28be11f0210cc18f87728fb71f4c58080690f9a0eec0b48eb70e062e545dd8075184e2c923e9c16900e62eea3e6caa100d22d743e4ccb318511db6382876d0e0505a655089fd0fa601a43e48a59001e0ef40b48ad5080a358a0b4c9fd0fa605a43e4807b02ce01a452c83bd12ea25dc06a83d3001e005c3818707172a2fc42e8806d185e00bc358c321055206bc05c86b08f931f344fe801700d20ef43e48b5b02d2084c03b87d3160235e41da8bf115aa1c1c6ec8ed716a51f360b4808100fa27f43e48b5b002e146c1038069077a35c4078811b02522b546668b528f9327f4034838d00d21f2452c89fd1542005c3e68b5d0fb332cc31e40cf802202ec06747cd954201a43e48a5902d227f400b87cd160201dc59282230fa618f23e6c9fd002e01a41dd87d31bf60f4a3e4c06913fa1f240f78b251c962a9c5ae47c993fa01a4007838d1e4e2a820b4c9fd02d20eb452c800f1542005c034839f071a01a4793863d03d233222ccc21d18ed05a64fe81690fa601a455083bd002e16646a6416980d21f2459289fd0f9a2d741dd87d316ae1c0c3838b9517e22ee452c800f1e3e07a45508e9b1bee05a47b181c5043a3d4458047d3871a01a23e6c7c91c962c923e4c9fd002213ac03440cf876e0e2406747c597de309a1a3c34700351f062878e248a630dcc26783710a620f9409247bf89a6348a3dec3c915a11a9e35386928f7307dc43d47b7871e01123dac1fd03c91ece08a8bad03611ec67558c490f5f138428783c10a911eb669e81b08f57143c1a44799866208ca122c245056e3bea3cbc10b1b8515660a38cb7171e2c82265c559037e132a392cbfd021e3704392800118b6378a3c7c20309211e263068d6a8f0f046c6b9477d899e26123bdc43507e236922b3c3cb0ace158431885788edf04d4640476d8d522e545f44769870a3b723b2c3cb1ead1d76160868a88fb12dc23e475b894a3adc3828c5517da0a8a3abc61d06ca1f2a38fc1ef1d8a1a243438c0517521d841cb8f208e1b003c02d470982423aca373c1391641064e02c86890d0e30145d481930a611b9652b80ff145d1b8e1d486188bb3176416246cb89b206a2352c1a90562387c3768e6a8cfb040c02a4663820207ac02d40ad87c202b4048465b802e3b6232ccdf30e2d09be1c38261861a09bc486827b114e098478f426f84de0874150c26d02d9) (ReplayFast.packedGroup 6 0x6920b9c95502e209b4286850f02e630fc4b1427b92aa371c0b8425192aa0e1c30d8250807b00e401e87d084a30264272888482e7255447d826d043a168465881e911a605cc3a9409984a2180c04c426f80ee2eea128c09903d209b4128409984f602620b0c8d51871026604c816111b622e4179826d04d607d4150829d1e6a09243c3850d100e069a128cf5d0492077a0b0c2f303f20bcc1368bbb049a077a04cc27b02c205c4179826f013209442678f4a84a338f41288cea813300dc2be809884f709ec179416182c2202417388c4901305844cd82f3101223ac1c6826090130584179899b0afa00da173c16113360bcc13782e711d5201e2678b8c8c3706842d0441f867e08fa186c6111b010bce0b0861b0ae509f61e1822319ed0586186841f100e05843b888fe82c30c344038235101209f42d0826b003e0f0c5cc8cf70d1e1a540e2816118ea2fb46078787047e07f40d5805900d2133c17985329013201c3a9826d0d3a05ca403c8db118e09f4614436791f6234c45983bd06cd0c36186826d12aa23ec34e8c2882c309ac0e28161034920161c78b848fd332941ea47cf804e011a236c46d12c11e666888799146603cc51f479982162f4a3bfcbcb15cd06f600681bd03bd1c4e0e781a88def0f1c69544f989f21c4a21dc43b08c91b5636a86f68e33045c034448f87360e7424742af864e06f415746e58e321b9408a8ad28dcb1c64372446d873e11b23b6c76d107e13dc281884289f313e427b8503100d13e640284f910491db641f889b09f62112389c827101213ec41946d58e261b5444342b38566034a38cc11301fa2f6237bc885112a13dc44b46d589fa226a215c00f1e55064e0f886010325039e0738e448823143c52f41b9837200320bac1b70f31025e03486f7012e2bbc0ba85cf02362b14043842b0daa035c66a8b2301e21db473483e508222a520bac6d501ae10ac4f6809715de291c0ba8b231dd22b1410d8a9482eb01a4523842b13da1b5406b8a95078e125c0ba46d588561b5459183f10752130c1b846d5885627b403486d50bd6291a36ac42b13da01a44a8894d075a1db41b8837307ea0fb45538b29079632122f5c1150ea910ae2158a470bd601a2288c3870ea6372c7294451819a0e3c025442b812e2bbc37b80cd071e012c5c281a1177510462168727092e144204bc09716460ea461e84c3012e2c8c61e89ed1dba291c6e78068812f01a404b8a94817b14842b34097870e007c08583bd094a1bdc4a7894b1db6025c3f387050e061c1c5238c55172a2e7c5f88b99164204f4729846f1af20c840da89ed071e1f3c73483e508a210ac1fe84110e321dfc05e86d48def01a43f488170e062e7c5ca87050d52315454a86f7164625444a683bd103a291c03983ad1cfa2bbc1f283ed07ea2fa40858ac51a36035c4b68b29103f007c6cb481d8dee2c8c74e88178ea601a240ac10b1b811fa63f4807c902717dc638481187da1fbc69147e98eda27b45c280690fd2136406747e987122e1426786f716461fa45948b571cee1c0c0f48e7509222b1408d8db715dd1fa63a98b851cd20eb44a8894d0fd2035c1e58811074e10f421f86f8902325444a68dac8fd31c1462a86f7164639a41f283ad092e10a467c84508edb0eb426146f78eda291c1d887e90dee130a3f4c76d1dba291a37bc6f701ae01a43b68a4700e62bbc3f48a948def1db452387f515de204437b8b2890231db452387fd87623dba37bcdb70ded1fd621a812919c51e361d88cda8edb30f4029807c8def30f44f645eb870e30f47328b228bc705046f0428d803e0e1c1468d968bab2e5c6c745b582821ef22cec22d195d13a60ff85d4899306dc11944c783fe2e1478686f886b733c40fa8f0d073e148c112c6f90cbe165c2da81ac83b330f459641d1977e0892022c0cd0b3a07640e8804502aa054c0588ef91705011606680791e0206641ad8044880f0e7c5ea41e38a36078a1d0c5eb16c90be61de876d1db50bde0a981551c3d0bae0078d0f08dd0ba628a83cb1aad02e629086e28127024c05c87f4851b372c42040b985d2294c049828d071e2a6c59a8be70d020e845a084b501720bac1b940b981722b3c14683a116820544049838f12ce25ac20382f909920bdc2f18d2285f3101c1b680b9159e0e845a08093166a0e3c3b3857705f1101e04983a116820a3425a82e914a62a6c59a8be70d020e3c1b882eb870e0baa1d0c2e914a62cd45b18be681732cd454d82e914a601341db8be70d022e545cc821d01710ba60498cf30519086e6b08b8f1c9d024e0498b3d080e330a05ccb91085a1a2c36782c10a1a079a049c40713ee00444b48965166a0edc1c4801904362d04214849705d2294c73483e51536013c72e8e51017e02e438287030e0e31545ca8b9f17e21144037865b0e2e38fc0498321035e0ca6338819d833a1aea174c115012d086e54d8b35076e086c4fb838905d2294c08a832910550ba620389f712ce25ac1d68e6907ea0fb44b68aa7168d05d608a817484371bdc5a0821b159e03fc2168051166a111c20389f712ce25ac1c4878d00fa0eb47348b8507ea0fb4174882509c22d1c1e58c9107420e9a174c96712d613742638d2305d210fc28684e9074d1bde56785591535086e56780ff166a101c4fb828d07122a6c2ac8b41096a1ff437b828d024e)) (q (ReplayFast.packedGroup 6 0xb1a1a5c20106951dce1e187728913163424446cd80263c52068c38f01a11a8600887d48b6f07c4798457b81e6325a156c1470a2d030e2db82ad01861a8438a857b0d990c3e187886e90e310b4771486f86120792436c70717e23a92435c13905dd1f6600f87d890d32fc4429484f946203fc530484d877e007c0a0806d1093365464748459c3e1b0a420c28304f23a323bfc77f100304d43c8476d979e1db23bfc80102121dfa41fc1bf179e157240ec1151a31170e2e1881c9067126468c482b9d2a1bba413c83d104b13ec42f441b8b7e106a40ec5bf0ed91c0600d81eb01250a063288bc905021c0240bc28f09da1ea2129c2e907560dca127c253049e012a0e0c1c109d920267348b8507ca133c60c845484fb07bc13e822300022eca2eac5d518111d861c782f4864f2fb462a84a30bee3cdc3b0424b878231f2053c2bb014d063e193824b031e31ca403c1fd1d85200657f877f022e28fa3f4c5e10c3d1dfe3bf81070216295a3bfcaff14751dc60128e6a8a7314e465e4363897e1d3a15bc2b7049e0d8a389c38f009110162028058837f15740df85628ccf0eac26c853c8c2b199c207866a8c2707ac067445983420782108c33d021a2ec20cac5c51df103ee25187e919fd029e0db80a6818b065407d8211018a041c28b80f108b113461f88f3a88b322bc45684d0842330f4062c0fb022a06544ec8adb071e004c06282111aa22b9a108cac91d8e39c2062c115032a03ec4ec81070a2e014c372838f124e24942f380c4832b08440ca810701f6145c08980f100d212ec491891f07520fc41f584d31cad0fae22c861307d63aea1dcc21d071b07f462342599ce22e5c54e4211822a36840cac19500a60ee43728259042232fc0e286ca84b303ec08a83b915923af45404195871a03ec1dc81150026014c3bf86e5020e145c078861506aa2a04793819503d209647258bc68c2b0ee407d811500262b240f78f2715010ee608380fb0a2e044c07883b91232246c268c3a919c60fc421b84390cbd0ee608380fb0a2e0fc479d86150bde03c46718439086e10d41c683a900260ee426881ef02e224ac32f44d181f6004c1c680f1020e145c67183f1087210dc1d4817309a2245c32f43b9983a0ee461b8aea89a312ec1aa819507e2338c21c8437075223dc32f4195877a005c7018841016e1c0c681819484b3005c31e82591d3511b630a846c85d3134417446d7864a0c9c61f46bd872e14aa352c4290bee35d232ac121041e12420edc28f0502076a033c3b100cd166e21a859a8c0731543698ded08a510ce2148432808b0e3c25a80448b73125c2148e5a8b4b07bc6d187390e862e5462d8a9d000239c22b2c483043a188c2b1454b870e3dfa177c2ef1641149628d83b3074d0cce3328e4e852306dc30181da83e71be44be40858562290c0f4808503e60a4458f833915210a465868c7915220874148431f9c9e051c2178800852b195434741f3870a25044a18491170a39a42698edd1a4604c429280ad85aa32c2042c2d90562290c0f481f30d7a1b5c7608b151ab2145c042831f05023b0c4f481c9015a0b04008868b06661aaa056c085046a1592042cd590a2e0a54147854b03ca077c0de83a30a1a0e7c1d28521043a02140338b1f1522056c0788e2d015a2c6c2498623003e3a8a2a5c2c11d822c546ac851709220c0c6278e8d0d1607144f486ab00220cce5f88750863f08d42d2831f05923dd44a08943059e2eec24886f90606023462785b900190c7e7608b151ab2145c16c8941128608d40f281df074614341cf83a50a42087418d8067163e03c40438a9104660f2471683331636124c056800d002a2a7434786950d521d24345831f0a9516960d685a503ca148458f8b0d152216a61118c288b4b0c0c24842b183d207bc0f582b11286033c4a082cf0b4a16a43898ec3035a09dc352851713320b346b285230636165c0478f248d4b03ec7bd8b0c8b530ac40f781e913d2003c6ce8c45163e19e42908b95179a2a422d2c1ef05622c342d485910b0a16922d4c1ef056207ac06782cf1282250c37c42cf8a4a0b3c3da45a58b4a3e2458a45a59282250c65d83ef07520dc42d2808f0a2e03ec7bd45a5870a0f8c00683f9002a0edc7478752856313640f481eb05620b1e745834a8563146c15883ab0a810ac628d8937046a337428d81e10a120cac16386cb035a0ac40db86a503b5145e2d485171572201c56081ef14561dc455e85a514f51dc62d485171572201c56081ef145607b455d87711222243c1c2877c900f16a40f4834a8f7f02045e0477d970a1efc73447718a4a0b3c658434b8a360eac28484d90695186e0e48cf48b5316a455e4603850208ca2d4c5a90ee228aa2d4ca7b070e16961de83d30e062e5428b8ab91732309c10e8c791585145e2d28a2b0a2e274461e8abf17ce31d438287531579169628b8db113a1145e55e8aa71c962b0a0e9c6011a31022e04581d286370cc418d40a78662029a0dcc1b900910ad62d482b489cb03840ae43679ae20ec426c8d330a2e11846e242f387ca1df2173c08716a10a7628783c917ed0a2e1f28c0084ff0e3c66b427b8c621692128c189110105ce172803d807a0a2c13f826b03b6313c4aa827f051600f40ed8f5d03d20d9a01ec95501320e1c60b8173099e00f471e417382e609ac128827b03d2) (ReplayFast.packedGroup 6 0x29f400c801100621c5c27a8032910f1d4c38587030e922e541a588f1075a23d401b81ff18ae2eec098836f11f223ec47b88fd0ae63e3c542884389c21ebc6b48887046e010442148fd900e0b3c1d68c5703fe148463c8c07196208bc18d8025014a02cc05a8303011a1be40d648fb900e0b3c1d68c5703fe0ce45cc821d18f207840ef89310a460b2418182250dda313c006808d1c3d23e65418339173232cc57648f58ea61c0c5ca870517da14d43c781ff177601cc4ea89dd13823a4c5cc88f39966277a478c7530e0a0edc3548ea907791e3e093878e8c17146c103860a8ccb007c33245d393b60dac575459f87f22362229ce4b156d09961db8dd90e0a1aa41328703173e2fb462a84a505e627344848a83154e1ccc38b842d077a37d426f84530ba6167c1ed851285e7129417948e79b5e283a471c427074d099613288f291af392c4e748b1879622c21e7cb59079d23564c08c568b77006400880bb0b763ac2469c315138d233e1d68d7e855f009415781a4919b14844cc469b862a27622ddc69b1b210bce2dd82f308ad1af62278dd88b77180435e85ba868f0ea421a8c5086830ec421a84ad1af617f46858cc485270d1c0498341012d056e14b829302b63c02145c4cf05151a7634e8b98919735fc06b48c58c8617e41b2861d1101230632a81210102173a45ccf5f1b7e39ea2ddc60118850dee2dd85bd06f521de1e58e4318691d9605d85e28863309c11184308ec33bd44e54347867a0d1a1dec0511a4d0c1e0f08307187d0cb61c78631189a123c21f843d14a902be057832d05eb387c17a40e787962d2a042c08501ce1d841de87651c960a3461e8f89162d1d9661e8765077b392c1de47659f122a323b0c8c501cd089e26e80bc830f04dc10e818681cf1d8411380e713c230f47c48af281cf039c3b0c085044e00dc4d988cf0eca149c43b8a1b00fe007c1c3875318520dfc381821d09ba2e5461f85210ace290469f851710220b4c22c87609023133460083f5102121de04283bc81cf0e1c15880e68f9318ac58c43bd877a29123b2c085148602140608a1a877b0a3450d42039a4639f2042c0850406089c1d88daf10ed080e0428c3d010a080c4b985170b9e03c411389c30ed20ef43b283d30e06148422d86e313cd1d9611389c3003e02143b489e105be27aa332c6651a7d02161018529010918862b6876484e73e445ab408584e61f24042427391a6188413988cc8c43235446588cc810b080c2948a8d11a62a1c31088d51182021445c4621950e080c46982731782188246ac2031781234e101852906dd080e1018075118b089c43bc9c3051a392c4f543f39a260fcc30383f708cd0b7e111863c84070b7c101444f9a3e1c0a101c44f118a2a1c57983b7003e233443b842d0a42080c24880f1010e332a462c44f010209cc3e488c1951a21dc1db8387040614841e987050d52320c3454273824609ca3eccb851cd20fb42d4c2cf0df109ce43b85a904e60edc216804f0ea62314614427395262a4443b8e7504e5094e1c78252889f113c543801f0a960e1c3ec8af8889f23042d688cb0f9202165468a89152202147248601075a31545f68c250a660e5c2678d7f130a2a3c1f28497089d232e31085a911960e1c1db83d30e0a1c0c5f68b951732309c10e8b1f0c6a3092465c01f119518865468a8915262a446de8e928b7318842dc48cb8a962c12460c0810a2e232c46088d3150e0e1c290801f18520bbc1bf821d028e13742b38af491a7230446988b98a2e1f242168a8911722a42469c8c10a2e2a3400f82ef070e30a41bf8147043a137405e8b128ee714542b487729197020446088cb119b2be41468a8691970edc28b80510b5210b4465828d15123afc54848cb885a2c1458f88b9820a07b445c48c58e0a087431a86d28b532a342d48b16918304c46b843a18742079206dcd0701b522e6300838f10112216214849708a51d36267878c8d7f083c72345eb8c6222e2285c0fd063d089e2f582271c96196400c854b046a29144a28cbf09ea00cc54942278bd6392c2f582350032152c4a28a931182133c019cdf705de0c8432c84e30032152c3a6870717e21c2c33a85bb0712221411381cb0d7e00cc71c850a918317ac00c854b152637dc10e8949006e26141f6835a917300645ca8b9f1c0a3ae438b48b18c6220fa2f5c535116228e445c8af70bd6003c49a83b7071200dc3a68dd51e121d5438181c503e22e7c04b8733059e308c1fc86f9018a10dc1f78e6c917f10d46f348b98df617aa459c4d90a7517ae2f588b180560dba2f5c8b10a6a17ac51c48b1947e2bcc1588dba915b046466045998a1a1662134c26704d219c2453c1bb179d228e0a383c70206362204fc42d0ebd026e04f800301351db600f83c312e2000c6c5437f876e0dfc3a945a78b4e0fd41ba44ff8eda13fa450c013018a016a44dc0f5112f34ec373413f878604f45908b99027e3362442c2ef0a2230a40518884912b0b340f3488586423362337c3590cdd21ee2f08cb090ef356428b441b8b8a106a1bfcdcb06fd21ce4ee8a0f13d20be44e6486f821203f428b471b809e1c6a042c1ed01090a1e143829306c11f562708b328b370a1473344e586561422244c437091112be0be84e486cf12bc2cd431d863a0d9a2dbc3b31b8901c60388172858f004c2db4217842e))))) (q (q (q (ReplayFast.packedGroup 6 0x66a1a5c6111c690a5614a8b2084f7021c13d43419dda1a04762432782560faa0a6c14d0ac10c8e77480c4824b18040928a5e861730f44df42f397da31543008c25022e0492018c0130061094e1db8389001e00c2109c11f1e4632aa077cf8301dd083e3408be6841b10b4643823a830f007c5ca8b9f00de061c59040fb89460f5438280fb1f2a0c9a0e8c5f707f21a9423f83e50c9e171c210403183de3072010c3870062385c010403b8d1a142407182d3001a009c1194031870e00ec1098031075a1c240e885ad156907461c38213075a1c242d6801f070e084c0e8830b010a0eb401d803104a61f9c10741d1870e084c0e88645010a00ec01882f313962ad41068db7156d0bce0e88387042619541d685ad003e0e1c10981d10c8a021401d8031141e094c0088d7910da02ec33c83d70bc62e041918b7a85d335c408d87be83a30e1c16f8212807700ec105896f03a2084c01d86450ea61c1c5f8808500621d820e8c03b041625bc109803b0c8a1d4c3818b9f1d5602140188e4b062a284201dc03b00622a6410983ad0e1200ec0e887530e16303c3828bed006202147418a9e807707443a98703173e2e540188527010a084c7af801f05de18f42888eab08de0eb409b821d07f21374384803b1676025c59b84410ace0f2c24986310a9e024c14988c480770dbc3a98703173e11bc00f863d043a021401b82130ea61c0c5cf8b950e16303c3828bed0a4e31dc01d850d03da3a0427a852c83a30a1c1094171843a2352018c1d105d233cc1c38085075a00c438482f30b5a05c4485838f1cfa0fd41f6832f970a326405686f885e70eb438485ad070e0edc25283d10e062e7c72983f9172a007c037821d1d5605c41d681ff18ae31e40f08f0d03be26b41d2852301c608941f683e285d30744174838700620eb4105826f070e1c241db8085094a0f443818b9f02be392c2d68a151d56273216fc28706dd07461d682df1b5e0b7c1c3803119e602141d687530e0a31545f682f302161c2404b8703173e2e543858749070e00dc29381ff177600ec2dc81d10ae62a947c7884280771dc40ff8bbb075a315c3848387076e3d7c00f806d00de144475580d703a204dc10e83f9088215cc4bf81e11e1a077c1d185231806089407182d3092616140068e1f065e210401d865709fd0b7e1d683b705be02141c3875300621c14381870918aa2fb45ca8b9f05e60ba411a8d870986234c0788e691ebe007c03685111d560f9406b813707f2154c220801b02be28041e589f8864715b42f542e986de0b7e1d683870f8600c2155c429092e329c744428782363412129cb7f067236dc4738b38841f35fc5bd41d19ab2232a0bcc601022e2212028c2d50d39008e16f8a148043084c1d882530042008c028808502f22ee403a8315138105e61298021004629f2028c73514f9008e011801f0042084c1d88051177201d4725854b13bd0146109801f0042094c01e891713a61cec04287e71596152c1078acc80430084011c315069500860bc82e900a2094c10983b1076e2ee403a88a9114a235c2878b570e161d2433a854b09c21ebc01180210a8e1e3419184cf03a214141558efe82f30ba41298213187a2712028c21307620a1c6d7821306960d0422e80f3010e014422383b7139a006475885bb02f2004433d8679006a1aa45cf82690d421ccc38b85a30b7a0f6c26f83e90e221c5433b85c91e35117607980870dce0ed43328691172a284c3788703103e394c1eb8a1507f222fc50b43418df6084a143c213187a094c143834b04260ec41db878d13e6006475885bb02f236dc33c83e5167e2d0c5cf80e70e660fe41a0428784260d2c0b382868697084c1d88baf0109094e1098253187a1172143cec1076235c469984d904320c7422f84610e8216fc2e082870a761454334857685d3094c435808484f703f433242539862084e0188213010a09ec18b825315921d4c3818b950dce2a62129c27b042600dc042803104a6249c540801f0fce0ce4572820f15d1094e10982530ea61c0c5ca870b0e921c14354852704f60c5c01b808500621b9c2a68905156607fc1078bbb156e3e3c2b98842841f07fc1d688fd041d094e13d8213006e021401882e9124e2b9c540801f0fce0ce4572825315d10ba6109827b010a00c44358123156909ee109808500621d4c3818707172a2fc43b086e70d35084e679857d04250996073827a842700c41098ac90a6a2762109c031010e0eb43c782130a6a025c07e81ff1532199459b820f154e2cea109c3b713e20f4c3818b9513962e64613821d18f22842107c3cb0407314429083a0806300c41098085062e080c1db8dd90e062e7c0af89c11852207c47942038062084c1db80851bb21c143548c55094a0c5c1d68203046a0be407c8df507ca39a413282e9098609cc107815f0d16273c160859c85d302140af8872842715f4018420380620edc1018d2f010a37643818b9f02be34bc04282130a4e05c41b583b3138222bc00f87e7103e174c4ef82e91a59080e018821307660edc028842d1a5e2eec248808501e212946ec87050d52180c126868b0582078a018c887007a0d2c4788917075a1d4c3818b9f006202140af89d314fa007c3f3881f0c7a11bc5658acd043a137407385670a3a080a018c7530e0e2fc43818b9f122607fc5dd807313a6) (q (ReplayFast.packedGroup 6 0x3ba44f142278ea600043818b95173208743828c75018200141c6829b04a902f605e87528047008c4f940bd8e0a31d400080c1000a004c12a805503d200844fd40338ea600043818b95173208743828c75017a0012000c0c1000a00cc11a8173044e0aac45589cf16ae1c2c3a487af0002152c10e801506b6003404780c48557392c01942278182089c37d89cc854712e41a542279e0e31d40608227139500ce73180328537349414d409d83e207bc04b40338066001412a80c1000a07bc4e24033800a0a8c04e8033000a0a8c69282548547030410b89cc8537184c4f9426984d20e24731426987120edc1e980051872003c00c8389009a0edc3818707172a2e7c1348bf117322c841bd8c2f005e08dc0d780a106420aa435d8aa70d81008600280130e0a1c0c63a8b9500aa00845cc428b83d6107a139c28d13e904fe553845281830014060813f020e09fc04241d1875235fa060c0c1027e00140628113020e025c04281d1000a04fc0608115187a2a62113cbe70009074679e82ee8183030400283b7070e00c20afc5f91969030e0f784048183048c0618005000230f414680c0800300141c3854b16ae00046e440c38246030c0af81799f120012061cc3d027e030c09180051ed60ee4614415f987a2dfa09fcf7b0009030e61e81230037006c00240c1822a2ad205ec5211d5e0782019c113019d008610e8f5b0189006e7c48ab4800b02f40198021000a006c18a89be803730f400d40bd803630f41f140378c0e3602019c01b000a00841c38033003e00dc3f38315187a26f201bc033070e006c21a83cb095a3b2a019ce4b003600840e88032803700dc11a80050036007c0108387017a152c1bf84e30c7a08741db8a6f1bb21c0c5ca82f9146e23a4476815f137e075409f81f51e8a3e1c14d81a509b609e201bc005070e00dc05e80210036007c2a58a770c7a08741db8a6f1bb21c145f68c5505f228dc2528a510546359452e4037817a006c00f8021006e030205ece4b0036007c01080c3000a0e1c0bc837f09ba18f410e87e7017a29aa0bcce4b000a0e1c00d83b71bb21c0c5cf846f09ba2e545cc821d003e008406187e702f202f45264179803600141c383b71bb21c0c5cf8b9517320874237870517da315400f84a505f2008406187e7044e29cc51a82a30a42266406b40c38036007c0028387004200dc3f38a6b0ee629c422783d6806f006c0028387076e1af200dc037003503062a58a6e806f0c54002401b804226bc0028167070e00dc01083b71192288c6ec87050e1631545f686a90e92006c514854b002a00340918a270f5e09cc10e8a191aca023c50f835b0eb6287200dc4a50182392c5138a1d05460c2a002c01b1c96001200dc021018605e400d8005010a14d47748a2d05de14440a3813707f22364526421f9c4619e442941798036030c0028085004230f477489b105de051c09b85110b3e26f2061c21f003600ce0108c3d135d006e01080c300360e2429a88d10cb200cc27a83e881f7085c2d6401b8556149c061801f000a008400d8a4b070e1d4c614837f0e0a087426e8c550a4202ac2b3809702f2293200dc2ab0a4e030c00f8005010a008400d88e111be26ec1c3875305de1444614837f019a0e3c38183f9043a13745ca85210ace29ac0a38a331022014426d84d308b2165c6918afd1b99006e15580c3070e0edc1e98703173e11bc26e8e5307f22e5438286a918aa007c31e821d0a4e001404280210a4230fc05581e10ace0b040f4868b079e03341c7828b145e01441ea80fb097e006a1eac38f1e9e10740ca83ed0df220421e7c9b702f226f2155c0c300420aac536812313750aae1c38005009e151401083b707a61c0c5ca8b9f1732394c237821d0b7a137434688e509be14840558567019e29cc08b83cf07f60aac2fa85ff0a25030e10f80211446030c0028021143a26bc3a987050d520a2c185ca1f0a420c2a145cbed05e60a2c77b430b8f6a26641ea4281914e070438940c38042289c061821f8042074629a8a1c81870084060cd51071e26ba002c00501820084514801f070e18f410e8cf1073e008447788e911d60d6c06183ed0d0626fa061c01f070e18f410e823519e20d6c019839f07da35f2060c021000a29440608a6f00420c2a060c021000a2944514801f070e030453b863d0442087c10e87530e062e7c72982ef0ae61c2c37f870507f2028c09b8c55070e021429a89bf071e03343fb81d114ea030c25a848d1806222414080ab1116180452e41d1892e074444184bf14f10c2e29a830a85a3047416880ea800b030404283eb00090f8e010854b154e007c4d7400587c600841db838709c211743a9850f000a152c382870b0e06005400f8bed0e922e7c46488c7144a151c6b384b10c460fe4246800d02a2054c2588def07de024222eca4f0672289a1f1c3e307d700842a58aa708b90f8e1468021076e289c1f58a230ea6143c0028705077a28945f68a191e463a4c50f40c180420f8c0608a2888bb005400f892d135d0f8e0428aa708ba0f8c06680790eea00542a5445d80420a344d743eb80420a3450e43e38042354426c83e3070a26bc19c89b487d3004474d43e3875632221edcc011306348a1eac75d143100163a98703173e1c2c3a48387076e1384287854b1ace151c23c800487a312fc28c419b897e) (ReplayFast.packedGroup 6 0x32ec3d28d8103da39ca198c05d008e0afc1f88330868306841bb4331808e07bc02e82bf1a8228344f284b9075209543448681180a2e445fc8c2b08750afe04182bf137228f4530838b09361f443eb841701761e0215fc1ef009a35044f28a0513920d04087849b0eda21342868f0513ad011e02e8c3d008e0f9403f83eb057e07bc3d281fd022a200215fca3d1442073e00f881482c7298436a804d09c20954205840f111e1a0444884731dc503be0f781ed11ba00840344047987a0e3c02e8c0106e20e6c1ce839f00fe0cc40028e4101de305c02381cf1ef903be03f800b004a058c15f80ef01d10fbe5e788a70f9d0fae5308b0902f22aa2198cc3d099e3a84387839f06620fbc21483eb14ce2c3c0f7810f09361ecc40586011b190fae28783eb03d207bc0f68a3d00d2382c6af43ef94c22c245b581ef1b350cc6198813487d7143c6d1873909c21ddc776413f83d207b409f849086830d044dc43e3973235741c142bf857e04bc3cc878487c315845b543d59dee3e54092405d8002017218cc02b05b207f47618359071a1fcc428822f06360c6441c43099aee313a13ec50f04460f242d2827d09ea15220c4c6890d0e30145d4853080bb01745978b6f16e606245b883091d82035c0f683d50e762aac30d8a0687ab2cbc06b81ed16160cf455583c904463b2409c81ff1b522b72184cb710a1e2cbc53181ef0612035c0898759099e337a184c309067718442684309965e298c0f781fd07aa1e920c4c05d165e06247608b6f01ae0ea45558309175e2c2a184c1ed075214840ff8c5719622eec6d484af07c22b720c4c05d16de2cbc53181ef187a0f8a054c0a918a1017602e833b03122dbc5b380d70822298c1d683090bba21ea0c4cb6f07d6062219dcb67165e2dbc19d83eb01ae18040f681ff10c50fae5b783ad16ce2cbc3c7870916162b745de8aab02721ef41f4c69705390cee5b7850f16ce298c0c48a5f01ad06265318b2f1556060e13e85a5038a3cba02ec05d16e22d9c5978b6f03062d9c4c7898d03122dbc19d80d687c73504503433b823207b45558a5f00b2143434486810d0e30145d48ef7024a133c1f2837506ee0e141cd8ece8313062453143098c3e2e746724189875a31fc2908cb103fe1fa42f085850449060e59783e30f1e298c0f7852103fa1ed44cc830915ba040c405405d96e22cbc5b783e901ae07b45b3860110c601740c181ff16de035c3008a63023220d40c587e483072cbc5b780d703da180443181ff165e2dbc06b860114c6060c03e87e48307180408c88351126059c01587e50312060c0be88810ff620ec19d80a1095501765b78b6701ae18045978b0b022220d40f68863026a01743f243e996de2d9c59783eb16de0f8e59783e307d10fae3c78a6303de14843da899905822b745de823a87d3298c0f7807f03fa1e921f1c36f131e263447e43e1827220e21ebc5210f690f5661e808287a70f246da4085810a2c2a149c365052621f21e7c6410c7e078a1dbc3b7017a0f3c28482010d1a0cac2648233034a351c14185b3060a09e2076c11d01d903ae08e80ea879f136424243b7840222ca1d9c68d07431394264415f89663a7a05ac08d018e02d207cc1ed02bd030e07c80c2854316341504037887200da1adc3a50741059628f8164857b0e3c2d3421183d60842150c5890fdd06e601381b8853b013c14e41db85420d6a0dbc1db0b36194415e8bff171206dc2af4389819a0e221d5c3b3174d0e2625a82f7033102d620080b484d3075c1348e1e819303242e686c2870f0334211436187c238aa1a5c3851aa10ab6156834b06c23dcc58542bf84a63d9c54540cb83ae09d41a980cb057d0dfe3cc812f0f210ab61568f9316210d86250849916110d2e254862b093a2c4a0d3c74f17d6069a19ac49909462cba198c999025d010e1b08c7300850c56656806886170be45db4165887e17b2058c0b102ca121c0df42e185c221d416d8878820b041403442f9866a0cc42b141059e9a041453040db94c2036c53142ef8c6212dc33642ad96fa1f22155c017078e38fc5fd806e853702ec00b8796851f2eec248811b01010a3609b8ca284e70e2c4dc42698dda023400640c38786007c06140038cca116c0018d34820b041451842619ed2383c74b425382820ab2113c0131e5905e600f85d4817b1bec05e415582aa18da09fc12700d1036e24c8a68818704e406d40c180022a5a05ec3ab0a2a136469982170a12080429e85410bc215a468640418aae0e841d3403f84e20bfa019c041007d00c603482931de22bc200dc001144100161478bcf0f51000600d8001003200141c4856b010a0c8c3aa401b800209a4002800102f2006c09f82531531006e0008269000a00040078389076e32fc3aa8c1d038a07a43658dcf018a0214774801a80030e1c0004023859e07ca010c2cf1a4500063a98031017a0ea400080050046098406087050e0631d45ca8b991642087409b80131812095402a81f519e202140f880c51e1a00842918cd1116a023c1124031818202f437d803300020a3450a40238046030c00080c1000a0edc01882728047030c05e8001003e030437d802281871d4c113800101820014382870318ea2e545cc821d018609543ed81e9013a3d6c4e940c380021c0c5ca8b99043a089c05e80c1000a0edc061838d1ee2))) (q (ReplayFast.packedGroup 6 0x11c0008cf3097e0eb44ac8173037a0fc409483f309a626120deca97165a156416f8ac682e32e540b8806e808f0004010805d008e2bc45248179152d011e01081bd012601740eb8a4913de003c03e8a97002e07040238b2c838312fc1e3835911462b1c08e81c1032d075e01081bd012601740ec8a49077e12fc0668a97003e04542ac80131b122b1c09b8f16838304dc08a8d88837b008402e8001037a025c524809d03822bc461e89ef14061a045ca8edf152d070652480971dd22b1c0d58a96837b00045248097165a0464300809d00b21a1c5d48ee507ca1a045cf8b950d1230142148049152e0f1c0dc89ef0cb611d40ddc38b0e6506e65e18c00836f1d2413e41a7834e30b20d5ce5f0d0226a20d3cb070a85010e36b8042834300045b440c9884a0324211416387d20f9a0a7c21d09d504fe1cf8d7681930f7c715408387d2309a025c1150105008e141823280430004010805d16ee008c0258b0d01920eb461e8b690936042c556884d019e1c2456f8559155903265868a0901922da476083f1097201a46f4833d15be02ec2bd40c9961a282400c80bb0f2e2ab2025c02319e601740108023141207fc24880f102362ab418f8ade808f12f40958359008e353c32e4023804201740118a65161a05e45564023804229945bb802316d20cec03481eb022634dc61e8a08804700845bb805d00462ab45328787132e15645f38adf0d020e3c06684bf0ee22e546138b9916ea08740258c3f070e0b4c059c5cd1089008e5328429009a282400783bf188a350433d81eb18ea1b4c067867d0a1a266456f40218046032409f802100ba1e3c1d681ff18ae03ac5dd885b023605f441c847508ee2164432836101662e1c0de841481d70eb40ff8c5703162eea064c021004603240758069029e29a44dc801111ba236c0f683a907e200dc72b865f099e10dc6c085ef0a6621a439e414f8046008406480eb00d207b402e8eef1dd2275c56c89c881d703ac19d8eef141903ae19d8a688193017401180210192053c03480eb0c0207240f68eef11b629a40b18a6700fa1e943f2879f18fe06840db874709e21f7a0b1c62917ca3a4a0a7c05d004600840648a0d00d228144dc8381023207b425f807d139201643eb801f0d121a043438c05172a2e7c5d48b2101df024423a838506f9032606481c900fa07f43d281ef14d228841ac827300221f1c11c82aa81d73bbc53040c99372281402681ef03621a045ca8eed0a1a02ac10e8b991391024608c83d4810704743c8404982320122025c38f0a420d8471580b3001a16441f681c106e210941cd85cd180e1582024cbab1159011e25e86110cdd00860118cf3004100e60a782cb01d500861c78023008e00841b9839f007207a40f781ed19d606a4534806903c207946bb80ef06b206b4266855b060a185201cc38f00420dcc1cf8023019a017461e804707ca012c0ca83ed07ea00e467581a910ba075c02484cd035a38ac7c78279070e0c640d340498122215201cc38f00420dcc1cf839b187a008c066805d008e0f94025819507da0fd402485930b161334715838703fa01a418a8c7f056a06ac0e28beb09de06ec0eb8039001a0c2c04186c518ea01641798a6081070e7c1cd824318ce0cdc170863317ba038c3634039873e0e6c066802500721bb417c8c6a80930e3c0108373073e0e6c01180cd00ba30f402383e5009606541f683f5009207f40348315070238ac1c382b5035607145f580c90106236a064c38f00920dcc1cf839b187a348c0648a61144210a4300804f0c76127c53340c9871e0dcc1cf839b187a020e1f280590d121a1c6078ba9047a049410e816307c101260e087470091008602383ed004207bc0414021804603342698c3d071e017402383e5009606541f683f5019216840108d2319320c540f28d17101500862d080208193008c06684d30502011c1b684cf187a0e3c02e83e5009606541f681a103fa01240138025019238ac21140c9987a0c5403483ed07ea09a469181b91932032414b83cc837330f41c78a6903722db214bc5cd0c5a301c2af4269987a0e3c46d8989037318040c4825481930e9c61e831500d20fd41c78d23019211142ef8601026620d2048c50109e620f43a3885e8097125425f8a6909162db2023cc01071e0dc41cf839b0046033461e805d09a60a04023804b083610741b081b9012207bc0f6808311b601a405587b5100e10041648f6c81230334212841d0836024415a826910ae0254425426980d2133c0d08e2b0b1a165429c80c90c02222c44e84fb108d03265308b6d155203242d2881716d502461b081fd10aa209c00680390f49012e1cf8495097e29a45b68ab103de10a456c87b315c618047824047819a1fdc02387f90836107427d87f1034238ac2ca8269102e35da023c4bf14d22db408a878103161faa011c02306de011a011c0471cfa0e3c5c2802317760fbc3f080910826068402540918fa213dc3f14023871e2e1473e83ed057e07a40f680690046170c7ae85a88047134c24881210072305c0068091052e008a15fc38f170a134c15f81ff107a2154281882510c2104c140433182821c7215fc38f170a0fb445381a110aa217c715837910b1020e46e88db03da16a4034404780ba011c04182bf07520cc446d8a6911ba26e40e4879f07e2339c1bb84d30682) (q (ReplayFast.packedGroup 6 0x48c61e8053004e02542b98315070201a40f5838f019a12fc0ca809900b21a243408687180a2e545c88ba9000602cc396832d026e0bdc06d806d002a1c4a06dcaa9196e29fa059cb6701222dba001c027012a15cc2388c3d00a6009c18a806903d601643438ba90d022e543448c05071e033425f8195013202cc0488aa900062e640648adb043a17343b880cf987e0b4c42240b388e230f40298027062a01a40f5838f019a12fc0ca8099155a000c5cc8adf043a30fc16980c90ee202ca065c0590d0e2ea43448c05024a041445640b18316288202bc1ef030e015a04ac579017a15da013c123004d00f625881511a420b4c1094027804e030c0008c3d004e265c058864316d200f40398e91019e18742fd833f0372220201ec02716d2299408a803d14ca2ab45f38681172a2e64613821d071a2dd201ec02716d202c432180cf0c3a17ec19f8182804f33cc61e80010196292406d80b1165a17dc54b8959071e033401e87b708a233f401380251c3e045404a80e90be60e245638b2f18e238346b040958bee190c30e809d0ff6218c0d8819f012a21d206dc0cb152e0f0c00f8b2d1492036c08a8be7002636243408137172a2e445cc821d03fa3c0c0ef875d158d036e05885f70c861874034809d0232062402c86890d0e30145d481050249032e00080b10c8606140c08185019602c40fe87e50bee29840f787a4819702c4321818501b6032c0c0c2cf030215fc30b418183fa168416786170b0a160c0f940db830a0334058802b0bee298455482fd0d121a043a4827d03022daa065c38f111603343fd81850196224c06d889f06c6103c43a80951119036e27b84fd0a06227444c88a7108d032e1c780b10c8606fc0f481ef100e168406d80cb057a2f7a0dfc1fd10c5032e0668495032a032c211889f08061934440834d10890616058864300d217e419f8184837301cc5dd8e911cfa11441fa83ed048a0adc1448325072506065c88b9514c22aa45cc8521043a225456d8d6116ce12d41838180836f301c1c641b1822a17dc0d886cd0d0e0e5c7a441858c3a0c540c1c1850fc906062f885f903de0bf406286890fd620b44058c0f0c96208411f824303020c0411082a91006206c0c182c4831728c413d8a62831320d40c58892830b094441a41838db21a8c704410587ca11340dc40b1800202c2074c353069a0a62058ccf3024603a40ec80e9016230f453040b181d202c40c28105036e060c0c44185830a06de61e8b68830b01a40828185031330f4554418583d606140788059030f06dc34441858446143c0f581130026089c407880b182a1a240ee8c0f1e22206a082cc3d16d503a605881d701d2024c5bb8b7914d22ac42878a5f010601a42168f2315c503a605881d701d22cc45248b33152e04147918ac702a710b41a1829c820b2ccc598841100d103a60c380f10162075c25a81531e460d640748a651442299c0c28a3081d303a45f38681172a04143448749180a1a0402687c10bde19ac31185d910e229fa074c013009a2dd45578ae103de016c1e1842d01d22e8c3404185885a020a0a9c0b100d20614034818701e2111c05881d7096a07ac0d881330d121a040a982a702a230145cf8b75133e2abc300801f07860e3c0c4839b091e385431783f9070613745e183da830f02c41068069030e14340df818503d606c43448153180a30945ba420d8162075c25a8f2306b22f7409b820d16622ccc54b8ac70a1e0f041198b20841b075c25a835917ba04dc79180b1041a29945108a6714620f0c3de850f04670ef4347420d83ae12d41ac8bdd026e3c8c5f38681172a2e4465b8ae10f7a29fa0c3c187037f02c4599806914921044598418780d202c40eb84b5030a07ac08c81b10d12054c36f8b7501d218040a88c8117ba0b04779418594ca2884533817f8f8a3a4a0a9c681172a1a246028e93020b309c55640e983621a045ca8aaf02a62b82058c0e903ae12d429081050c6202c40bf8b6914c22cb455483c3030e1a0417e417f8dd618640bf846308f904160748c3d16d902c629083cb0c621cb43028239037e08c408286eb117e04dc058878702e623fc46d81ef018a011a082c72d0c6212d45b48a61165a26245548105046607bc2478137008d05561e1818681d3075c29080e91e4608f40498b7714d22ac457181ef03621a045ca81539a3a0832074c521088e075c1e584b501d204cc3968e1514d22ac438083f9078606c400f8681172a2e7c1f140e9888e0c541c781d7079603a40c2821d02a629a455887010f59054e1e58185046208bc0348521096a18c40aa839d091e342c09b80b104d609b42c3858f11fe236c30f82e3008d02c60a984b510ee0f2c05883510b9a0bba0aac52111620dca074c4b5019a11040a8872d01d205545ee8c6f15f908f61ac8239061e11f211cc521096a21dc1e586310c0a0d642ae81bf17ba0bbc27681530b9a164c6034233896a21dc318826506ba3ccc14c41858a4206120ebc123004107061d98d46837b2a5c0a38ac6808f0b7402c4021808e0084061c0011661017609d854d192a2e6a023c047037a0084049805d00022a5c5788c3d09720fc44f78de9068a2b1a02ec001037a011c010805d15e22cb454b8141009e0efc24d842916421a3c3498c551da21cac73d848300d20f746ac80c3158d06f602e80210126) (ReplayFast.packedGroup 6 0x1074210839b0982198432b8c5289270ea461e84331dba0e0c1c28493010233ea249c4730d7e01a41f183c30dd21a445f88493068a1256285808489273a9428b447384da09f422c82d6886730f41a0834305ba00442258764870730f46d48c8d12e50dee466809c8553043475642678dba0e5c21c41b389e60e0a0cec6fd172a10cc286847281430f0c00f8d82805f06cc1e18b9f06f62e541338b99164200bc71f832101420aa40ce446180621182247c111003e370214ac4330529122e47180f2890f1cdc0b0421f8716087a23ac475198108ee5cc821d047512160ab8ed489072c845cc8d850d6238fa030c3b100c225cc031812d07c6057476680310f3511fe5d782be852b1ce421c40f3810e03cc09c829488fb04d41b2861d104511e62408dc319a63702239c3c70282126c2148565169d053600f83c3172a2e7c5908b99026e08740a64463867a180417d446180d218741b2844f0e61117e170854d0501117604380f31ca9116e027842d02723422020c0410041116604380f30cc90f8e1f083e288af09e403a82f688a70ec430c44518a1609ea227c5f90c020b8a226c5010a6503e618380f905c505461e1804f0d9e1434767403982a208d40b980388887000c135443f80060b5a21ec52102aa1a0211dcc4104750ac61588d408877003c35981c9194238fa21cc5f70a551096725836e800b20fc00285da88473b0403443918ebe0e446c4441f801e362a207c40f0501106e6c582908327064c7ca84568463142434682310029105e1a082bf00da0c3a20acd5904f5104e009805687c304e41f041c189b20702208cf5f05c1103e0098d8a881b3d4c6f141e583ca132c0ef440b9ab201a2201c3bd0d1e376a173c26d11820b9c13e432b846a0dac20140158a360804284868d1aee0cac00a440583da186a201cd2f04d506162e281848527059c14940ed888603b2200cbd70c72179423241a9835234e40d643fb85ae1bdc13e43f38db601a201cc4410072175a1f7c76b0792003c5a68db880af0c1c02b81a087d709ac02b831287d30b5c791827c87c7094c042405b83e2016a1f0c141050506f61118c27193e1eba000c00103790c5600083148063000401843df80022ef21eec0010fa90f6e000884e87af000438c43d580023cfa1e0c00117f10efe00089208767000448e4395800226721c9c001116d0e360008994871300045ba4387800222f21c0c00112450df6000899686f300044c54069800201a21b6c00111b50d9e0008a6686c700045324361800226321aec001161d0d66000899a86a700044c84351800224e21a6c00112790d0e00089b88683000451e433b800228c219cc00114d10cb6000899e864b00044c7431f800224fa18cc00112010c4e0008a08862300045b7430f80022c32185c00116650c1e0008b2c860b00044ab43018002254a17cc00112b10bde0008a6085df00044c442e380022db2170c00116cd0b760008a6285af000450342d380022dc2168c00114150b2e0008b6a859300045bc42c580022cba15fc00115e10af60008b10856f000458442a7800229fa14bc00115bd0a460008ae08513000448f428380022b72140c00115b509fe0008ae284fb00044eb427b80022b1a13cc001140909ce0008a0c84db00044f2426b800227ba134c001117509960008a4884c7000446e425f80022aba12ec001151509460008aaa849300045544245800223fa121c001139108fe0008aac847b0004558423980020ce44f7423385ae312a01dc5090d1a00ec118c30307420692117c56f04bd029e1af80a6844f1fa465840419d820ec40ff8c790a4236a4020422181ce1df2109c38f0ef908361c787d883e7047418841e384fe000a0eec625033d0766321819e83af0b3461f41bf8b5e1fa20afc43d02bd06e61d6878f01023ad20dbc3ad00470f2c3c781ff18a235fc1ad40158046135a005c00b002a366461d41b1993e01ba0cbc1eb1769029e12f83d11e5209740538196833f15cc01040db875e036a0cac12b04c5062e0f8822681b3021c0a380d90e5e386206dc60d0ade036a0c4c12b080d061e3208312824b183c09241858cbe1be4204837283071be40d44181812a187408b883482d31a3426c8201052206a2092c56f02d10416160840c81d308747c340db8a3614fa067c21d03b5023e0fd851b09b21a34333824919d9022e0818d1880730b4404786f90412110401c808b0bad01260f88048819737d434f8d90819307ec0f140b59d26088c3a186c9072902ae088849b015500ee6b8803b026102ae0a088490b6901ce216829c804f14cc29784cf072e318c1ba4003804e01cc0138003012a03341c784bf032a026429080ab100e0b3c2a8822f046206dc37683db063602d437c40b387520d9a058c23b012f0b041eb40038006009c039c1230ae5000e61e8003004e025405e80b30e5a00041c78097165a2cc40588ac70c0210b40648073177607a440440c9812e292404e80ca816733cc000809714922cb45988b2f0162027421480ca812304640f580590d121a1c6028ba9012102c60788ee1195901b60c382fc800700040918cf3004e15cc001838f019a025425f8195187a02645108a61062a01b4396832d146204dc2168087052901b6013809900d20e3c06684bf032a02c403680c880070004001406d8b9a1dc460380ce8007)))) (q (q (ReplayFast.packedGroup 6 0x306c0e484bf0d021a1419b8b9517e2196c146802c808f00c40058e4b00063ba4221843f04f214841e382fd0d0e2ea43408b9f172a1a246028115085207bc00f80471732087444a806901de0122056c00300a602b4170830706f60f1c17e81610d12087436f8521112a01a418a8c3f058203e2056c01305ae09e41398429022a17dc41940938716120a021c2d7008609ca018c031119e002c725800300620f2c25a844104ca06741a14051897e0f441a780c6808712642fb8429078e013c14a8f951bbd00c600580bd00620a1c1b1403180163ba40188e4b050e000c1e182dd04ca0d0c214801103920e2c4298419055619ec33c8521043a31545cf8895037601a418a84748063002c774828705ed002e07380bd00620c3c72582bf0016010a018c0310016039c05e805107960f0c0498297027203d43b683470159024e018800b1c96039c04981ef11363bbc13e409384f6107c13540318016039c72580bd00620c3c15f80439dde09b2018c00b01ce392c05e80430062030c73783128063039c021810f088e014422080531c9601fc05e809303de3b140238681026e2e546268b99043a075c034803106ca1874390409381ce010c087844707860144220800b00a6392c03f80bd04d637947138681026e2e546268b99012608742fb81d700621d5a021c0bd008602bc0d0404380860f0c028800b01ce07bc29086e304f21acc0b086890d02087436f8b9502b22c82057c1d100a1010e725805103a20c1a005c00b187a039c72580bd00860c3c15b82bf0a2e07bc081842d00b21a045ca823a8087002c61e8e4b01ce02f402880430eda0a5c13d871f03de09fc76284b30c6210f2021c1a1060e0a040d781ef112d002e057838f01ce392c00582bf017a0c3c466809100d1002e05780e7021e0f0c61e80531c9601fc0288179181223343408069026a2e5419e800b00861e2a0bcc0e71c9602bc087801f0786014422080bd079605cc06182f9034e004c604839f1b121a243408687026e301437f8b95175231345cc8095012608747678563094e17dc133862309fa193a057c05101ce014c725807f015d056609b81d7035502be61e82ef06f20adc220838f00a623340578107026a313404a879081cf392c0ac834106de0c7c02887cd075a039c109415982b2109400f83c3041e014446781590686392c132808102f2111c08580bb119a01a409a833d0f160ae43bc415982b20e3c0bc8293003e0f0c156822110320a22156c8190701088602883ad04410aa640c82968527007c1e18159041f05e440c833a82b30564467805082b30144220838f017a05e472583cb06c6098c1b6826500fe2334107848502b20bd2107c069067a180408880bd088e392c02884b308f90566220815882f3392c02883cb02f20adc15f8c3d095a10d4136819d8022087a0bcc293041e06741778178852701442908d7f0dc60eb417b420f80a20f2c61e82f706f20bbc1d68e7d119e0fb41fa82811922122a0d7c0f101ea0a041d4877a8327043c223805303e2180476280470d121a1c09b86df17521dbc16082fb02de064a0d5c069017a06840f8844100a61dbc62682e305820aa20d3c38f0ece0dc407384d4833b02e4028417982f20bdc140834504f105e605e805107960ea4256843507e217f461a817908a635ec4c280e70a3a33142d5815f0b2d05e61a1833b07160ed20a5cc3d062e0bda0a4ce4b058902fe1e381ab1c4e09f2056ce2704f1014602880ad02f209b4042821b0a2e02fc1ea8115034e0ada05fc051017a05e41878085078e02b413680170026014c03d80551b121a1c5d480bf056e10a440982bd029204d4034860100921e4c23b87950ca61dfa0a4c179010a0144056826d0436233428b40bf82f2021402880ad04da02f4187801300aa1a045ca8d55002e0f1c6c481490296086c28b8351069a15140d3806903e2330c1c28f8b0ce602fc0d782b119b105e602880ad02f20f8c0ce82d70506004c0838017072106761e381071812389c3408b91078105e602880ad017a05e416b83110026041c00b80bb0ad601541c286890d0a30145f8802d19860b84466806903e21804226417982f20142056c051017a02b4042830f033a0f8c28b876303de392c15f419d815a014461e82b7022a02f4187838f052502b661e838f00a202b41f1819d0506027c170419d80a60574097810707c61e1403f82ad09361c943ff83e509820dc42b6839b033a083a156cd9f050102b60288107071e02f4056817906220a4e5f386890d0e30145d488cd00d207c43008026815b014461e817905c101462498051015a02620e7c0ff066502b6015842481330d0416e829b05ed014624980bd00a20d0c136831305ae09e445c80691182156413e40518926107473e83e500a2026404285170ab20ada04cc09907be073c079828281330b8422c828080a336c473e83f507da0e3c028831f0f9a3244056877c80a30f9405e80510622073c0d0405187ea0fb41f28b85075a02f438484d300d20a4c321802101320ab42478325058a348c179868f00a10ab604c83ad170a134c1bc8c91088a0e9c2ab84c685270ab42608095052510761c78493017a007c20e834105ee042c16e8815090211e43cb83e507f2130405b864308421984010441d803e0b7424982f706820e3c24088150f2e0fe41f280b706e2) (q (ReplayFast.packedGroup 6 0xe41ea806903161a045cf8043187a015c1ae862904d9015e0c5868517e207c461e83f1075200146618377070a133c7528d9305a1010e017803900d2062c3428bf10d1230140f88009000a0b2c15b84131b46010c267837503ea06a201cc005001200e416582b70826015c6db827880af0b3c0fa8009056e30243408b9506f20bbc0ea81830822103c02ac3ed130d010e1c2838f1d4a09e201cc0050012014c61e83a907e201ec01c831f0f9a0d74136841719860ddc0fa8ce7070a134c65d8043061a15c201ccc3d000a30243408b9f00720b4466183851d5500e600b844b0ad500be002800907120c3c0d08c3d1b6e0c4a004c00500ae00e410e80090d1a0e22004c057000a00e4017801300aa0e2c002832d072a002410e843b0616076c67883d90a1a01c202ac01317ce015419182ca80e30f0c02786810d0a2e545cf86cf17e21ba40dd846f0ea20c8423d80a307fa06d40e5882e80af00bc02b8069022613841c582ea80af01c401c8223043a00bc31486ef18ea2f9c02b80c3034233c41f884bb031101c668a8039805e014401c4057805e2f9c00b801304b2062c12a805502e601a40f480c51dd2015c1aa83791eb607cc781822904ea0c6a01cc071000a00bc1c48c13061600e410d8d5505221a3c7748c7517ce0b2a01cc005065a00bc00982d307862e640b0868f03e231d4034805500720312038c0711a7a02f45f386fb059501c6017805187921744025c6910de218a2024c5810541010e1f78eaa806308145e2402f83c600bc05e82d11aa234cc1c283f104f220ac755402f809200bc28781e3006209e477483f10752010c13982c700d206541fd4043809200bc0f1803104f23ba413e83a907e2143c32e806903e2062c56c868905ae301460885fc8063004c0248545006200bc0f186db00d208241aa8115070e143c7c784e100960e140a9827d0072047402188311eb6093411a81730fa60142025c01f009e1554214842d07d1012600281e305a1011e28d8df119ba119201fc00305a100c600183eb05a1009608c81d280470d74749830e80171cfc0e28c5d007e313a002c0bd004a002c00283c3008a0c4c00b8031052e0d4c1c6804f010e00440118363018a0e2c02381a117ce389c33982eb0d0205140a181cb038e0ca2023c0b90009008e1d6800b0046001605e8025062200c414b800b000a0d8c10d802f83c60c4a002c031017a009414b80870622002c6798313005e1cd4002402f839e0682012c071006201240058025009601a40f888a1008e1a045c8802f172a1a2c29082c119162e62017c045005e09e2025c00b004a12d402480710126003c025842d0cfa1a04725838b0a420272025c025008e392c025402f8d0a2fc4340800f002e013c0628087071619c401782ea8127002c0388025008a011c0248279015210b40584071801600940228471008e01240188167077e0ecc140827d00262f9c3408685172a2fc4049404580060b940224025808e01240298031001601c4034813303e202b401288a10d022e440f8809705ae0b84300868b0582148472581e7058a087424340258dca01a405e80cd000601e41c7892d015e009430e844f101a093c7268190815b0124038806903e2011c029803102660a0c14083df0c0202b43d940af8336000a056c0690062011c1e3804903e2014c372800b03c609f405f816108ee08747258c3f00fa2e1c3ca4097843602a456c4071809200c400581e300e2002c024809703de02a410d8148815307bc7258442812f011c024803111422b6434082e11722025c3454071850609f403881ef1c9609ea038c8a10d022e541dc8d54808f02e41f8800b097630f40248031008e01a40f888a10d12301405480710752339c1bb84cf09a632ec34c8464808f00c40248c3d015201c41f883a9001613440958609008d02a61c3838104360c92038c07106c22b641444049809202a40db800a8097002c25a83cb00060c1c13c80110716087c42983a50cf2012c76740a98016012425a8e4b000600c419d8265068607241c585210dc60bdc216809d0cf2004471f409d87960544025c1550c620252024ce4b0092002c00283ad000600c405e81b900d2012c04e8643004231e40ff85570405027600181b900d2180404a861d004207fc0758863112607b419a404b80960a02002c3ad09760fc40948e5719c2101c23480a9012a0012025c2e10a1609e2024c00b1c9600c419d82dd00060d0c727868f0d52051c1b68263010e142c65b872700d20bdc07884d10c120ea41f8804799c610dc32f4031817a002c0188e4b0006011c1e584b50882012406183130026087a024c00b008e12d41e584410e5a00c4725804917ce1a0404a8521029901260058ee90062392c02383cb096a1cb42208e1507f20124183837b1a810126001844304f209cc0f782fd0786007c3448681180a2e7c71181b319fd011e018800b1c96000c77480bd008e06840618313022a07241c58672808f00c40058e4b1dd202f40238049009612fc1e1852100a6000c5f3868717521a045ca86890dbe301403e85d10dd2087409b889500d2027418a8c3f0c02297c29982c1072e133c17d8455066e0f940cc80b708560e141ba404b80a6000c03e8095004217dc3f2804b0c3901260188047001e005c029800b1c96000c03e8ee905c20c1c1bd80ad05fa) (ReplayFast.packedGroup 6 0x48c1e04029802600a40018d59006600c413e805707be058a018c033044610b402b84eb02c60b5a014c0050052085475a805f073e13a41818308805302040148d5907020a241064029802610b40418032802700cc0098121024e09ec15f842d010e3d943578028802700cc1e4804f1ae2030c2878031057e015c22182c5002e02241a48697002601ba018c0331ae2030c28783c908b61052014c029053a030a014c27b00520b14275821d006100ce00280490522010c01982d28087028c0028049052200241b3807500861914085835c808700140248291065a0d6418580a906ba010c1eb4075814601d40568005001214a41b34075814600140048367015a01dc03a835d05360b42056c527000a0124148832d06b200241b38447061602a41ae811b008607fc62b8069073e18040f68cb11aee20340df8c4e81530014024829100120d9c198840a81470014004836700920a44049838905a635c408d835d0536048c1684049800a0124169814f000a021c07f804905a61c9c35683c700120d9c216804f0c6a0e62024c005085a015c079835c8067001402b835d00da356403481110126180419683590a4e111c0ff80a3130e0124185833d03da118425980a9065a0d646bb839f1932018c2e58033010102a673c8c4f0b6614dc64c82270e610126002806d065a0d640548e79189e16cc02440a9800a01b41ac832d03fe08ac0518987088207340ab8d6f05aa0eb432f40a380da07fc6ac8005065a0d6405181a90b620122051c06d000a015c0498d5900d20c2c0f6835d067a07fc30080a3035209c42678c4f038a354a051c1ff1ab206a426783e500d2044430080a306160cf40f687bb05fd028e0ff8d59035216c4196835900930eb402a8c99009102766ac84e91cf2313c07085b3172614dc3f487830f9605ac3ce404989a6012204bc093012e01a405a817300da027416f8e6907ea01540fc80a90146087403840a99b6e0e1a051cc9903c102760b98db11cd2015417c83f5065d025e6ac806c812b004405d8dab0d41024e014806d012602546d88312812b0014014838900ae36dc187409380da07fc02b809301022eea049c05700520c3c061802d0d2a303c03681ff003e00141c483c905523564034803b867a00141c480c304460df47c7857309c2219c120887f0fc207140c782af0e2500a60368005005208645e08d710a3631dc28482310606091c627402980da015c00284471ae204c410c8bc10a3631dc284803b046208a412380e309ae003414280288077081c605836b007501ee1ae82d1068a0a42036c00900da007c02b8341000a0d9c1e488190676015409183630012098c0de826500e7033c038c01f079206c43d7406d8012015c1a0800506ce01ae6db834280af0014004805700d601b41b38071037a0992038c06d001201ac0028367009e01c419d842d1dd501c60048263000a0d9c02a838b019e1ec2036c57d008a01ac036804f037201a42028eeb085a0b7c13d406d800a0c2c1e18017039200443c7885300d219ec30081ed17da14bc2cc8cf680d712d4002800900d60d9c1ac832d071234bc6998d5109b235c45e08d5b08120eac2db817d091a194c04a406b801201ac1b186290dea1a5c698406b8792005c0b3847100d601b46978301060a18a41c580110dea19fc34b807101aa120a038c60b04f501b62be80c280d7012c1f34057808a0014004834305a2015c189832b069608e202bc045000a0b4400483430afa06f41354053802e088c751404983ea3cd416a822480873c0c6b282cd03fa26640ba80ed193209dc0d240398852230a017c08f02d1004e7a3827a8013004c00480050381004e0478009800a0024029802f088e04540098389061e0df41e48c090eda1a0414b8b95005a030c01c831305361744188821d00aa076a01cc02d018600141c78b9903aa08740fa8d6519da069409a8ea1056a13e2016c005184e0e22009c02f022a0014004803906ba302434486850d0e30145f88ba900860b44752801300d207c43008385004d004e002800906ba1db4148804305a20a6c169805518121a145f880bb0026005c01681c5065a0d6402481e9059e060a024c049000a07dc004835d18121a145f8804305a202ec0098017005a071414d82d300a601ec3438ba90d022e5402b82c91e420e5c366405786ae12cc12b87a10f4608740b7806a80930014004835d18121a145f8804305a202ec0098017005a07241854043800a00241ae876d052230243408b95065a0d641c7804317320874166804917a2348c2738370808700141c7800906ba30243438ba9002601a473d82d30326106a01cc02f00260fcc017803900ae2f9c3428bf10d022e5428783c900860eec036800900a601ec002801304fa07dc00b85d10176087401681c504b5010e0048be70d022e5462d83c9008601cc28b4057871e015c03881d50412002418f823502e604540098be70d0a201c0d28c9d0bce1b0c376827119260032038c057046a05cc2878115088e00140048053009e30241dd86890d023014038812f070207dc7a282cf1f1e133c2698f411a4613847718449105101c65ca806d81d22e6202bc01307e500e600280090026014c2b9841707e60024029850f077600e403f8005059a01b41ee81fd03ca1f82021c26d01d2174201cc06d04f500be01780050012))) (q (q (ReplayFast.packedGroup 6 0x5c00980231d8201a41d8802b005a11fa00fc029000a007c0158013095a008c10587351b52056c038821d18ee12240ed401f802612b4011820b0e6a36a40ad8173002612b401183b100563b741f88cdf070a00dc37c83ff003e00a428783c909c2333c05086f3026e1d245c5848c805b03f404380bb07a600b434780350d521a8416d845c805b04e435383d280470024132800900460d040158013187a01aa011c009000e0b7413181730056004c022834300a208740fa84ad02da07842f483a3073e148c1fb80231bd62e1c119402b800a00241b38007000a0b4c0098015800a1fd461e838300f5004e00280010596000400482f7002600041838001001214a46db845680270004183857d056d001e0168471000a0004004800700260b2c15b80151ab20a0422f83450d5a09e4349814b0b6a0c1a00ac0010026001c15b8141005200b40348109002a36c413c801101761d9476f83850d1e1a4c7348b8517da00d435c83e5099e05dc04d82f105da14ca00ac029000a000416584710a4e0c1c00a819e802f381c13d4013800e00b42388013002e00ac0408029000a149c0ec8060802f001c0168471002d004e003802d08e2004c00bcc3d070611ca009c011005a001c23880130ed21d92009c6bf00d20e0c24a8516800f00b400380130066005c0188029000a00e418587ab04f500e60168735002500ce39d873504d5004e01880010502021c217814700520014165850f005a001c18383c719de0a740fc80f10d5e380406f839f1905001e2388029000a149c11a80030026001c0cf4013846a00a42938471000a00c401981dd005208d42ec874b0d2e004a019c005046a00c4016803f0522142c2114031805a00c40194007805200140008006806711c401480050a4e00043228575004200cc7748306806700043228003005200140198007859609e428780068067046c680403188e200b43218029000a149c322819e805b00b4000800905ee3ba4004833b00620d0c00b8029000a1eac1b34031828e00a4002800906ce143c00082f7078e000c619806901fa33ba016c00900020bdc2388432802b16d4111801480530004004800501f606841b18389076200a418781ff1b520a5c018802d07a6030c6d78312806303ec00081a100120d8c0ff8da9052e021c1d88c5701e200a41878ec100d21a3c34a8691006a303c5f8801f012a0c4c14f803b018500a600480fb06c6000461881a0804712ec193401d80fe000c03e40158d261cac34a87490792189425081411eee0f12003c62500a5000600a8033001200041b1850f00da0b74003814701aa0f2422383db19dd0056004800100da0b74003814701aa0db401983c9000a111c1ed8cb70d5a1aa4349872900720ce400a81fb0ade393c1a18023068201e400e402381aa111c0b3815d025e200a00ec56f06be12fc11780a702661314092860f0346061a00ac00900260992003c0010012001c223806d003a0024000806d002a0d8c19d826306da00141e680d0803b02641a1401580660024000806d05ba001c1a0814108520a7434b8b20800f0004004833b00020024003836300da0b74214804f0066078c7758342800f023c00380050742080436540078d1a0004004806d05ba10a4131836d00660f2402783630a1e001c13286d1180a3594678806907460e7c1d286011e82133c64d8376800f0024000806d05ba10a401982350006058c1a14001800215f40038001088e005418b826d002e00cc00e80930a1e145c21683c9077a0a7434786af00de1a2c0fc8104800f00740198023000e024a011c015004609f46db8032804700540008447062d007600a83e307be00cc1e4801d0a2e32dc35686af0d26008c374826c80470004019836b053a0c3a00ec01507c60f7c0008033003a0a0c65b86ad0d5e1a4c1e982d706d60a74188401d802a000422383170536126c00a810b07c60f7c000823500660f2422383c104fa09a41c981f90d5a2e4406c8f7909221a4c35a86270262376c09e817b05b20b9c00e82a506d1005601180011b6200cc0498055002a0e1c0394015806636dc00a4023800236c46ac8069002a00cc01480230a1e1c6c6db82d68053000400281f9092203941e6852480470c4c14d8310802b0004019801500aa024c18f8072802b0004047830f010a00046d8826d085200cc0278eea8027088c1f387bd1ada09f40018252800f10b428783c908060a7400386af1ec9000600a8001002601a401983c90046030c15f850f0052116c13d40298052004c03480010046030c019850f057e1c6c162838f012d00a600980690002008c06186010066143c15f83c9000a111c040845b04f607fc2e78063027e0272011c0230e722e546138032804700cc0028e93004602ac04983108003004c0348033000600040148223002a0c4c02b83111c660a5c01881e9051d00c630d8032802b004c002801480530004001801300d2110c0618057058a0ba422840018006004c03480330792143c014844300ae045c00b82c50002046c01886010e723bf4147403180660f240b8402982fe00ca000c27b000233ba009c0290066004c11180311ab2010c28b809309d60212021cd59005200cc00982230c920a5c02b84eb062100c66ac80290126059c019801307c61ef434786a90052024c0b383e307be1d1414b82830536) (ReplayFast.packedGroup 6 0x1a42fc833f0e9a354a00dc0bd0026392c0168eef0015006600c8e4b0015006600c8015017a00e200cc643017a0004002800900810046000800500061f740334009800200147608ea7041601dc6d4802700350006017800b002200243c780008013006c0008003005a230400f8029002e0004004800d000600ac31081b88003000c0158e4b0016000c034802d0392000400d821106de0052000c021000200940048003005602f408d83ad003231440ff835a804b000c0158e4b1a0a00860058011805a000c01580bd00263bbc00a40098022002400d8001002e000c01580bd002600bc005852103fe32c4160849101e2049c03481ed04c10046008801f0012006c00080170932000c01580bd002617dc01040118012006c0008017093210a4001802b017a004c01680110236047400a8069001e0092008c0090036000400b84990852000c01580bd002617dc0168011006a207400a40358012006c3228003005602f40098009003617dc32184470f1e06040344009806e00d40b380030012230400f4009805a02ec0088037006a129c001802b017a004c7c280cb0e460f9460281b9130a00242678438806f00d42538003005602f400985f7005a0054087871f001e3464005842d0f72007a01ac02f000600ac05e8643088e18740b38013001602041b28c68805f000c725802a800f00740038001006900ae01b8007003a00ac00a802f1bf20054214804d1dc61a02017c02f002500de003802b002a003c00e80170002006c2068628805700cc00e400180560054000803700d23c8c00f81030006001c007803b1a52002a01dc003000e007c216804d03ee085c0098c211dd6007201bc0370026023c01b80130d1a087401580150006001c0cb800a806f00ac00a80010232000c003800f03e2180401b800b0012305201bc02b006e0052015c033036e0072010c42d000e0054007808a800300840008014804300ac010800b0076188400e403b8076004c00280210006001c059806903161a045cf8628807700ac005800501b60082015c02b0073004c01bc0031dde001a015c005086a00843c48b5f023e000c003801f00d2003c6368662804300840028001005602e400e402b802a0034346801307520fc40ca802a8043008410e8005001a10d42588001002a00dc01c80690256316201cc22d003a023c1638012806f000c0038015001e0034005807d006e00f4034801f0cc61a24607828a806f000c003800f096210d40958b5f08d6004c2f781ef183e143428786190039000600280010ffa0072010c39b073a0e7c35b800480330e6c67d8013003200741d180770042155c63b40338066006400985451ae2086411840018032004c000831d00090066019800b0006006400340338006001c0198645006900ce00180070066269401acdb7003500ce019820b04de04c424840338e6a00c600d80031b6e001a00cc38b0a1e138400c824b043a00c4267898503fe235473c81df035a0c0c69c403189c2143c00c824b199e1bcc33a86ef17da141c11b8da280330064016c003000d009e00f808700d221bc00180070176005c0ae854d02761aac5c88c9d0d6a1a8407b833d05da002c10580270fd900ae16380688053126c02e4027814a0acc06982bb0349008e3408b9101ba1422000c0010631007e00082a6803b000412f401b8002097200bc00104a10056000801a8027000411f400d800208f2005c0010181000e000800d000609740608123047e005403481ed067a004c00b801d187a092408886011dee002c6a94013800200540348123047e00340608013003630f41c780910491005e000801500d2048c11f800d0182000c12e8017000207b40ff85cf09d2018c07882c10762092477b86e108c5005e000800d0182000c12e801500d2048c11f81ed0036043402c8689180a3bdc00b40158002005400bcc3d04910056000800d0182048c11f8015003607bc001825d1d8a1a246028017071e007c2678f1d06e5007e0008da3119a097a00bc001054e10b400680030182048c11f801b03de0974762868717521a045c88689180a1c7c11e810f088e0074122838f004e0dfc2f7809f0a9a06342b9813704a20b046268dd102be05941ce8184802b000418c82450419004e2678804801b00040068123047d00360068f61002500360008db10036075418c824503e201a47258f45100e179c376800d053208a475081c2801b00046d8801b048a07c403488070632179c376800d059e3d1404686f8802700040048db10036004c3ac40098002143c0044013800236c400d81070002078c12e40099c96097a003c001048500161248001800e004c0148005000206f41654007800e00240098029000a06f41b340078846001c3fa8017002a004c0148c3d086209b200bc013002a10140144015802a001e00b8007187a0b5a00bc013000e00a476080d7080a001c00282d28027004c00b80070589004e00983f10026008c1d88daf002e004c01183b100560f24003801f0976021416b802d0dd236cc1f0402d809600aa00fc017004600ac00980071bd200b421382d70506007c03b808507c60f4c34786a90e89007e00b80230026001c03280d70e6a007a016c023002637a400b83b1000e119c323812d01ae007e00b802b000e021416b802d0505005e0098c3d0046004c00f83b104d6)) (q (ReplayFast.packedGroup 3 0x36c06483cf001a18941db824d0f4d002e0008005001e0ebc008802d001200740198015002e002c25d8deb018a007c386842f0045002e005800f0022002400e8033002a000400281e903d601a4095865d0aee11b2007c009003a004c0198015003201a400d800f058e0032007c009003a00cc00a8001000a0ea42878011005a003c00b84bd1bd6007c080805b17b61a0200dc00107e2001200cc001000a004409582a30012007400b800d0c4a0004002801102560ea4019801509760fc477484010ae2031441b4011801200c400e40098036005400480bd0032006c00a802d00160724009800d0002001400881e91d82) (ReplayFast.packedGroup 2 0x18009000e000405c80048013000400283f100160004002800f075e004425d82c31bd600240f480468013002c0088001000a12ec00782c300d20ebc6f5801f002e10bc004801d00660054080800f00020014016870d0d022e440c682c103f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25371 : (runProg 6 (evenMask 217) (s25371,get4 s25371 0) p25371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  intro h8 h10 h35 h38 h52 h56 h71 h74 h82 h85 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5067,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z6837,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,(R u108 Z2200 108),Z3178⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z5748 u56 56),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1379 91),(R Z7062 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2404,Z3372⟩,⟨⟨Z679,(R (R Z6140 u71 71) u104 104),Z679,Z679⟩,⟨Z1528,Z7439,Z1528,Z1528⟩,(R u52 Z2663 52),Z3670⟩,⟨⟨Z811,Z6529,Z811,Z811⟩,⟨(R u35 (R Z1789 u33 33) 35),Z7841,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u121 Z2931 121),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z5144 u56 56),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1156,(R (R Z6893 u71 71) u104 104),Z1156,Z1156⟩,(R u108 Z2273 108),Z3210⟩,⟨⟨(R u27 Z518 27),Z5907,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),(R Z7123 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2445,Z3432⟩,⟨⟨Z705,(R Z6263 u104 104),Z705,Z705⟩,⟨(R u27 Z1570 27),(R Z7635 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3746⟩,⟨⟨(R u82 Z922 82),Z6654,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u101 Z1895 101),(R u57 Z2953 57),(R Z4802 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z5404 u56 56),Z186,Z186⟩,⟨(R (R Z1226 u8 8) u56 56),Z6941,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u101 Z2317 101),Z3263⟩,⟨⟨Z582,Z6018,Z582,Z582⟩,⟨Z1447,Z7304,Z1447,Z1447⟩,(R Z2485 u104 104),Z3540⟩,⟨⟨Z733,Z6338,Z733,Z733⟩,⟨Z1622,Z7681,Z1622,Z1622⟩,Z2804,Z3816⟩,⟨⟨(R u91 Z982 91),(R Z6732 u71 71),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 (R u35 Z1970 35) 37),(R u121 (R u91 Z3038 91) 121),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5503 u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1254,(R Z7010 u104 104),Z1254,Z1254⟩,Z2374,Z3307⟩,⟨⟨Z647,Z6080,Z647,Z647⟩,⟨Z1504,(R Z7375 u104 104),Z1504,Z1504⟩,(R u52 (R u35 Z2600 35) 52),Z3604⟩,⟨⟨(R Z774 u71 71),Z6485,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1653,Z7730,Z1653,Z1653⟩,Z2855,Z3866⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6781,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,(R u121 Z2106 121),(R u121 Z3138 121),(R (R Z4894 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5085,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u82 Z1132 82),(R Z6860 u104 104),(R u82 Z1132 82),(R u82 Z1132 82)⟩,(R u108 Z2251 108),Z3194⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z5783 u56 56),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1383 91),(R Z7071 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2429,Z3378⟩,⟨⟨(R u10 Z683 10),(R Z6159 u71 71),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1536,(R Z7462 u104 104),Z1536,Z1536⟩,(R (R u52 Z2672 52) u56 56),Z3692⟩,⟨⟨Z817,(R Z6606 u104 104),Z817,Z817⟩,(R u35 Z1825 35),(R u121 Z2935 121),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z5160,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u85 Z1175 85),(R Z6899 u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u37 Z2278 37),Z3233⟩,⟨⟨(R u91 Z546 91),(R Z5959 u71 71),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),(R (R Z7146 u71 71) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2455,Z3443⟩,⟨⟨Z712,Z6282,Z712,Z712⟩,⟨(R u91 Z1586 91),Z7641,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2758,Z3752⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z6701,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,(R u101 (R u98 Z1936 98) 101),(R u121 Z2976 121),(R Z4816 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5436,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1234,(R Z6974 u104 104),Z1234,Z1234⟩,Z2335,Z3277⟩,⟨⟨(R u108 Z600 108),(R Z6032 u71 71),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1475 85),Z7337,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u121 Z2519 121),Z3551⟩,⟨⟨Z742,Z6344,Z742,Z742⟩,⟨Z1628,(R Z7706 u104 104),Z1628,Z1628⟩,(R Z2829 u56 56),Z3824⟩,⟨⟨(R u52 Z1008 52),(R (R Z6740 u71 71) u104 104),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u37 Z1974 37),(R Z3075 u44 44),(R Z4856 u8 8)⟩⟩,⟨⟨⟨Z317,Z5591,Z317,Z317⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7015 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2378,Z3313⟩,⟨⟨(R Z666 u69 69),Z6093,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1508,Z7386,Z1508,Z1508⟩,(R (R Z2641 u99 99) u116 116),Z3619⟩,⟨⟨Z778,Z6491,Z778,Z778⟩,⟨Z1658,(R Z7805 u104 104),Z1658,Z1658⟩,Z2887,Z3876⟩,⟨⟨Z1095,Z6790,Z1095,Z1095⟩,(R (R Z2138 u34 34) u44 44),(R u121 Z3149 121),(R Z4903 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5115,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1136,Z6872,Z1136,Z1136⟩,(R u108 Z2262 108),Z3200⟩,⟨⟨(R Z455 u74 74),(R Z5843 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),(R Z7079 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2433,Z3385⟩,⟨⟨Z687,Z6236,Z687,Z687⟩,⟨Z1547,(R Z7467 u104 104),Z1547,Z1547⟩,(R u37 Z2706 37),Z3707⟩,⟨⟨Z824,(R Z6617 u104 104),Z824,Z824⟩,(R u37 Z1879 37),(R u121 Z2942 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5183 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1189 85),(R Z6924 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u37 Z2294 37),Z3245⟩,⟨⟨(R u91 Z557 91),Z5970,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),(R (R Z7151 u71 71) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2465,Z3463⟩,⟨⟨(R Z720 u74 74),Z6288,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1596 91),(R Z7664 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2778 u38 38),Z3763⟩,⟨⟨(R u27 Z945 27),Z6715,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1940 101),(R u121 Z2980 121),(R Z4829 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5460 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1240,Z6980,Z1240,Z1240⟩,(R Z2351 u38 38),Z3291⟩,⟨⟨(R u108 Z611 108),Z6053,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1483,(R Z7345 u104 104),Z1483,Z1483⟩,(R u98 Z2573 98),Z3577⟩,⟨⟨Z754,Z6452,Z754,Z754⟩,⟨Z1642,(R Z7711 u104 104),Z1642,Z1642⟩,Z2839,Z3835⟩,⟨⟨Z1021,Z6764,Z1021,Z1021⟩,(R (R Z2033 u8 8) u38 38),(R u57 Z3106 57),(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5601,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1307,Z7026,Z1307,Z1307⟩,Z2382,Z3317⟩,⟨⟨Z671,Z6098,Z671,Z671⟩,⟨Z1513,(R Z7426 u104 104),Z1513,Z1513⟩,(R u52 Z2649 52),Z3645⟩,⟨⟨Z789,(R Z6503 u104 104),Z789,Z789⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z7810 u104 104),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R (R Z2906 u104 104) u116 116),Z3883⟩,⟨⟨Z1115,Z6823,Z1115,Z1115⟩,(R u108 (R u98 Z2154 98) 108),Z3160,(R Z4948 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z5131,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u82 Z1140 82),(R Z6885 u71 71),(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u108 Z2269 108),Z3206⟩,⟨⟨(R u10 Z481 10),(R Z5858 u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1393 91),(R Z7112 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2438,Z3412⟩,⟨⟨Z691,Z6250,Z691,Z691⟩,⟨(R u27 Z1559 27),Z7478,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2734 101),Z3724⟩,⟨⟨Z828,(R Z6621 u104 104),Z828,Z828⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u57 Z2949 57),(R Z4772 u8 8)⟩⟩,⟨⟨⟨Z173,(R Z5218 u56 56),Z173,Z173⟩,⟨Z1203,Z6934,Z1203,Z1203⟩,(R u101 Z2310 101),Z3258⟩,⟨⟨(R u10 Z567 10),(R Z5998 u104 104),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1426 91),Z7295,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2473 108),Z3472⟩,⟨⟨Z726,(R Z6317 u104 104),Z726,Z726⟩,⟨Z1614,Z7675,Z1614,Z1614⟩,Z2797,Z3810⟩,⟨⟨(R u91 Z970 91),(R Z6723 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1960 37),(R u57 (R u27 Z3012 27) 57),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5484 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1249,Z6987,Z1249,Z1249⟩,Z2361,Z3297⟩,⟨⟨Z640,Z6060,Z640,Z640⟩,⟨Z1500,Z7352,Z1500,Z1500⟩,(R u98 (R u82 Z2586 82) 98),Z3593⟩,⟨⟨Z766,(R Z6464 u104 104),Z766,Z766⟩,⟨Z1648,Z7722,Z1648,Z1648⟩,Z2845,Z3854⟩,⟨⟨Z1032,Z6773,Z1032,Z1032⟩,Z2064,(R u57 Z3118 57),(R Z4886 u8 8)⟩⟩,⟨⟨⟨Z396,(R Z5703 u56 56),Z396,Z396⟩,⟨(R Z1356 u74 74),Z7036,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2394,Z3351⟩,⟨⟨Z675,(R Z6110 u71 71),Z675,Z675⟩,⟨Z1520,Z7432,Z1520,Z1520⟩,(R u52 Z2656 52),Z3663⟩,⟨⟨(R Z799 u8 8),Z6522,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u35 Z1773 35),(R Z7817 u104 104),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R (R Z2911 u104 104) u116 116),(R Z4733 u8 8)⟩,⟨⟨(R u85 Z1124 85),(R Z6831 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2170,Z3173,(R Z5047 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5069 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1129 85),Z6838,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u108 Z2203 108),Z3180⟩,⟨⟨(R Z405 u104 104),(R Z5770 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1380 91),(R Z7065 u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2406,Z3373⟩,⟨⟨Z680,(R Z6146 u71 71),Z680,Z680⟩,⟨Z1532,Z7441,Z1532,Z1532⟩,(R u52 Z2667 52),Z3689⟩,⟨⟨Z814,Z6530,Z814,Z814⟩,(R u35 (R Z1791 u33 33) 35),(R u121 Z2932 121),(R Z4749 u8 8)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z5146,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1158,(R Z6895 u71 71),Z1158,Z1158⟩,(R u108 Z2274 108),Z3211⟩,⟨⟨(R u27 Z531 27),Z5954,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R Z7125 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2449,Z3434⟩,⟨⟨Z706,(R Z6264 u104 104),Z706,Z706⟩,⟨(R u27 Z1571 27),Z7637,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3747⟩,⟨⟨(R u82 Z924 82),Z6662,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u101 Z1896 101),(R u57 Z2956 57),(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5408 u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6943,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u101 Z2320 101),Z3264⟩,⟨⟨(R Z590 u44 44),Z6021,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1468 u21 21),Z7305,(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R u57 Z2497 57),Z3545⟩,⟨⟨Z735,Z6340,Z735,Z735⟩,⟨Z1623,Z7685,Z1623,Z1623⟩,Z2805,Z3817⟩,⟨⟨(R Z985 u81 81),(R Z6733 u71 71),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u37 (R u35 Z1971 35) 37),(R u121 (R u91 Z3040 91) 121),(R Z4849 u8 8)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5504 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7011 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2375,Z3308⟩,⟨⟨Z650,Z6082,Z650,Z650⟩,⟨Z1505,(R Z7376 u104 104),Z1505,Z1505⟩,(R u52 (R u35 Z2604 35) 52),Z3613⟩,⟨⟨(R Z775 u71 71),Z6486,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1654,Z7731,Z1654,Z1654⟩,Z2856,Z3868⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z6782,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2112 u97 97),(R u121 Z3142 121),(R (R Z4898 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5098 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1133 82),(R Z6861 u104 104),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u108 Z2252 108),Z3196⟩,⟨⟨(R u65 Z443 65),(R Z5784 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),(R (R Z7074 u71 71) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2430,Z3380⟩,⟨⟨(R u10 Z684 10),(R Z6160 u71 71),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1540,(R Z7463 u104 104),Z1540,Z1540⟩,(R (R u52 Z2673 52) u56 56),Z3694⟩,⟨⟨Z818,(R Z6608 u104 104),Z818,Z818⟩,(R u52 (R u35 Z1828 35) 52),(R u121 Z2939 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5168 u56 56),Z141,Z141⟩,⟨(R u85 Z1176 85),Z6917,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u37 Z2281 37),Z3234⟩,⟨⟨(R u91 Z550 91),(R Z5960 u71 71),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),(R (R Z7147 u71 71) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2460 u44 44),Z3445⟩,⟨⟨Z713,Z6284,Z713,Z713⟩,⟨(R u91 Z1590 91),Z7642,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2774 u38 38) u56 56),Z3754⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z6702,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,(R u101 (R u98 Z1937 98) 101),(R u121 Z2977 121),(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5439 u56 56),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1235,Z6976,Z1235,Z1235⟩,Z2339,Z3280⟩,⟨⟨Z608,Z6038,Z608,Z608⟩,⟨Z1476,Z7338,Z1476,Z1476⟩,(R u121 Z2525 121),Z3566⟩,⟨⟨Z744,Z6449,Z744,Z744⟩,⟨Z1629,(R Z7707 u104 104),Z1629,Z1629⟩,(R Z2830 u56 56),Z3825⟩,⟨⟨(R u52 Z1009 52),(R Z6742 u71 71),(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R u101 Z1998 101),(R u108 Z3090 108),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5594 u56 56),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7022,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2379,Z3314⟩,⟨⟨(R Z668 u69 69),Z6094,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1509,Z7389,Z1509,Z1509⟩,(R Z2642 u116 116),Z3620⟩,⟨⟨Z783,Z6492,Z783,Z783⟩,⟨(R u98 Z1752 98),(R Z7806 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2889,Z3879⟩,⟨⟨Z1109,Z6791,Z1109,Z1109⟩,(R u108 Z2144 108),(R u121 Z3150 121),(R Z4917 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5117,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1137,Z6875,Z1137,Z1137⟩,(R u108 Z2265 108),Z3203⟩,⟨⟨(R u10 Z460 10),(R Z5848 u56 56),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1389 91),(R Z7080 u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2434,Z3386⟩,⟨⟨(R u10 Z688 10),Z6245,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1548,Z7474,Z1548,Z1548⟩,(R Z2722 u21 21),Z3710⟩,⟨⟨Z825,(R Z6618 u104 104),Z825,Z825⟩,(R u37 Z1880 37),(R u121 Z2943 121),(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5184,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1199 u71 71),Z6926,(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R u37 Z2296 37),Z3246⟩,⟨⟨(R u91 Z558 91),Z5982,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),(R Z7158 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2467 108),Z3465⟩,⟨⟨(R Z722 u74 74),Z6302,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1597 91),(R Z7665 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2779 u38 38) u56 56),Z3764⟩,⟨⟨(R u27 Z951 27),Z6716,(R u27 Z951 27),(R u27 Z951 27)⟩,(R u101 Z1941 101),(R u121 Z2981 121),(R Z4831 u8 8)⟩⟩,⟨⟨⟨Z247,Z5462,Z247,Z247⟩,⟨Z1241,Z6981,Z1241,Z1241⟩,(R Z2353 u38 38),Z3292⟩,⟨⟨(R Z612 u74 74),Z6054,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 Z1487 85),Z7347,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u98 (R u82 Z2577 82) 98),Z3578⟩,⟨⟨Z757,(R Z6461 u104 104),Z757,Z757⟩,⟨Z1644,Z7718,Z1644,Z1644⟩,Z2840,Z3837⟩,⟨⟨(R u82 Z1026 82),Z6767,(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u57 Z3110 57),(R Z4866 u8 8)⟩⟩,⟨⟨⟨Z390,Z5606,Z390,Z390⟩,⟨(R Z1329 u18 18),Z7028,(R Z1329 u18 18),(R Z1329 u18 18)⟩,Z2383,Z3321⟩,⟨⟨(R u10 Z672 10),(R Z6105 u71 71),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1516,Z7428,Z1516,Z1516⟩,(R u52 Z2650 52),Z3649⟩,⟨⟨Z793,(R Z6504 u104 104),Z793,Z793⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z7811 u104 104),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R (R Z2908 u104 104) u116 116),Z3886⟩,⟨⟨(R (R Z1120 u18 18) u21 21),Z6826,(R (R Z1120 u18 18) u21 21),(R (R Z1120 u18 18) u21 21)⟩,(R u108 Z2155 108),Z3166,(R Z4962 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z5134 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,(R Z6886 u71 71),Z1141,Z1141⟩,(R u108 Z2270 108),Z3207⟩,⟨⟨(R u10 Z482 10),(R Z5863 u56 56),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1394,(R Z7117 u71 71),Z1394,Z1394⟩,Z2439,Z3413⟩,⟨⟨Z699,Z6252,Z699,Z699⟩,⟨(R u27 Z1560 27),Z7480,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3742⟩,⟨⟨Z829,(R Z6622 u104 104),Z829,Z829⟩,(R u101 Z1889 101),(R u57 Z2950 57),(R Z4773 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z5308 u56 56),Z174,Z174⟩,⟨(R Z1222 u8 8),Z6935,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u101 Z2311 101),Z3259⟩,⟨⟨(R u10 Z576 10),(R Z5999 u104 104),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1428 91),Z7296,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u108 Z2474 108),Z3483⟩,⟨⟨Z728,(R Z6318 u104 104),Z728,Z728⟩,⟨Z1617,Z7676,Z1617,Z1617⟩,Z2801,Z3811⟩,⟨⟨(R u91 Z971 91),Z6725,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1961 37),(R u57 (R u27 Z3014 27) 57),(R Z4839 u8 8)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5490 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1250,Z6989,Z1250,Z1250⟩,Z2362,Z3299⟩,⟨⟨Z642,(R Z6070 u104 104),Z642,Z642⟩,⟨Z1501,(R Z7371 u104 104),Z1501,Z1501⟩,(R u98 (R u82 Z2587 82) 98),Z3596⟩,⟨⟨(R Z771 u71 71),Z6470,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1649,Z7724,Z1649,Z1649⟩,Z2850,Z3858⟩,⟨⟨(R Z1040 u116 116),Z6774,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u57 Z2067 57),(R u121 Z3132 121),(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),Z5710,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1363 27),(R Z7053 u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2395,Z3352⟩,⟨⟨(R u10 Z676 10),(R Z6122 u71 71),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1524,Z7433,Z1524,Z1524⟩,(R u52 Z2657 52),Z3665⟩,⟨⟨(R Z801 u8 8),Z6524,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z7834,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u57 Z2928 57),(R Z4738 u8 8)⟩,⟨⟨(R u85 Z1125 85),Z6833,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u35 Z2181 35),Z3174,(R Z5052 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5078,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1130 85),(R Z6857 u104 104),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R Z2222 u99 99),Z3181⟩,⟨⟨Z406,(R Z5775 u56 56),Z406,Z406⟩,⟨(R u91 Z1381 91),(R Z7066 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2418,Z3375⟩,⟨⟨Z681,(R Z6148 u71 71),Z681,Z681⟩,⟨Z1533,Z7442,Z1533,Z1533⟩,(R (R u52 Z2668 52) u56 56),Z3690⟩,⟨⟨Z815,Z6531,Z815,Z815⟩,Z1818,(R u121 Z2933 121),(R Z4751 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5152,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u21 21),(R Z6896 u71 71),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u108 Z2275 108),Z3219⟩,⟨⟨(R u91 Z541 91),(R Z5957 u71 71),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),(R Z7126 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2450,Z3439⟩,⟨⟨Z707,Z6270,Z707,Z707⟩,⟨(R u91 Z1580 91),Z7638,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3749⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z6665,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,(R u101 Z1901 101),(R u121 Z2973 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5412 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1232,Z6944,Z1232,Z1232⟩,(R u101 Z2322 101),Z3268⟩,⟨⟨Z596,Z6022,Z596,Z596⟩,⟨(R Z1469 u21 21),Z7332,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u57 Z2503 57),Z3546⟩,⟨⟨Z738,Z6341,Z738,Z738⟩,⟨Z1624,Z7686,Z1624,Z1624⟩,Z2806,Z3820⟩,⟨⟨Z989,(R Z6736 u71 71),Z989,Z989⟩,(R u37 Z1972 37),(R u121 (R u91 Z3041 91) 121),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5505 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2376,Z3311⟩,⟨⟨Z654,Z6089,Z654,Z654⟩,⟨Z1506,Z7383,Z1506,Z1506⟩,(R u35 Z2606 35),Z3614⟩,⟨⟨(R Z776 u71 71),Z6489,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1656,Z7732,Z1656,Z1656⟩,Z2857,Z3873⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6785 u104 104),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2117,(R u121 Z3143 121),(R (R Z4899 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z5100,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u82 Z1134 82),(R Z6862 u104 104),(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u108 Z2260 108),Z3198⟩,⟨⟨(R u65 Z447 65),(R Z5812 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1385 91),(R Z7076 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2431,Z3382⟩,⟨⟨Z685,(R Z6162 u71 71),Z685,Z685⟩,⟨Z1542,(R Z7465 u104 104),Z1542,Z1542⟩,Z2700,Z3696⟩,⟨⟨Z819,(R Z6610 u104 104),Z819,Z819⟩,(R u52 Z1837 52),(R u121 Z2940 121),(R Z4758 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5174 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1178 85),Z6920,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u37 Z2285 37),Z3239⟩,⟨⟨(R u91 Z554 91),Z5966,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R (R Z7149 u71 71) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2462 108),Z3446⟩,⟨⟨Z717,Z6285,Z717,Z717⟩,⟨(R u91 Z1591 91),(R Z7661 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2776 u38 38) u56 56),Z3756⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z6704,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,(R u101 (R u98 Z1938 98) 101),(R u121 Z2978 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5447,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1237,Z6977,Z1237,Z1237⟩,Z2341,Z3283⟩,⟨⟨(R u108 Z609 108),Z6042,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u85 Z1481 85),Z7341,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2537 u81 81) u97 97),Z3572⟩,⟨⟨Z747,Z6450,Z747,Z747⟩,⟨Z1635,(R Z7709 u104 104),Z1635,Z1635⟩,(R Z2831 u56 56),Z3830⟩,⟨⟨(R u82 Z1016 82),(R Z6745 u71 71),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R (R (R Z2009 u71 71) u99 99) u104 104),(R u108 Z3097 108),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5596,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7024,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2380,Z3315⟩,⟨⟨(R Z669 u69 69),Z6095,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1511,Z7395,Z1511,Z1511⟩,(R (R Z2644 u99 99) u116 116),Z3642⟩,⟨⟨Z784,(R Z6501 u104 104),Z784,Z784⟩,⟨(R u98 Z1755 98),(R Z7807 u104 104),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2894,Z3880⟩,⟨⟨Z1110,Z6818,Z1110,Z1110⟩,(R u108 (R u98 Z2145 98) 108),Z3155,Z4922⟩⟩⟩,⟨⟨⟨⟨Z88,Z5120,Z88,Z88⟩,⟨(R u82 Z1138 82),Z6881,(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u108 Z2266 108),Z3204⟩,⟨⟨(R u10 Z475 10),(R Z5853 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1390 91),(R Z7107 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2435,Z3388⟩,⟨⟨(R u10 Z689 10),Z6246,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1549,Z7476,Z1549,Z1549⟩,(R u101 Z2729 101),Z3716⟩,⟨⟨Z826,(R Z6619 u104 104),Z826,Z826⟩,(R u37 Z1881 37),(R u121 Z2944 121),(R Z4767 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5188 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1201,Z6927,Z1201,Z1201⟩,(R u101 Z2304 101),Z3251⟩,⟨⟨Z560,Z5988,Z560,Z560⟩,⟨(R u91 Z1424 91),(R Z7160 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2468 108),Z3469⟩,⟨⟨(R Z723 u74 74),Z6304,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1598 91),(R Z7666 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2784,Z3799⟩,⟨⟨(R u27 Z954 27),Z6719,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1958,(R u121 Z2982 121),(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5469 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1245,(R Z6984 u104 104),Z1245,Z1245⟩,(R Z2354 u38 38),Z3295⟩,⟨⟨Z618,Z6057,Z618,Z618⟩,⟨(R u85 Z1493 85),Z7348,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u98 Z2584 98),Z3579⟩,⟨⟨Z760,(R Z6462 u104 104),Z760,Z760⟩,⟨Z1646,Z7720,Z1646,Z1646⟩,Z2841,Z3839⟩,⟨⟨(R u82 Z1027 82),Z6768,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u57 Z3112 57),(R Z4867 u8 8)⟩⟩,⟨⟨⟨Z391,(R Z5648 u56 56),Z391,Z391⟩,⟨(R u82 Z1344 82),Z7029,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2389,Z3326⟩,⟨⟨Z673,(R Z6106 u71 71),Z673,Z673⟩,⟨Z1517,Z7429,Z1517,Z1517⟩,(R u52 Z2651 52),Z3651⟩,⟨⟨Z796,Z6513,Z796,Z796⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z7815 u104 104),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R Z2909 u104 104),Z3891⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),Z6827,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,(R u108 (R u98 Z2157 98) 108),Z3168,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5136,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z6889 u71 71),Z1148,Z1148⟩,(R u108 Z2271 108),Z3208⟩,⟨⟨(R u10 Z484 10),(R Z5864 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1395 27),(R (R Z7120 u71 71) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2443,Z3415⟩,⟨⟨Z700,(R Z6261 u104 104),Z700,Z700⟩,⟨(R u27 Z1565 27),Z7482,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2738 101),Z3743⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z6623 u104 104),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,(R u101 Z1891 101),(R u57 Z2951 57),(R Z4782 u8 8)⟩⟩,⟨⟨⟨Z177,(R Z5323 u56 56),Z177,Z177⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6938 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u101 Z2313 101),Z3260⟩,⟨⟨(R u10 Z577 10),(R Z6000 u104 104),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1429 91),(R Z7299 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2477,Z3527⟩,⟨⟨Z729,(R Z6319 u104 104),Z729,Z729⟩,⟨Z1620,Z7677,Z1620,Z1620⟩,Z2802,Z3813⟩,⟨⟨(R u91 Z979 91),Z6726,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1962 37),(R u57 (R u27 Z3015 27) 57),(R Z4842 u8 8)⟩⟩,⟨⟨⟨Z287,(R Z5495 u56 56),Z287,Z287⟩,⟨Z1251,Z6990,Z1251,Z1251⟩,Z2365,Z3303⟩,⟨⟨Z643,(R Z6072 u104 104),Z643,Z643⟩,⟨Z1502,(R Z7372 u104 104),Z1502,Z1502⟩,Z2594,Z3602⟩,⟨⟨(R Z772 u71 71),Z6474,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1651,Z7725,Z1651,Z1651⟩,Z2853,Z3860⟩,⟨⟨(R u85 Z1070 85),Z6776,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2086 u33 33),(R u121 Z3136 121),(R Z4888 u8 8)⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),(R Z5734 u56 56),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1377 27),(R Z7056 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2398,Z3353⟩,⟨⟨(R u10 Z677 10),(R Z6126 u71 71),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1525,(R Z7436 u104 104),Z1525,Z1525⟩,(R u52 Z2661 52),Z3666⟩,⟨⟨Z805,Z6525,Z805,Z805⟩,⟨(R u35 (R Z1787 u33 33) 35),Z7836,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u57 Z2929 57),(R Z4739 u8 8)⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),Z6834,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,(R Z2193 u44 44),Z3175,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5083,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1131 85),(R Z6858 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2250 108),Z3187⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5779 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1382 91),(R Z7070 u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2427,Z3376⟩,⟨⟨(R u10 Z682 10),(R Z6158 u71 71),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1534,Z7443,Z1534,Z1534⟩,(R (R u52 Z2670 52) u56 56),Z3691⟩,⟨⟨Z816,Z6532,Z816,Z816⟩,(R u52 (R u35 Z1824 35) 52),(R u121 Z2934 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5154,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1170 u21 21),(R Z6898 u71 71),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2276,Z3231⟩,⟨⟨(R u91 Z544 91),(R Z5958 u71 71),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),(R Z7127 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2451,Z3441⟩,⟨⟨Z711,Z6272,Z711,Z711⟩,⟨(R u91 Z1584 91),Z7640,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2753,Z3750⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z6666,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2974 121),(R Z4812 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5413 u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1233,Z6971,Z1233,Z1233⟩,Z2329,Z3271⟩,⟨⟨(R u108 Z598 108),(R Z6030 u71 71),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1470,(R Z7335 u104 104),Z1470,Z1470⟩,(R u121 Z2516 121),Z3550⟩,⟨⟨Z739,Z6342,Z739,Z739⟩,⟨Z1626,Z7687,Z1626,Z1626⟩,(R Z2827 u56 56),Z3823⟩,⟨⟨(R u52 Z999 52),(R Z6737 u71 71),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u37 Z1973 37),Z3052,(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5577 u56 56),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7014 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2377,Z3312⟩,⟨⟨(R Z665 u69 69),Z6090,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,Z7385,Z1507,Z1507⟩,Z2633,Z3616⟩,⟨⟨Z777,Z6490,Z777,Z777⟩,⟨Z1657,(R Z7803 u104 104),Z1657,Z1657⟩,Z2858,Z3875⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6788,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,(R u10 Z2124 10),(R u121 Z3144 121),(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5111 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z6871,Z1135,Z1135⟩,(R u108 Z2261 108),Z3199⟩,⟨⟨(R u65 Z450 65),(R Z5828 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R Z7077 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2432,Z3384⟩,⟨⟨Z686,Z6234,Z686,Z686⟩,⟨Z1546,(R Z7466 u104 104),Z1546,Z1546⟩,(R u37 Z2703 37),Z3706⟩,⟨⟨Z820,(R Z6612 u104 104),Z820,Z820⟩,(R u108 (R u98 Z1859 98) 108),(R u121 Z2941 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5177,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1187 85),Z6921,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u37 Z2291 37),Z3240⟩,⟨⟨(R u91 Z555 91),Z5968,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R (R Z7150 u71 71) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2464,Z3449⟩,⟨⟨(R Z719 u74 74),Z6286,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1592 91),(R Z7662 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2777 u38 38) u56 56),Z3757⟩,⟨⟨(R u27 Z941 27),(R Z6713 u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1939 101),(R u121 Z2979 121),(R Z4828 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5457,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1238,Z6979,Z1238,Z1238⟩,(R Z2350 u38 38),(R Z3285 u56 56)⟩,⟨⟨(R u108 Z610 108),Z6044,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u85 Z1482 85),Z7342,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2541,Z3575⟩,⟨⟨Z753,Z6451,Z753,Z753⟩,⟨Z1640,(R Z7710 u104 104),Z1640,Z1640⟩,Z2834,Z3833⟩,⟨⟨(R u82 Z1018 82),(R Z6746 u71 71),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R (R Z2032 u38 38) u56 56),(R Z3100 u116 116),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5598,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7025,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2381,Z3316⟩,⟨⟨(R Z670 u69 69),Z6096,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,Z7423,Z1512,Z1512⟩,(R (R Z2645 u99 99) u116 116),Z3644⟩,⟨⟨Z787,(R Z6502 u104 104),Z787,Z787⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z7809 u104 104),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2900,Z3881⟩,⟨⟨Z1111,(R Z6821 u104 104),Z1111,Z1111⟩,(R u98 Z2148 98),Z3158,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5125,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1139 82),Z6882,(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u108 Z2267 108),Z3205⟩,⟨⟨(R u10 Z480 10),(R Z5857 u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1392 91),(R (R Z7110 u71 71) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2437,Z3390⟩,⟨⟨(R u10 Z690 10),Z6248,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1554 27),Z7477,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2732 101),Z3718⟩,⟨⟨Z827,(R Z6620 u104 104),Z827,Z827⟩,(R u37 Z1885 37),(R u121 Z2945 121),(R Z4771 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z5189 u56 56),Z172,Z172⟩,⟨Z1202,Z6930,Z1202,Z1202⟩,(R u101 Z2307 101),Z3257⟩,⟨⟨Z565,(R Z5997 u104 104),Z565,Z565⟩,⟨(R u91 Z1425 91),(R Z7161 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2471,Z3470⟩,⟨⟨Z724,Z6308,Z724,Z724⟩,⟨Z1606,Z7673,Z1606,Z1606⟩,Z2792,Z3805⟩,⟨⟨(R u91 Z967 91),Z6720,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 (R u35 Z1959 35) 37),(R u57 (R u27 Z3003 27) 57),(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5477 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1248,Z6986,Z1248,Z1248⟩,(R Z2355 u38 38),Z3296⟩,⟨⟨Z639,Z6058,Z639,Z639⟩,⟨Z1496,Z7350,Z1496,Z1496⟩,(R u82 Z2585 82),Z3589⟩,⟨⟨Z763,(R Z6463 u104 104),Z763,Z763⟩,⟨Z1647,Z7721,Z1647,Z1647⟩,Z2842,Z3841⟩,⟨⟨(R u82 Z1029 82),(R Z6771 u104 104),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u57 Z3116 57),(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨Z393,Z5656,Z393,Z393⟩,⟨(R u82 Z1351 82),Z7034,(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2392,Z3341⟩,⟨⟨Z674,(R Z6108 u71 71),Z674,Z674⟩,⟨Z1518,Z7431,Z1518,Z1518⟩,(R u52 Z2655 52),Z3661⟩,⟨⟨(R Z798 u8 8),Z6515,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z7816 u104 104),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,(R (R Z2910 u104 104) u116 116),(R Z4693 u56 56)⟩,⟨⟨(R u85 Z1123 85),Z6828,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u98 Z2160 98),Z3172,(R Z5017 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z5141,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1154,(R Z6890 u71 71),Z1154,Z1154⟩,(R u108 Z2272 108),Z3209⟩,⟨⟨(R u10 Z485 10),(R Z5869 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1397 27),(R Z7122 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2444,Z3420⟩,⟨⟨Z701,(R Z6262 u104 104),Z701,Z701⟩,⟨(R u27 Z1566 27),Z7486,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2740 101),Z3745⟩,⟨⟨(R u82 Z920 82),(R Z6624 u104 104),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u101 Z1892 101),(R u57 Z2952 57),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨Z184,(R Z5378 u56 56),Z184,Z184⟩,⟨(R (R Z1225 u8 8) u56 56),Z6940,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u101 Z2316 101),Z3262⟩,⟨⟨(R u10 Z579 10),Z6006,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1446,Z7301,Z1446,Z1446⟩,(R u108 Z2480 108),Z3539⟩,⟨⟨Z732,(R Z6320 u104 104),Z732,Z732⟩,⟨Z1621,Z7679,Z1621,Z1621⟩,Z2803,Z3814⟩,⟨⟨(R u91 Z980 91),Z6729,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 (R u35 Z1969 35) 37),(R u121 (R u91 Z3029 91) 121),(R Z4844 u8 8)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5499 u56 56),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1253,Z6991,Z1253,Z1253⟩,Z2368,Z3305⟩,⟨⟨Z644,Z6078,Z644,Z644⟩,⟨Z1503,(R Z7374 u104 104),Z1503,Z1503⟩,(R u52 (R u35 Z2597 35) 52),Z3603⟩,⟨⟨Z773,Z6482,Z773,Z773⟩,⟨Z1652,Z7726,Z1652,Z1652⟩,Z2854,Z3861⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6777,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u121 Z2093 121),(R u121 Z3137 121),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R Z5743 u56 56),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1378 91),(R (R Z7060 u71 71) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2401,Z3359⟩,⟨⟨(R u10 Z678 10),(R (R Z6138 u71 71) u104 104),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1526,Z7438,Z1526,Z1526⟩,(R u52 Z2662 52),Z3668⟩,⟨⟨Z806,Z6528,Z806,Z806⟩,⟨(R u35 (R Z1788 u33 33) 35),Z7840,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u121 Z2930 121),(R Z4741 u8 8)⟩,⟨⟨(R u85 (R u82 Z1127 82) 85),Z6836,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,(R u108 Z2197 108),Z3177,Z5066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25371 ok25371)
