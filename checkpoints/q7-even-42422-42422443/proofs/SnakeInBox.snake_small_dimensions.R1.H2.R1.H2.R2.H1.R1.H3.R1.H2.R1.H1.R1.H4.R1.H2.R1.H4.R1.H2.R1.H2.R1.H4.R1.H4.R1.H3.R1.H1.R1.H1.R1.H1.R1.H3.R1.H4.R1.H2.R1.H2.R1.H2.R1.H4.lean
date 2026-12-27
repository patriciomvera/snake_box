import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s13933 : Store4 := (node (node (node (node (node (lf 155653) (lf 1564839) (lf 16980582645) (lf 12013600776)) (node (lf 116560313385106) (lf 12953575611) (lf 2105473) (lf 103364428267546)) (node (lf 999903581619609754) (lf 14832804051) (lf 3277149) (lf 999903581619609754)) (node (lf 4094042157) (lf 1876069) (lf 1116979578671136798) (lf 4094042157))) (node (node (lf 1122313) (lf 12416524441) (lf 1153058410315284712) (lf 1818803)) (node (lf 12416458905) (lf 96718788228421268019740704) (lf 141304224751841) (lf 129753110380576)) (node (lf 106113677910161) (lf 6510256153) (lf 3383707) (lf 106113677910161)) (node (lf 129754184654988) (lf 8121032807) (lf 864790094165835828) (lf 129754184654988))) (node (node (lf 147336437276676) (lf 68723839311931) (lf 70926889492573) (lf 127552476479496)) (node (lf 33537051025421) (lf 14228750536) (lf 3260685) (lf 129754989428796)) (node (lf 15503515811) (lf 1567320846287667228) (lf 136349106659448) (lf 15503515811)) (node (lf 3288719401) (lf 1941613) (lf 6862900449926877265948) (lf 3288719401))) (node (node (lf 87970662154376) (lf 139100906021021) (lf 139104664527069) (lf 103363488743436)) (node (lf 103914654638221) (lf 1679499) (lf 3162411) (lf 1949918)) (node (lf 1044931881915957384) (lf 1144037465621479582) (lf 1116998270033264704) (lf 1044931881915957384)) (node (lf 1532083) (lf 1144045712696983726) (lf 9298023790048298139676) (lf 1532083)))) (node (node (node (lf 1204363) (lf 2023591) (lf 16980549861) (lf 16577036300)) (node (lf 10671562903) (lf 12819325103) (lf 70927023808609) (lf 14899429402)) (node (lf 53328528793629) (lf 1810645) (lf 3195245) (lf 53328528793629)) (node (lf 59927477755949) (lf 15906709733) (lf 1026913083681701928) (lf 59927477755949))) (node (node (lf 84122371432583) (lf 4094124059) (lf 8523849851) (lf 16577822828)) (node (lf 32437673631771) (lf 106115557171377) (lf 1157564759124410560) (lf 8707709976285125509168)) (node (lf 123705863938193) (lf 16846135515) (lf 85771571781660) (lf 123705863938193)) (node (lf 1433647) (lf 128108608659625) (lf 1116998270368809024) (lf 1433647))) (node (node (lf 95118293082253) (lf 33539064438813) (lf 114852675792889672658419772) (lf 5903651734897633214476)) (node (lf 51129505521677) (lf 127008023044231) (lf 3293455) (lf 1818822)) (node (lf 7046832169) (lf 9298167940976811344076) (lf 774704907143184412) (lf 7046832169)) (node (lf 97318524526737) (lf 139104127590573) (lf 9150296715071022415900) (lf 97318524526737))) (node (node (lf 1204243) (lf 139101174472877) (lf 9445872513900345131196) (lf 120955675049996)) (node (lf 14832345229) (lf 128657491853450) (lf 3211569) (lf 140753058660456)) (node (lf 19998818348) (lf 70925010313249) (lf 138551888011388) (lf 19998818348)) (node (lf 11363716799950966136882) (lf 8657903665) (lf 6862963506918730334248) (lf 11363716799950966136882)))) (node (node (node (lf 73733) (lf 4362543129) (lf 16443416757) (lf 16577200160)) (node (lf 14429708439) (lf 17114325167) (lf 8658067521) (lf 140747824168986)) (node (lf 35736342732825) (lf 122609976533143) (lf 3252619) (lf 35736342732825)) (node (lf 7315234829) (lf 128108608643271) (lf 864785696119324716) (lf 7315234829))) (node (node (lf 756688309946753158) (lf 855787295844221082) (lf 16980599003) (lf 76974940848136)) (node (lf 6862900449933387776138) (lf 141300197695649) (lf 3547567) (lf 127555160834096)) (node (lf 8265006124671624773776) (lf 14967070875) (lf 95667176431662) (lf 8265006124671624773776)) (node (lf 131404458762415) (lf 1117020816129425576) (lf 5829873772398985314328) (lf 131404458762415))) (node (node (lf 7527046286980976582794) (lf 68723839311925) (lf 139105067180221) (lf 8117261023746805940236)) (node (lf 10537361549) (lf 126458200121478) (lf 3211553) (lf 17181491328)) (node (lf 97318121824393) (lf 9298154428528259072156) (lf 1116979578335592478) (lf 97318121824393)) (node (lf 106114751733905) (lf 1135037413930401964) (lf 6641602571436743295004) (lf 106114751733905))) (node (node (lf 1728659) (lf 139100905906333) (lf 141304358985967) (lf 15973056524)) (node (lf 1302559) (lf 15906611405) (lf 3391803) (lf 1302559)) (node (lf 401453) (lf 141302345474209) (lf 1144050654123114616) (lf 401453)) (node (lf 93696104730989123072213014) (lf 2056403) (lf 7084387488397454164012) (lf 93696104730989123072213014)))) (node (node (node (lf 11208302727) (lf 12416622745) (lf 2023655) (lf 16577429564)) (node (lf 10805780631) (lf 70922862567473) (lf 8657838145) (lf 13288865824)) (node (lf 10625756967207516225564) (lf 8120885333) (lf 3375485) (lf 10625756967207516225564)) (node (lf 130304007577741) (lf 131407143297191) (lf 1116987275252531244) (lf 130304007577741))) (node (node (lf 900812294652559497) (lf 1548349) (lf 16846250171) (lf 103363220307976)) (node (lf 1286173) (lf 9445602264933595480224) (lf 3293449) (lf 13289095228)) (node (lf 1315106069726691332) (lf 1810525) (lf 116557897359444) (lf 1315106069726691332)) (node (lf 1071961176731410598) (lf 15906726115) (lf 7895918115857467949080) (lf 1071961176731410598))) (node (node (lf 97316510998665) (lf 95509714816837451367415836) (lf 141304224719037) (lf 96766418878476)) (node (lf 121508719730843) (lf 15638012041) (lf 3195173) (lf 15973711964)) (node (lf 128105521225897) (lf 140202833862815) (lf 783718703467708456) (lf 128105521225897)) (node (lf 864788446778294416) (lf 139654017663206) (lf 8264925057125391384604) (lf 864788446778294416))) (node (node (lf 12147990681) (lf 4362592303) (lf 141304358756543) (lf 8117288053041151606810)) (node (lf 122608365609119) (lf 14698586323) (lf 3375425) (lf 122608365609119)) (node (lf 892973) (lf 15772459235) (lf 756690508969213980) (lf 892973)) (node (lf 1515671) (lf 8389599349) (lf 9150593961442522431532) (lf 1515671))))) (node (node (node (node (lf 155655) (lf 1564823) (lf 16712114405) (lf 9127780360)) (node (lf 116560313417874) (lf 12953575599) (lf 70927023841401) (lf 8117414153830718210074)) (node (lf 999903581619609750) (lf 14832804051) (lf 3342685) (lf 999903581619609750)) (node (lf 3288702989) (lf 7315726437) (lf 774711504548495400) (lf 3288702989))) (node (node (lf 9740061028098481635332) (lf 16711622825) (lf 1153058410315284664) (lf 2023646)) (node (lf 12416393353) (lf 106115691421873) (lf 141304224555201) (lf 15973220384)) (node (lf 123705863954577) (lf 8120868889) (lf 3408255) (lf 123705863954577)) (node (lf 1062952877965025420) (lf 8121032805) (lf 1135006071808557108) (lf 1062952877965025420))) (node (node (lf 147337511018500) (lf 33539064504365) (lf 70926889361469) (lf 129751499767816)) (node (lf 51129237069837) (lf 15302492360) (lf 3293453) (lf 15973449788)) (node (lf 15503581351) (lf 12839492374438441811996) (lf 138548129915004) (lf 15503581351)) (node (lf 3288703017) (lf 8389500973) (lf 7084261378811794538524) (lf 3288703017))) (node (node (lf 96766755176584) (lf 106115557138605) (lf 139104664527037) (lf 8117414146134136815628)) (node (lf 121506840682637) (lf 1925339) (lf 3195179) (lf 17181687936)) (node (lf 1044936279962468488) (lf 1144036915530088606) (lf 1135012668542779456) (lf 1044936279962468488)) (node (lf 1466531) (lf 8657936489) (lf 1117002669220626460) (lf 1466531)))) (node (node (node (lf 1335435) (lf 2023575) (lf 16980549845) (lf 12013748250)) (node (lf 10268893319) (lf 12819325087) (lf 70927023808577) (lf 127553684439066)) (node (lf 35736342749209) (lf 16443482325) (lf 3309933) (lf 35736342749209)) (node (lf 59926672416781) (lf 16443580645) (lf 1035920282936459304) (lf 59926672416781))) (node (node (lf 110511187370119) (lf 8254873627) (lf 8389615675) (lf 1949875)) (node (lf 1270031589472165906) (lf 106115557105825) (lf 1157564759124213952) (lf 13288996912)) (node (lf 123708011454621) (lf 14832853147) (lf 86871083409438) (lf 123708011454621)) (node (lf 401455) (lf 136904835899593) (lf 1135012668878323776) (lf 401455))) (node (node (lf 774704907479523466) (lf 68723570860061) (lf 114852675792889672658288700) (lf 6493947545257412608012)) (node (lf 51131384602653) (lf 126458200129735) (lf 3162395) (lf 15570878568)) (node (lf 7046897705) (lf 8265136760400524181660) (lf 1134992877333479452) (lf 7046897705)) (node (lf 97318524493969) (lf 1135037413930598604) (lf 9297870667660967264284) (lf 97318524493969))) (node (node (lf 1812127763) (lf 139101174472861) (lf 9445872513900345000124) (lf 14899314700)) (node (lf 14832607389) (lf 1810637) (lf 3391797) (lf 15973843052)) (node (lf 163831125229612) (lf 141302345490653) (lf 1117015862219309152) (lf 163831125229612)) (node (lf 12685090997) (lf 2007251) (lf 6862999537914772619308) (lf 12685090997)))) (node (node (node (lf 106501) (lf 8120705081) (lf 1040503) (lf 12013928496)) (node (lf 14429642887) (lf 17114325151) (lf 70926889394241) (lf 96767761055776)) (node (lf 53330676293661) (lf 1108007568553951382) (lf 3449251) (lf 53330676293661)) (node (lf 59927477723149) (lf 131407277777095) (lf 109962706681900) (lf 59927477723149))) (node (node (lf 900803498022609030) (lf 1126004373065261234) (lf 16980598971) (lf 84671522357256)) (node (lf 8043492070650799079562) (lf 141300197630113) (lf 3211529) (lf 129754184122416)) (node (lf 8265006124671490523280) (lf 14698569883) (lf 98965711314996) (lf 8265006124671490523280)) (node (lf 104465417232550) (lf 1049465172316979368) (lf 6346382606463792283672) (lf 104465417232550))) (node (node (lf 918828892453707914) (lf 35738221912093) (lf 139105067049149) (lf 6936696424625011425292)) (node (lf 12684861595) (lf 15638012103) (lf 3244321) (lf 14899970140)) (node (lf 128104984289447) (lf 9298167940976408625308) (lf 1134993976845107230) (lf 128104984289447)) (node (lf 864788446912544936) (lf 9298226494919463764140) (lf 6862963500321660567580) (lf 864788446912544936))) (node (node (lf 14161207443) (lf 9298023808194401697948) (lf 141304358985951) (lf 140746884644876)) (node (lf 2214846491) (lf 14832738445) (lf 3277117) (lf 2214846491)) (node (lf 7315267629) (lf 123709958095008) (lf 711652313672171544) (lf 7315267629)) (node (lf 1515699) (lf 2056371) (lf 9297996777246626889772) (lf 1515699)))) (node (node (node (lf 13355786375) (lf 16711622837) (lf 2023639) (lf 1622195)) (node (lf 10268893321) (lf 70922862567457) (lf 141304359002337) (lf 120957017227296)) (node (lf 10625756967207516209176) (lf 5839167513) (lf 3416479) (lf 10625756967207516209176)) (node (lf 130304812884109) (lf 9076870068535266394278) (lf 1135001673762045996) (lf 130304812884109))) (node (node (lf 1155211) (lf 35738222026805) (lf 16846119099) (lf 13288669192)) (node (lf 18143888236557) (lf 9445602264933327044768) (lf 3178765) (lf 120958896275516)) (node (lf 1315106070263595012) (lf 68725987057749) (lf 117657408987222) (lf 1315106070263595012)) (node (lf 1450033) (lf 16846266603) (lf 9150296712871999160344) (lf 1450033))) (node (node (lf 97317584773261) (lf 106115557187757) (lf 141304224653533) (lf 8117360102938608271372)) (node (lf 10805813389) (lf 127556839325832) (lf 3227941) (lf 140752253354076)) (node (lf 128104984289417) (lf 140202699579551) (lf 783720902490964012) (lf 128104984289417)) (node (lf 434227) (lf 131407344877742) (lf 6862999529118679597084) (lf 434227))) (node (node (lf 14295474329) (lf 4362592287) (lf 140204578824415) (lf 96767358402586)) (node (lf 122608365592731) (lf 14430134419) (lf 3408193) (lf 122608365592731)) (node (lf 4094009357) (lf 15369789603) (lf 774704907478728732) (lf 4094009357)) (node (lf 1564851) (lf 8121131093) (lf 7084387492795500675124) (lf 1564851))))) (node (node (node (node (lf 1138823) (lf 2023615) (lf 16712114389) (lf 16577003528)) (node (lf 116560313417880) (lf 12953575583) (lf 70927023841345) (lf 13288816666)) (node (lf 1318945) (lf 1745107) (lf 3318163) (lf 1318945)) (node (lf 7315267629) (lf 15638241507) (lf 783718703803252776) (lf 7315267629))) (node (node (lf 1188963496369373188) (lf 16711622809) (lf 1121531563521933496) (lf 15570722920)) (node (lf 101715631349897) (lf 106115691323553) (lf 141303956119745) (lf 140748226822176)) (node (lf 88521223381137) (lf 14967087323) (lf 3539327) (lf 88521223381137)) (node (lf 129754989961356) (lf 8121032745) (lf 864793392700719162) (lf 129754989961356))) (node (node (lf 147337511141389) (lf 33539064504349) (lf 68727329366109) (lf 15973023752)) (node (lf 51131384569883) (lf 15302557896) (lf 3326221) (lf 140750105870396)) (node (lf 1384489) (lf 139103322218709) (lf 139647641542782) (lf 1384489)) (node (lf 4362477609) (lf 1639378441399468076) (lf 7822131141761518780444) (lf 4362477609))) (node (node (lf 96767761850508) (lf 139101174472885) (lf 139104664395965) (lf 8707709956493916209164)) (node (lf 121508719763613) (lf 1794187) (lf 3309867) (lf 129757942218856)) (node (lf 1044936280432255112) (lf 8657838173) (lf 1144019867797536832) (lf 1044936280432255112)) (node (lf 1466515) (lf 7315726385) (lf 9298167905236374257692) (lf 1466515)))) (node (node (node (lf 89070240874630) (lf 9076653869361316282518) (lf 16443547861) (lf 16577151002)) (node (lf 14429659287) (lf 17114325179) (lf 8658083905) (lf 129752707727386)) (node (lf 53328528793625) (lf 2007253) (lf 3342701) (lf 53328528793625)) (node (lf 4094009357) (lf 16443613413) (lf 1116985076229275688) (lf 4094009357))) (node (node (lf 92919001391241) (lf 94905178124558541550665754) (lf 8523833403) (lf 2023662)) (node (lf 1270046982769180699) (lf 141300197728433) (lf 1157564758855778496) (lf 120958090969136)) (node (lf 7084274890716363292816) (lf 14967070931) (lf 92368641548328) (lf 7084274890716363292816)) (node (lf 385063) (lf 136904835899561) (lf 1144019868133081152) (lf 385063))) (node (node (lf 918820095555379338) (lf 35738221977645) (lf 141304224768189) (lf 6936669403027247153164)) (node (lf 51131384569869) (lf 117661167575174) (lf 3195163) (lf 15839314028)) (node (lf 7046766601) (lf 9298167940976811344028) (lf 864777999202385950) (lf 7046766601)) (node (lf 97318390276241) (lf 1135037413930598572) (lf 6862945485923151052828) (lf 97318390276241))) (node (node (lf 1237139) (lf 103915996946589) (lf 9335178535360133824700) (lf 127552744914956)) (node (lf 121508719730829) (lf 1941709) (lf 3424565) (lf 140753327095916)) (node (lf 19998916652) (lf 123710025212065) (lf 1135030260728823904) (lf 19998916652)) (node (lf 16443220149) (lf 2007219) (lf 7084360466799689891884) (lf 16443220149)))) (node (node (node (lf 73735) (lf 12953526453) (lf 2040055) (lf 16577331248)) (node (lf 1253401) (lf 1581121) (lf 8658034753) (lf 103364830920736)) (node (lf 53330676293657) (lf 1108003719927611542) (lf 3187075) (lf 53330676293657)) (node (lf 103915728511117) (lf 128108608413863) (lf 963864887921655852) (lf 103915728511117))) (node (node (lf 900812294115631238) (lf 9224227824150620029082) (lf 17114816731) (lf 87970057289736)) (node (lf 8043618171440365453450) (lf 7121298999747529801888) (lf 3227913) (lf 15973351472)) (node (lf 15235080355) (lf 16846119067) (lf 102264246198330) (lf 15235080355)) (node (lf 130853696299174) (lf 1117020816129196200) (lf 6862900447727854010392) (lf 130853696299174))) (node (node (lf 148437157003270) (lf 33538661785629) (lf 141304224719085) (lf 87970325725196)) (node (lf 14832345243) (lf 13490512009) (lf 3277089) (lf 127558113624156)) (node (lf 128104447402121) (lf 140202833862871) (lf 1144001176099864606) (lf 128104447402121)) (node (lf 864788446912544912) (lf 1135037413527748780) (lf 7084324429206577840156) (lf 864788446912544912))) (node (node (lf 10537345171) (lf 1564735) (lf 141304358887647) (lf 6936696432321592819738)) (node (lf 122606352326811) (lf 15906480269) (lf 3309885) (lf 122606352326811)) (node (lf 499757) (lf 140752589652128) (lf 1116976280136253464) (lf 499757)) (node (lf 1564857) (lf 1859795) (lf 9150449846254446313516) (lf 1564857)))) (node (node (node (lf 13355901063) (lf 12953526425) (lf 8658034793) (lf 2023622)) (node (lf 88520954929289) (lf 70922862469153) (lf 141304359002305) (lf 14899478560)) (node (lf 88521357631633) (lf 6510272537) (lf 3441021) (lf 88521357631633)) (node (lf 103365905588364) (lf 9076843046387410583718) (lf 1144008873016803372) (lf 103365905588364))) (node (node (lf 1269899) (lf 35738222026797) (lf 9372081034554964132026) (lf 120955406614536)) (node (lf 33537319477275) (lf 9445602263833815416992) (lf 3195149) (lf 14899707964)) (node (lf 11745435815) (lf 1567305453124878364) (lf 123154967126112) (lf 11745435815)) (node (lf 3288719405) (lf 16040943843) (lf 900814493674995736) (lf 3288719405))) (node (node (lf 97317584773257) (lf 103916399665325) (lf 141304224653501) (lf 8707655913298387664908)) (node (lf 12684894365) (lf 1794253) (lf 3309861) (lf 15571075176)) (node (lf 128105521160329) (lf 1144037465621479638) (lf 1116987274916986924) (lf 128105521160329)) (node (lf 483379) (lf 139654017663150) (lf 7084360458003596869660) (lf 483379))) (node (node (lf 98966516727954) (lf 8523358271) (lf 140203773386943) (lf 8117360110635189665818)) (node (lf 855771900802187414) (lf 981902380739747986) (lf 3522881) (lf 855771900802187414)) (node (lf 7315365933) (lf 15504007331) (lf 864776900026302492) (lf 7315365933)) (node (lf 1466535) (lf 8389566517) (lf 1117015866312949856) (lf 1466535))))) (node (node (node (node (lf 1204359) (lf 1368215) (lf 16712114357) (lf 12013633548)) (node (lf 10268893331) (lf 17114341567) (lf 8658083961) (lf 120956614574106)) (node (lf 35736342749213) (lf 16443482325) (lf 3178861) (lf 35736342749213)) (node (lf 33538393350157) (lf 15906676963) (lf 837761899331797032) (lf 33538393350157))) (node (node (lf 1188972292462395396) (lf 1531963) (lf 1153058410315186360) (lf 15839158380)) (node (lf 828750302635278472) (lf 141300197744801) (lf 1157564759124410592) (lf 103365904662576)) (node (lf 106113677893777) (lf 14832853203) (lf 83572548526104) (lf 106113677893777)) (node (lf 1062952877965025420) (lf 128108608659657) (lf 1135009370343440442) (lf 1062952877965025420))) (node (node (lf 1206988891270258692) (lf 68723570860085) (lf 68726792364093) (lf 140746616209416)) (node (lf 33537319477261) (lf 15302557900) (lf 3162383) (lf 14765572188)) (node (lf 3288670217) (lf 139103322218653) (lf 1134990678310223896) (lf 3288670217)) (node (lf 11215908654132681343016) (lf 139104127639781) (lf 8264852999531353325596) (lf 11215908654132681343016))) (node (node (lf 96767761850504) (lf 106115557073053) (lf 139104127525053) (lf 13288701964)) (node (lf 12684861581) (lf 1925259) (lf 3326251) (lf 15973810280)) (node (lf 163831125229612) (lf 6510321697) (lf 136352864755832) (lf 163831125229612)) (node (lf 4094107701) (lf 8657936433) (lf 8264916051025648255006) (lf 4094107701)))) (node (node (node (lf 872488965) (lf 4362543157) (lf 16443547829) (lf 12013797408)) (node (lf 14429642899) (lf 12819226783) (lf 70927023611969) (lf 15973171226)) (node (lf 53330676293663) (lf 122609976631495) (lf 3285391) (lf 53330676293663)) (node (lf 7315365933) (lf 1099008067021611234) (lf 783720902826508332) (lf 7315365933))) (node (node (lf 110511187435657) (lf 138001394393243) (lf 16980599019) (lf 17181335680)) (node (lf 1270046982634954770) (lf 141300197728417) (lf 3318163) (lf 14899609648)) (node (lf 8265006124671624773784) (lf 16846151899) (lf 94567664803884) (lf 8265006124671624773784)) (node (lf 131403519221927) (lf 128108474212521) (lf 1144050654458658936) (lf 131403519221927))) (node (node (lf 918828891648401546) (lf 35738221977629) (lf 139105067180253) (lf 84671790792716)) (node (lf 10805813403) (lf 126457260597382) (lf 3178785) (lf 1949894)) (node (lf 57727649128457) (lf 9298167940976811278492) (lf 1008893187278503966) (lf 57727649128457)) (node (lf 106114751766673) (lf 1067481769849749676) (lf 900812294920142876) (lf 106114751766673))) (node (node (lf 1269907) (lf 139100905971885) (lf 14093889002893577470014) (lf 129751768203276)) (node (lf 8117414157133615939724) (lf 1679501) (lf 3359031) (lf 17181819008)) (node (lf 1417261) (lf 141302345490593) (lf 1144037459983581280) (lf 1417261)) (node (lf 1098981675520925874) (lf 2056419) (lf 9297969755648862617644) (lf 1098981675520925874)))) (node (node (node (lf 10134560903) (lf 12416622761) (lf 2089207) (lf 12617932860)) (node (lf 2214797321) (lf 35738221944865) (lf 70926620958785) (lf 8117414157129253093408)) (node (lf 10625756950164884652056) (lf 1108007568553853078) (lf 3219847) (lf 10625756950164884652056)) (node (lf 130304812916909) (lf 131407143526599) (lf 1008900884195442732) (lf 130304812916909))) (node (node (lf 900812294652502150) (lf 1126003273486450842) (lf 17114816699) (lf 96766150443016)) (node (lf 8043618172539877081226) (lf 9445602264933595545760) (lf 3260681) (lf 140749300564016)) (node (lf 124256760676515) (lf 9224371956933029675162) (lf 105562781081664) (lf 124256760676515)) (node (lf 130854635831471) (lf 16040960235) (lf 7822131139562495524888) (lf 130854635831471))) (node (node (lf 88520417976457) (lf 95509714830349899919622172) (lf 141304224719069) (lf 8117288045344570212364)) (node (lf 103914386186381) (lf 128106595147913) (lf 3326241) (lf 129757136912476)) (node (lf 101716705222793) (lf 123710025162911) (lf 774711504212951080) (lf 101716705222793)) (node (lf 864788446912512144) (lf 140203773485231) (lf 900814493943431196) (lf 864788446912512144))) (node (node (lf 14295441555) (lf 4362592315) (lf 141304358887615) (lf 87971265249306)) (node (lf 122606352326807) (lf 14430150867) (lf 3350935) (lf 122606352326807)) (node (lf 368653) (lf 15504023779) (lf 711654512695427100) (lf 368653)) (node (lf 1515687) (lf 9224480056518695862450) (lf 9298023798844391161900) (lf 1515687)))) (node (node (node (lf 13356032135) (lf 16711688377) (lf 141303956185273) (lf 14765416540)) (node (lf 10805780617) (lf 96718788228421268288241712) (lf 141304358772929) (lf 127554087092256)) (node (lf 123705863954585) (lf 8120885273) (lf 3359103) (lf 123705863954585)) (node (lf 129754989985965) (lf 7047274597) (lf 837768496401563700) (lf 129754989985965))) (node (node (lf 1155085) (lf 35738222026781) (lf 2072701) (lf 14899281928)) (node (lf 51129505521691) (lf 15369674953) (lf 3244301) (lf 127555966140476)) (node (lf 15503532199) (lf 1567320846489067548) (lf 126453502009446) (lf 15503532199)) (node (lf 35737416622121) (lf 16846282987) (lf 6641539521041959993372) (lf 35737416622121))) (node (node (lf 792721505079361672) (lf 139100906021045) (lf 141304224522429) (lf 891816089708101644)) (node (lf 14832378013) (lf 1925325) (lf 3326245) (lf 15839510636)) (node (lf 1044936280432255142) (lf 1008928926708973726) (lf 1008911878976176192) (lf 1044936280432255142)) (node (lf 1482931) (lf 139654017630382) (lf 7084387479601361141788) (lf 1482931))) (node (node (lf 116558702772370) (lf 8523341855) (lf 9445881521099733975230) (lf 999895884634652698)) (node (lf 999887088878043286) (lf 1744981) (lf 3195229) (lf 999887088878043286)) (node (lf 7315234829) (lf 1053968771944571042) (lf 774706006990356510) (lf 7315234829)) (node (lf 1466519) (lf 7852433461) (lf 9127223304) (lf 1466519))))))
set_option maxRecDepth 524288 in
private def p13933 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x43620b847e8213078412e81ee820f0db41a74105802a040602184bd0a2e12cc01240a98a2212d203cc415084d017e05481070a86040402f810504d601e415c41018202041c02f8105021e042403cc10d00be041424e80790495043e08680a905ca0b840ee854a821b041c05485430202041c02f810509460426108852a8203041c02f80a9020a002433f810f021a042408085430a7a0dac1a282b904ca020a087c67f020e017c054810f020a01e42a1826b093a0ae2087c10700be02a40958542821b14a4083c10506bd01e61728361021e0d7202fc0a9020a041c03c805f0449042e28b850880f304340828079053e041c085803b00ca041401e82e501fe0d7404880fd051609d429e85370a8a14d40898115082610b4294852708de1494258856e8217120408581e8820f041401d80650152150c0838079007a041407f8357053e043408886b70942150411685268223120424b810b882a1bea083c10d0a8a01e4082803d011203f41458535085a104c054854304ea081407f81070d6e11bc1b5851f0202148429484f90add041e2408111092d01e608680a900f2041c085821f0ac5042e35b80a9020a0b94109867f06c6042c1af854482170414245835f0836042c2a081110a85084e08285550aa6122c2a884150222096a083c0790d6e043417283610cfe153c2a6848f0aa901e608682e500f20d841254079820a00ec1ff8267090202a4082803d007601941258565020e150c1b5827b01de0984250807b00f208e429a85410a7214cc10983fb0de209fe27581da84cf041412dc03b00ca042a112c5470ac504360548105007604342af80650a86126c10f405f8a86017c2b4410d820a00ec032810c843f041401d8065068e0dd2088c2250df5017e01d802f00bd043e01e8285012203f2086c2930a6d02a605481050076019429e810f022204342934111843e01ec088424b820a00f407f8712821b00ec0828065007a04342b2828501fa024418e853a843f00ec0828065015210fc17282e10a5207761a78100822302a401d810500ca14f421f82e505c20d2429c833b0d59043e054803b020a019429e853709260a4c08781150226149c38885288153041401d811107fe0b94054810503ba0aec14382050d6e10fc170803b043e02e408083510616019421185410906151210fc0a9020a0ae41ba803b01d6019429441dd81521adc10f821d020a077433f803b00ca150429384830a8a0d54116c31f0a750776242856481530444082803b01520ffa080c03d0076196c32580c90cf902a6252849f09021214082803d007601942b285450a8219fc209827f08520fe41b5846f0a3e148c290851b0a3213c412d80ef020214a429a824b03ba02a4116425b8472112c22483c30a5e099c12d85290a6a02fc0ee822c890b0444082803d007603fc1ab848500ca14ec29b8285094a03f42a08089063e149a242c105022200ec10883ff80ca14da14fc03d04fb07e40fa80fc842300f42b04111820a00ec08886b7090a08442af80650a8908461ff8564822312041ff8491020a00f401d80650aca157c2a2841308521c5413e846f0a4e147c08882110a4214a427c80ef04720a7a38ac5450852104c01e81050076022407e8275051614d4388846f03ba090429485230a3613c4116865b817602fc32d4711807a022407e82750a8a15bc209842908de13e4290851e87ff124414a8105007a00ec078827b0e221204032810b020e03bc11c807900f614cc29c820f07fe076c275829e8e231244082837489231c441b584910d6d1c4638887138cfe1596082803b0ac919fe01e80f30cfd1c46082803d0076157c07f836b00ca1adc24285448adf00f4044807901fa14cc14582850a6a1bc429b456d861201fa2b2c0650a55158614282bb03f203f2289c09105ee0c521afc03b00c90a4e082803d0016001408780ff06b60a4c07e835f0a7a0454293410f8a56043c29e410b8a56042c29344ed8a2613b22a3c56d022a151a147c28f03650d1e1a381078a52041c29544978a6e1504245854485230f9c375423185220f6a0f4c5610462125a0edc1db03d1041e083853682570d1c095803d00761c422afc03d06b203fa24bc565092e15ba244c40908d508c6244848b0abd040601e81e1046103fe07f8203020113f625e84fb8a2e1342258c4b109f908c61408230873b0ddc1ce44eb89f6146c275471184d603ba32ec1df03dd06de0bb81790cb906d60da8201036d1c1e19580b2811b106c04682f7062513be20a84030e110a860f08230844710541114279881611b20f8c279054207c427784f8857b105438342b9857a07d415c422384461014212470f81be0c241a5470d81b60132385c07b009b00ec026457185e603a4026456b80760bbc02745618ae215ac247856082cb0234053416182c207dc0b24709844610921afc089010e0d7c172800c8e0f0894212470588061082270c51509c11c0e26085018a1e1402380c01109cb053401344af895e139226ec50509b9138e28b84e28dff0cc417446fd8026136c02146fb8802108a37cc15b00690886110815e8def136428b84b289df148427746f589c2145425d44c78a2a131a04ec09d04191bce28a84ca89b704e425f851109b501d603a800c87370bbc161413f827e0e6a0acc08d0625054e0ac815304191bc6107823b053d) (q (ReplayFast.packedGroup 6 0x154435d80030d2a198406486390a2a196e007849b802a126a32bc0b7044e194e0bf816d0dea0112328c01f0419154608985510cc11936178846106160d42325c3b70adf00f437f456186a202d41afc28b06bd154e2b083f68aa3000c34a86b900a202e405d86810656145c037849f85aa0c2403f80830112086405340e3812e1462028c2d50aa2000c34a82d50c72127c28a40038006038c2a980510d4e0bd42b78639028e004400a80270966138c029800301c6154c02886a702de14e22b7c057009915961db82e880a30bd402d819900a1154e2a9856f0ac9104603e841100fd08d621982348aa7154c04f8661000615bc2a982ed05860e341c086bf01c6192c02e80390066055c003865d00f9192e353818302921bf2324c3bb07720fda2f0c07d00fe15c6208865c8adf154c16a86b88ad30e24285455f85da0ba22a9c55f0aa61596001856385da0e24161456180e20bf22afc6b905a6154a2aac183028e129612584a5043d0f1e1768387071a0afc2668351078e0ba22a9c6bf0cc218e40078015029a009c25984a10c7205dc125453386660fda26dc461099a0ba21e1c4a50495038e06d80e28063054401840e38cc20f0c07180b900061ae429986a709b61b0a2a7c2f10a6f116c1e544db80360bb416a812b05861afc1c080130292136c02345338786148602e809f04d50f0e06d83c289cb016c0cc856a88d312ec02343c38d7218e4330800f01c602e400180470d86130c25f84af015219841db8015001e0f0c1ed839309ca1afa1e1c1a902d1048e17b831281c7036c07140a5876e0f3a04ec0a50139048618a804081c705dc3304003800619842a786bd0d721b0c02d86a701c61b041f383e50a6e1b1435f8123024211d41c983c3077e0f62135c2d5003600ca109c21308ea14ca071c0030cc200ec30b861905e6038c13586c30a42048c35e8325020e0d2c174840b077e108c23482f706bb11d41ae426b80061984361826b0d79154600a86388a9f000c33082ef0e19153621f83c48a970e4c165454780ae1c322a2c38107060e6c16986be8a870b0429ec40d071d14ee04682cc8a7306ac0b44521800611fc330451180fe103c10c865c84c30bbc02640038d82144435d82610d8605fc07886b90d7a03d434080c3008a12ec29084c70de61a9c05583e707ca000c36286bf00aa11d41c981a907bd098628886bb0d8205fc29c804504c21af229cc6c10a221aec36186b90d7a14dc35382610a4114de1f383e50d8a1afc23a8213072614ce17183d88a43130428084c3022205fc29083c506820bfc1c085330a6b0e0c35f453385a60b12130c0b904c11486220852106de1b12292c30507ed10de06784368a470cc41094521887e110436282b30a3f11d4255451b80360b5401a4519802a0092130c0c304c21a0228bc06f0165145631c8513801e0102288c6bd0a1f0db419283628a170bac18482c68a130b4c08940a18316092a04cc0990142083221bc06f00fd05ae0d5816a851b10dc14682328a0b0e4c167415182a2055c10644f785d60b0a27ac171036d09de13b86f086bf07841af44e789ee139a26fc4f709bd136628b84d885f7141427a410f8076043a047c2fb011d0e7620c839c8a0f105438244ef882a1c22058c03d016102d601e80b4816f00f405b423783c208da059c03d0165014601d805080a700ec029404b8076012a212c4150849108620a8420827f106409f413783c604da027c03b009d056620d81588627106c189431788360c5a1d6c3ad09dd13fe1c883f6899b0ca426644fb870a0e2c1fb44f985b60b0a278c01709e113ce0bf8042854b0a940d881d689e3006410644eb82fe011226bc40908d1135604b83670235133e15a8215043a01f2266c32707ed132e077857a82bb057410643c389560f0c25644c58a2e1332240c48109a912f625e80c5019619da25ec69b017a1a1a25bc4d50902009225ac4fb09fd12c625886530c9a02fc33144b1896202ec064868289631a5c0618674894b12cc250c5170979098601e826086430c841a04435886a04321ffc29707fd08d60f0828b0469127e007849b897a145c24bc4b3012e0092249c493018e02f406586508927124c06680c50c91124e32b80c10cf1124617b842286d30da419f431d852a0c72135c27504d5123e17b83f684b7096c2f0448b81a201bc0414485845218ca241c2d90225120628784b688ff00ec2b8447d860e0c04211446f89820aec08d44498836144a119c1e1046510b62658515099d041e1928106885313dc26b442785d2108e1df83bd07ed104e14b811887ff068c2c8421386de084a1fdc47d06c10fe60d5858e87c311d41ee43c3880211b21b1c2eb0e1d0d7e219823286ab087415a434789c2141a1a2c09f00650cee17f8340863f143c279431d8452095a18ac4f709890aee28784d4854f145c27f429388360c52143c22902d509d6192847504e909ee192827586d60d82135c36d05e6038c192836106960d3c23d840b08d1099e065833e84cb00f4037870684c301bc19880b284b717dc02485aa8497003c021422d8836105c1b142258836105c1ae421f801e009a109c47506c1084600d82d5059d07be0d983e083d30a9c158820c83bb07940f1800c82570e4c16982ce822b0574051803682270bac18482c082231414285410f85de014a047c08f0625) (ReplayFast.packedGroup 6 0x177a07dc32501f51cae23d843c8e530bcc07483508caf034432b47278dee0f94336472583ca077c0404561800202aa04dc0e7009501b604d806d00fd02d606980b4822b05e40b4405185ae045402882ce882702f4209439582720e541e2431f89160344179832b0d4e0c7c2b04723817e0cf2390c32b06a11976198865c8e3f0a1415a46618656198238ec0c3067d0f4616e82e307a118e620c82d08a6707940f080b48a3b0e041e5449f866a14ca1e9c2dd05c60f4a1d8c4190761041e178846701ca041a12cc17b04b110b605f842c848b127c089417182e2147211fc245047d08ce11983a88bdf02fc31c447986de11e202dc05b0bdd148e07a85228d4f0bcc35343a985de0b1a047c41b011d0dde23382f1032e0f420ecc05d055607620dcc283037108c6233871683d708c41ec413f86ee0ea409f4099813207aa132c0d504c91c6e16a82c28e330ca433e4717865603641a846f981ce0132340c2d90df1158617980e900de0cac2b08680880b10142104715829a1b02067c331019d1c4e17682c68e2312fc05486fe8e1f0b541604027828e05c400a8011004d197603780b6804f009c28ec4b309c614e2276c4c309ba12c609c83810a15124e17a805287af0f5c174444b892612c20edc44b03b6147214fc29f0112029a0edc4ed03b515b601e870e85130a241ee403181ee03e40184513801215b2203c00f002a144c0134361898612bc0b4411d823a04a41b0421b8436101c32e431f84de0d4212cc0c10452011c12c831f09811c3e14482a08e1b101415e447988f203e41b045e181d21782385c0c90089119623283f68e130344026470388461bc20dfc023037e015226ac29701961352328c01b059d18e607980ac8bf70abc2fbc0dd026517be0708195009502be11480c5015d17b63818044815702fc05545eb85b20b0a2eac4cd0691048619f81210a050d4e1a98044803b007432845d385de0b02269c18d00890ade31c84d2843b087415b44e1840607d40534101802a003c080416789c2059a2e8c1cf0571095617582c684a70634021424f81d60212124c2f301da014a03bc077001909161298255049217ea0c2c185047e174411d85d4847f061411f82450bd906162e985eb049e17c20c0c1850301022e04585f70bde08ec2f9408b811617c412385ec8117090412885ea810f022c043800c8d53037c18480828ccb077c0f28082869b117c1a641858316060c0c686a8830306140c086648e0f0b8c382c419082e0f6237fc015004d1bee00e82ce874f0e9c1ce43538e060cf21a6c34d05ba0d4a33fc0bb0316011209ec033006a04f411041d585560752218c0a303d707ac03e403180ba00c21eac2f50cfd0f361e682df07a910be217843105d11bde16b801b0a090eb617582e884470eb411182c489df12b4255840109dd1bd61db83d08de30c9417446c3802613ca360c1910d7f0e0c37e46bd88ea0f7a145c28b0a2d1aee171834a8d730dac1ae46a781d2014a34ac30d0a491a0606885168c7302a40714619801e185e0648040819f033c07a8516876310541d8454587120292286c2b303b1137e02d870c872b137c286420182ee1bf20e4c377059d03ee1b5834e80a30e541064003839218e435c801b00a203ec05c803b00061a5430b861905de0b54089839b05821aec2068305017e1a04037800d06f604dc1fb8201066a1542264c007006d125e198810282d705cc00a816b035612bc26480548393014417781c889230edc1ee41c98006008402880fb017209840e480668717103c32e41c980061a5400a8011092e014407d80b9021e0664360826100221ae42a281c902de185c30c84d90272053436186bf05a60e4c1cd82c105960f6c1c584908d2f1bdc09c46498c920f3a331c37707ed1446197832d0cf903ee02882ef01f61af2119c06f0a22122a07dc23301f505061bb8141026d158e16c8562896f044c18480e90cc611fa119c0510076185c30c86b900360b5416782cd07360b041bb830f081a0fdc19782e9077e1b0a07dc00301f60144033804d08fe034435d868100061a540798639002a12da07dc05100761a5c068806f0662145c05a80fb046610e4174469780a21a5c02c86b905aa09ac38582c08d2f1a0400186950c7203cc34b86b905a6044c16080970d760bfc1b38117096a0cf234bc639002a000c34a80f300a2185c30c86970d7612de1b38097085a045c00084b68d2f00ec08983090a160c9407483c705d20d441bc84088d0702d41af80b285170a2c05a467f80b206640274333866a0ccc33ec387071a0fda1bec14106fa04da33cc2d5022519d6184850b00fe020c20780a30cb9198e017807e8123024418b415d82aa0572204c409071d198606a865780de02d22a8c2e9016a10e4119451389661284289453580e20c3c17e45158c920ba2028c6610026145433080030d2a154435d80c900821304280805100061a541b382ed05820bfc19e405180061a5435d80c900a21ae228ac66100261452216c0f3015610b408b45158d72145400d85510d76000c34a83670cc2032436080510082130415d866300de195c0788117012a00cc01b8065028a06440ad85350df9195e35d80030d2a032435e83310cad198e2608501057612ec37985510d76000c34a83670cc2032434080ef01e602ac19e811700d20bfc04a807e8a2b))) (q (ReplayFast.packedGroup 6 0x1ec340402b87da07f40f981e303be07940898309092e142c33c82d9010600bc01583a7084a18941d0807480ab184c25b8055011603d4310408b8c2612dc02a816307e60fb430086250c16003c354861f0082188404582ed02ee0d8431581a90a8a0edc0cb83e108d61ce2045c163001e187c02084c305f6030c01f83f307da189c38b8273000611b4223831d0c4e000c01f871703c2077c0d2808a84e7058c00780410982140406181e103be079415580dd04e6020c05bc43f067501560b186010c4a02dc02a85090c350156307860b01e6005430f86190976130430d84c70a020e2402a86210c4e06a41b4862b08ee18ba05bc601002a183c0fd81ff016e03c408186650c3e186425d84c700aa06a430d82d30c56152c1c9835a896f12dc30940b783c2079405b83310c410e8629f83a10a8112de0b18601078700540bb83c30e01058e303861b0e76058c0b7810f096e16ac2d3c175000512de30787250c0207ec0f981ff03c2182c07e80f301ce029c2da800282c71cec0b184b70c3d058e2d3810f01ce1c94300810f03fa07cc0f080030be6189c1c481630c4a05342e585e88be7000c19c83f307da07841e0844708da17cc2e5c22901a2182a2d3c3390e760fcc1f681fb03fe06540cc846d0b4e0124001860f0c4e02c406584470c1603f42e545a787e60ce41f6846d05de07840018627088e169c11487090c151c5e0c886068e0709c409945a38b4608ec2d345e385a6152c16f83bf05820b0c17b84fa885b0e3421645cf8bc60e942e746fb86621c82362c1770ce11aee05f86c48b9703cc2e541b782e606da251c4a30571012e0cf804a82f70bd41e5416782f6059a0e7c47f039e1a9a28ac193088e090a214c5030852045a190c3210e39139e1b284410e3911be0cf810e884319f428543c9864a0bcc01d80e90a160c241e4834b0e520dac21784d687eb1084283840107950fbe30c80c908dd0dee16f86ba804700440114357861a0ea21a3c37b026d02461ab8090866f0fd41f783368217042c1e2431780221c0a164c3c5068e05b2049c08f001a0b2404983168337039c0cd442d8a22145215bc4e70a05000605f842d01e6000415b81168cb702a4137c011029a1bfa038c26f00e1101e0a684068ab70edc2af45598cb61862211c4230e8507060e081c3037a15620e0c5570382156a103c1f7040e029a224c2ed08911a0616a801b006d177e17585de84670344119428b80de0a2a29ac32d0a69057607c815c8aa300f42a8435386ce0d4a21bc30509f50d8e177801b00b21a042fa411f86560c241328363023e10da028c01b00a114ee29d82c48d8b03cc2e343b9872e0ee220fc2d3083d1a5e00886970dfd0e3e1fa838e8ceb07ac0d9443587b207ac21a4663853a1b12082c00f02fe0412091c6fb024504b604f80dd0259198606684d28bf303740d340b5866a02d22fac71b05aa006c0e4824c848b01bc12245df80de03541848675047f08fc38b43c98752043c1e483508bbb0cc420a437985860b042068379071d0eee1dd801b0e1e112417b82cc8bb7006c167813f0069147e1b7851e8a7b0cb419782e308ea1bd41e783d908aa198a23ec47d0e85097e22e86f4849b1c6c29e870e848701142618111078908fe075806f04be198211ec0db00ae09820c2c185047e090c2ed823d0bb9090e12682430bbd12662fa84990bf10ee61dc837e889319f438d435d864a0d7422482748e870bac378474185e2116c37a473f81b6019a020c0c30081139e273816c81eb0cc40f081e501e91cf61db82f10de11aa60ef81e50d511cee17784de894b05dc252454785da151a1c4c2ed07120b4c16140f581ea02da39cc2ed07120f2a39bc1b30e6d16ae06b80b08b4b039c08745a18b42169412385aa8e6f06ac2c24735861209fa392c03b04ed14ce17f83810751125e1848724816307ec0ff81e103ca02c424b85328bc303c432e45b58452025c2da44b78d4e07940ca84b703e607fc0f280a70bc10d6e1ad83de8e670bc42b2466583c2198213fc0e90cc909de00d81dc841f083c11d827f04ed153607382608337066c24943ad80fe08640414349870215341a4422f8612142c17580eb064a14d41d6835106f2114a05ac06f045e02d232fc0cb0cbd01c60388082879b0bb41c482c7060a0f32398c0eb02260f1e1e3850a8e330c9c38c472180de02d2156c2ad03ad197e22383428c9b03441304649870204e204dc1950135154e0be868688cb05d432f445388a6119228bc30300e201fa136c043098612bc343408184da0202231c2f10c9a0d442278552879b065c1e684630c91126e24d8040815703cc055425f84be020a106c1af04191056069851685470a8c27843b5883210541da420d83620832381c14d02710d7e132866106be1c0a35ec145080d13f627e80408d0f08a40b643f1819a0304343410d8726152c37d83d903d60c4c1f8810c85a3007418882d088d305fc125441f8726107c37d846902a51416061840688ef0e4c35e441f872614141da86fb003e107c1068469836211dc1ef4167845203040b3846886d3032422083688e07035439043fb8176045a1a6c0eb06990db60e0858e82bb0db419283fa8073057404e8038867f111c062833e85330a64352445788ae1c0a21cc439046d0596047808300fe08640b2472f84de0212396c229017a) (q (ReplayFast.packedGroup 6 0xbb432586dc816f1cf40ce8556801700cc1db873d064a002c07780090ada0e341c380b7089e1caa09ec0150aa903be005873d00120edc382849107b611ec1cb838d016d002e39e800b00120edc38282f10796118422783b9016f0c941fb830f06020bf2046c015094901ce336841d0ce500f637b81ae805702dc33c802a805b03cc35d80490bcd00ae05b802b0e4a0762015c15f016e1bdc01586250daa19b40e382ed0e1e000c17f818d06a500ae01e80b70dee006c03982d5005a071c02a802b03560774032813d0a6100b605b82ed0e1e006c16a82cd05ee077c00f871b0dee01cc22580ef030a1c34046802d00ca0702016c02b0b9e0c0c0168528830b000c05b82d503be006c16682ed0e360e1c387807304d61a0403281b1039a074401586f5030a10cc081403d876e02dc01e801b05da07740e4855e82bf01cc34d860f0c2202dc00d83b705da1c3c38d82d503b2057c17f8387059a19540e382d10206000c26984c10a020cf41a08365087e1a9434e841108ea08b4197856d0879076601d81d905aa077c15241d9876e0bd401d82e907aa1bdc00d870f05aa0be410b82cc83931c6c16a81df0665071e05b86f7003601cc176870f0e360b541c382cd003e077c08183bb00ca09ac0e0c2210a3505a61be836882bf0bb4212871a816f158c05b411d83ee0ad205bc0b7023a1aac36583b707d21b2436882ed08ea1174218411d816e01cc2d380030d561b2c34c8297029206ac0e384e909c605a205bc07307aa041c05b8033032e199c34286990d8e004c0618367024210fc17686f4816f041c1ea80b70cce000c342801304d9041e1db82ed0ade1b2205bc17708c901ce2a382ed0ac602dc03982d500361c3c0e482cd003e077c18087330a4207e4083815d033a04740d9844903e6184c0af81c0823b113c0ce86f480e702dc2b180730d561b2c30d861d03b210641e3837108b60e3415881e4816f158c03980b705aa007c08e809f03e6057c3404217803e07e6046868102be07e4189411d85da1c6c38782d500360b341c381df02060bdc00f8563013e0d14340815f03f2085c18982a50a2211ec08e8252816f01cc35586670d8e004c0c18043098214042b186cb05da1b243258685018602dc0ecc3e90da102de17683b708ea0b3c05b8712835f0b54135851b003e0882039c2ed00ba00ac29086670c3a004c0bb81af0c961a140ec81970a5e01ca0ecc043098612bc0eac687000506be29086c882af10fc03a407380ba0bb40cb83bb03aa076405281af02ae0d1c039433b876e0cec17441b182ae0d742b8871280e706c4106867d09e201cc006434f832e0d3a118c309046111c6062864e88db06743a0442f81860c82163c2c7085e1a52235c14d0a0911461b2871c816f02dc1e5435381920d4a1b4c03d06d110ee33a83da88630b3c1e54425807a0ccc17442998532000a205c4250816190214cc29b05321a4a1d1c58907461632205c425029218da1d4c2f5075205ec205842f08d510960a3814d0d610d7e06186328527027c149415582aa0d7a1e3c2f108b60f1c1b8838d070e0afc2ea42b1860219f423884a709560ac4212442d89de14320b1c16306a1109e21884f083ab065c0ea4017837601540ad83b5002d0a4e1ce827501be145c07b829288330edc2a7441788aa0f2a208c3b707c102261c08088881b0b7419684fb0bd510160798229017a02b21ccc14d0d2d08b619783bf05d1082e299865e840b082c10280fd04590dee01d8398844b0c9411282f300761bc407481e306f50f1e1db8536809b0164026429b878e1adc14d800287fb063c223810a84cf111c13343f381a201bc145855087db0bfc39143d38e0e08921abc3a906ae14921e3c2970cc50eee0cb84510de90e9e22584ca846f10ec11b43a1832a1692124c19504910e7619286b88733044c07483c6872b11d41ec4379870213e21bbc2290e1219da1b6c0610af50da6037800c8213150c1614103881a123a059c0e90d4e0cac040408985fe0b12040c06f0cae02cc145810301020224208810900f90b7e16a82df0add0d8e06a832b00de0a2c179855084630bc4118835e86bb085c1c541db87fa076a1adc2690ba10b4625e800283ff07fc168434f85da151216fc2df07750cee16e853c85a307e4168431d83320d8a185c36b06b904e628e813883df10641028209082e07ba183c17907290c0e176842c85cb0b7c1bc42d7807a0cac39942cf82860e741ec42cb86da160a0e2c5e9038a17c2152c0f505da0b0a13bc1b107c1098e169854a842b085413182b484e70c941a74253801201f211fc27d0e3d050e1ec814307b907d6009825283cb0bb416041e386060c2c21341c985d61c3c18083070e36006c16a82e50652077c13b81c907ed0786283840504a9077e20d84190595058e38c83d2810307e40fa810280ff020403f415585d60c2411f40f58a22156a06bc0d7032a043a04ec1990925022e17785f4802f056c02e82a5002d01ee00d82d7006d00e60378682803f007c1cc82ce806b010c32d84be80670edc1bb40198af207142be40178066006400b8038806700cc01a8155013901d6159851e80ab184c02a802b80ea00ac3054075807a09dc30d402b82c605dc009802b0c3e0fb40f980c3008e130c26e862b0c3609dc37b82d505c2189416182c10702109409c81450b9e) (ReplayFast.packedGroup 6 0x27c176805104221a0409f871a80a30024367403382ea00cc35b80510d690236175834904a9014630a86130d56027c0284033806619c433787270ccd014637b847500360dbc16a8681059a007c277831103d1013e1578182806700cc37686ef0da21bdc1f286e8806700cc375817500661b3c02786790db1013e0278003055e0dbc315801b011a027c06e812f01ee03e402881270dcd013e0c580cd088e0114260850106820bfc04f82d504220b1409f8680806705d405280330dae0a4c37b82d504220bac1cb8108806702940ba8033003611d416a8211059a0e5c0aa815d05d613dc02782c105ce0efc0ee80ee806700cc157851f08be1b1a019c0330006062c09280448067148c1498032824b130c25785230aa61a12052c17508ea0dbc0bd86f7014a0abc015851f09de116415e8680814b05d40bd86f70036148c23a836f07a6000c0c381250c4e1a3416a82cd0622007c0f481a3014a13bc11481c4824b000c2238187067205d4291803302f61bdc02284c10a02068c0c2842f05aa16f42eb81250b2506161f2868a82f71b34291818b02f60abc28f843f0d0a030c02284c10a0210bc1a082ff013e037439785b28307027c2fb417b83160ce4291800300661a1402284c3095e06ac1434175820e0024370416787061a5a0afc6f70dc905561f286d50dee1b620a4c24504c904362f1810c82870c241758154816f015c05b413987d60e3a05bc2ef0e1e1c6c01e80b6826b025c080412981e6104a093c18b02921afa091c2d30726048c1314107820e1b2437086230c420e4c2f182d3003e10ea083c6af0dbe0f9436e410380121b9c1f486b4814b10e405240f5865e103200bc2d9002d03be20d8102818b0f040db40c182f20b2205bc2bf0bb502be16581c3037a1612035c06b092a12342d740a5851a0a24150408d883618e2035c5a9090e16b2027c14303660f72021c5a10b460904128859e8067000c1f884710cd100ae23a836f0959002e2d885c506461722004c00b001200ec015873d0d9100ae004819b001600ac31d8033004e1aaa005c00b076e002402181ef00931cd41bd404383760154052400b87120234015806b0c7a002401d82f50aca000c02181610816002c31980c50006013c11b84850091002e0058043805601ac3008009008618fa035c009033601aa024c58700921732035c0b7015e002401d83b703de030403580f5075102be077802b016e102c004803b05ea159419b80090056013c06083b703de05bc008803b0dfe12cc05784d90c9103be05b800b801200ec17a85650662188400580088183009c02a40b78012066c019c009037601540cc8003008600cc2b584e501fe0dcc36986890d3a05d41b3802c814b00ec17a85650e7a0edc0cc86f50e0a1d0426d8397086902360cd800880870bd41db803b05d208b40cc8705008500ce00481990065013e17a84930e7e013a021c33b008501ae1db870500760bd42b2832d045a104423a83d902860e5c0d983f705061154254840302f5010e1e7848907a100ce068849280170edc382803b05ea159421283a900d60e5c1bf81350875002600585690056002431d8667006604f435540338012002c015834f0cce18ec00181f50982140425f80a900221b1c3338003019a041c34283b70e7210fc19085188017002401586670d9618ec176814d06f20802004c3890056002402186070c621824336814d001600cc0b080630119002e00181750056010c318866d029a0024015800b02c202dc335400b8c12181c005866a8087002401580430066102c0b0806300660edc0f7808d03f607f439b8054811b14b43984043801200ac001818d011a102c0b08063016e14b43998329064e010c36e83e908da1b8a021c61500850236004802b076e06ec02a87050016023436e814d0c7d0236015800905ae000c052808d0c650296001818d002603042768046811b063400984b109ba12e437f40438c261082004c02b0012010c31880270cb1010e015800902c2102c1db801305da018c04680a5008618f431b86330306030c02085830af2130c13884dd0271010e00980ef0d5a060c0d58361008503be09e85050cf502be17682c7079502361db802b0012058420580630a5a157c176808d0c02190430280ae811b00ac004840b011902be2128589076e0e8c1e5839f080206142c540a5801200ac0b08063081605dc0ce85828133037404c403588861142004c3b703760154382803505da02bc0b780a5070e0e3433580f50a2200240ba800304be0eec03983f507ee159c18780ee815f00d4176802b0c6219b40a68011076e1c14057856f0c9e04a409386fe82530bb40dd8055076e065c12f80a500e60fd42ae80f4824f12cc27181d4815f00d4335406b85da057a01ac02b006a05dc31e82ed0c82004c1db87050376015402184c309ba12bc31f856f0c66030c03580f50c9202bc001819704be14bc2a4864707ea01840948127074a1262057c48502d901ae06180130086130428084bb0de6130c17d85ff0c0606ec1db80a50796065c21f8003015e059c12c82290e3a101403581ad03ce095c1b281f0806b05dc01a40ef857e0bf201ac0ef002600d20c2c397093d057e2128417093d03be0bb86d50026010c260850105da0404077868b01861b742ac83210d3e10fc03a86f50dd2065c221800281df)))) (q (q (ReplayFast.packedGroup 6 0x26e177809e81130d9c033863704c2025c05c80e701a2000c07a867a8023003400880890cd201642b5831d0d8d0226008800d011219bc02c856b063a1b32044c011011201642b5809b063a19341b381930005022600680110cd60034338860900aa022433382d505ca0294051c2d500360b3418880a2814b19b4049c3e30ce50226006867100f700fc333401180221b5c008800d0cde190c04b82ef06ce000434680d7016e1b7a008c00d0112003403d80a501261b1c049800d0cce0e84008409380f6003401f8093014b18f4318836705de0e8400180b7014a18ca049c0930daa19a41d08003031e04b2049c0e305de02ac05c809281570bbc1b38097002a0e8400180b7015603d60798429067d02ae055868a81c719b4056c14d070605e434b40ab87061c041fe84b280f7003433586d30c7e0d9c04b807b00021a22049c0530196065400140898c8a19c436c8367012e01ec000868e80f7035c008c011000501a605d8097001e13f40b44057801e126a01fc05501ed00de37b86c6802701a4347400d807e01ec00686b300ae004c36b815d0d99004e34680130dd60ce41b3861700fe1b34260809505aa006c280826b006e0b9436f87230396088c1f0832306ea17f202bc0570d9901fe079810909a205a2034c0f306ce042436784d101f21a02006c07b007e003403485df0a1605741c086cb0d8605fc25d86f3098612bc26e811100261a1407980bb0aa602b437e813b0456052c1e283e303b501a636a801303221b0c1c184c3022213742578201078a05b409d814b07c610ac0cb400d819213ac07184c30976130426e84af0de60aec0bf8089000603d400686cb01920d9c1c182430882111403f8684801b0b5400d8211059a0b941cb837d049a0b84006809300d202ac345811503520f8c1f0869081eb05fc02b816d044e1bec36440898982140406480890a2a0b541c186ca81c71b9c1c180e30db2057436740e38d86130415d84c3095e137425d819106ce0324121851508821114001807f0d1e05b411386fb0dc101fe06486f3002603cc2f78119041e04ea03dc03f00f61bac37b86cc80f700fc03d86b50dee1aaa03dc03f00aa038c361815b0906025403d84c3098212bc28086c702fe0b640ad803700f60ed426483670112000c0aa86c9022a05b40d4822703a61bec03f83ed0d09038e361815b05b2015407183b50dee120c26082bb0a021b1c07186f705b20d9c064808902d2045c00180f10d9203d420a86848113031c1b3808881c70b64241862d0db21b0c1b380c909820aec280811702d203c434786e101ea1054001808981121452053c0bb0d1900fe01f8061014e038c35986370e2a1ac2071c03f00c2038c3218641070605fc00986c30402130c0a2811109ba12bc1f183c5027604540b68647048e06a4156800281c7003c2ac81050a160e0407184b30942136423486e502ee0c5a082c6d70e2a1b52053c055014e1ad435986370c2a025c23486ab098200141c985e305761ab41b380c903321abc0b48117072a19ec07885dd0535029e05385090c761b3404b8104814f029c36c80f70d8d029e0d680f70c7605dc00a8097033218641b08295097e06a405341ad81920d9c01f86c50dd61914125809709821b8432982bb044e05a408b85e10d1d029e05381d683370d9c068811f03360bd400180cb0bb206b41b941af86aa085403e411d8b2204742c741ad833602da0d3c0bf0192193a0cfc0f30d11067611c8051034e0e9a0ccc09706ce0fba0cbc24703b5004622380cb06ce004407184b3054e0ff4299834283271b340528684831b0e0c008814d060d02060688080830f06ec08341818376060208fc19b06c5035608f80d48307080c0ff417d819e1a320bdc38d061a1c4a0bac447085e0092023c193008d04760dc82830239029e05481450045021e04380a682c703c407982650c9d05460398574825b0e0c1cc40f9812a05a2018c1bb00aa00c204fc2d90bd610dc2e9403180ba0aac09680dd013e03e40a8803080570aac03a802b02c6116415e416981e60fea0b1c15f055601d41b7870282a3001c21340a387c209dc106815101461a020afc2b308ea0dbc216415d85d617d204dc0590135055615482a282930b5400d803300ba0d120a0c01b05aa14ea02bc057042101de16a801b042200ec1cd85d3027e00dc0a08076821b06ec08641238726178c1ca8106811f0c94102836b073a09d423a8311061e03f422b828509550016175812b04c60b4c002841b058211f40914083870e020c266808f08c5035606a8148825f08dc21c82e881cb0bac0cb846701ca058a093c473095504961d884ff076502960be80a4821b0bbc2b586f9033d042625084c50ac2185a044c0890cbd020e38983ad0716020a081c3050a6903de08182d303be03da081c2d304c60e4c0ef8311061e178c1ec81eb08f6054c27d83b281ef0b4c20f810c814b029413340ef85a60e6c1c285d305de00ec1318123045a03ba05bc33107e5029611482b680af006c0b44051830e0624337404b85020a1432e40338096158c08180328097012c3598051009600cc14883e902bd0146366804b809600cc02b83e300a21ad202bc04b0d55014637b86b0809f17b4273404b87ce00ce01985470066012c05b86d0809705d41b7803300ae013c019805701b6012a019c0330012) (q (ReplayFast.packedGroup 6 0x101a009c013001a010a009c0230016003400882ed0ce21b6400986cf05aa1c6c09f86508047003433c86ce8003025c1b3800080230044006800b023e034436c809d0d6a06d40d5819a8023003400880230ce219142ac86d8804708c4005401180160034011862d0c5600443674023801a1b82008c2ed05bd0036004800b801a002c0dd86eb005e0a5400886d900460d9c00186e10052014c037804b01a2133a014c6eb0006111c0c48367037601940144011805e003400581bb00220ae401b82f301d21a9c01c823f0dc203ec24e827a80730cac037828b035d00de006800b002200bc14a81bb00ca1bac0018189034606ac08e4011805e0034005801105e603b43538269030e0a4407d86ee80230034375800b0ce2062c01b80110d1d00de006800b006e0132017c00d0dd6002c01e8003052e062402886d906ce032c22386e1005e096c01c805380c21a3a01cc33101a200e2028c00d0016013401782f3001600f40018297001a014434780f3017a1b841b580e90b8609cc11a872c80a300bc01e8362805f002c01e8003052e06ec032802e807b00340058023007a013614886ee8047003400581bb0db2008c347804d01ce09840218066809b00341b3800b037619c4032807f00d21b3c04a826b0c89008e00686eb0db2002c01186e10662105439080f1044e05ac322804380ee1b3a011c00d0dd6002c0dd867100ca062c0648022807b117c021803d05e603b407d403d801a00dc34786eb001619c40c580118cfe0044261403788be036401b82eb01f500de00686eb001606ec05981b502e6068403283f8805f06ec036402d851e0f7a011c0d3034215ea008c4af0a71003600581bb005e0044033800d0006008c326856b02de00b41b3803709a2131401e84050d1900f615384470416042a01bc36709aa04a4319402d8c3e1b5c36380ef0099008e005800d00060a5c008802f004600b403c866e805b003400581bb0022019c001829700a200bc0118367088e00a60d1808e8047000c334863d018e015a006c00b03760044033854d002200bc005800d06ce00b4035800b005e004400681bb00ce00b401481a706ce06ec01b80f300460f9c03486470c021814091864108161b02011c631002a025c0a381170902008a01bc64f031618cc09a864e805b002c0178011001a06ec01680c9010a18c2016c0d3034213d41b64011805e002c0088037007a022c36383670d9a0bbc01d800303120434016822d00c2182c306809b030900b607f8373005a1a2201ec003001606ec032819c806f0044017800b006e022c36383670d9a039c177803b0d0a03cc05f803d045a187430d8088807b03fc1b985c6806f0044017800b0376019401b8367007a19bc34680a500fd00f60058011005e06ec0328037007a00a61b381bb03420314342859701e615fc04885950cce0d9c03f831b06a50046017808705de022c06880530052000c11980b706e60044040833504f21b1c06585e5088e1b7a014c08701a202c4045800b016a00a404f86cc8053034405a82ef00a6193403786fb0ade09741de848b00fa1a540148209026e0da204fc0d101620bbc02981bb01020b8c0f7808981360f943654087801606ec032808700060a5c028808906ce032c04f866f0e16130415d811b014b025413586cc813f000c028829703760194223808f0376068a047c5910b2e128c2cd4089801600bc01bc6d7006e0132043c00b03760194043803d0d99021e005802f037601940698087007a06ec0d080c50af603243334087837600f43634085802a025c0a38171004501e60cc8642801b19a436b800d0c7901ce1f3869080e30f9c36d4061867e12d4094404d87ca1b52017c00b037600bc033847f0226142c175814300860c94026807105b6068427a86d1075e0eac2978599015e0f5c243859c809b00bc00581bb00ce11fc0a1804306121424026806107ce0fa4372404d88fe06ec1b5804c80d719bc34680690c8501863768647001a19ca017c00b02260c24021832502860814035847f079209fc017806080d70bac0a184830cf20c240dd806500e20784368829d00f201ac07582b900db068c0c0859080d706ec032832500da0d2c03980fd06b20a14035407981e601e2039c5810aee0f9c053807280f30f9c3464071837601941b5830b009b09d41a68003047e01441ff4043830e002a008c3670da500360c581348017002c35a800d0022002c026804280bf0bcc076840906a1013602f82f30de20ef419286150c2603a423f86a7044a078c1b5831f0e520d6c026807108a5013633d800308720a64396404380161aba006c00b001a1962005c0110086002c12483c88017002c370404380160034338400b8022010c17981cf01d209240268363000603a401d83090a160f2407f819f02ca002c270820705420d1c04382190d1202f42e185c1047616fa005c003010a086c0058079017a025c31940798b7616dc18c85b88087004400680430cf2199a030c30901d6093c28b851303da108a021c011001a01543188163012e199c335800501aa142c17580610c12040c03c84e1011208b4117808f025e108c26b8003043a103c0214089853e14aa03cc5730a4e09f4047807902a1004600886ad00220224357408b85de1bdc2fa4089801a196435986b50112184c30a805f05de08b404d808b0d55) (ReplayFast.packedGroup 5 0x178c003c1eb000d009633d803d0d6d007603886ac803711d40168212800b000401980130c76180430283930bc60e5400240178cce002c00680110cb2181c30485e307260e541f38672800f001c04c801c802300340058011002e00e400d8015037600fc000800f0d0a010425f84c10152140401284e7085e055c368401b805206ec01f86c6802f06ec03d4011837600fc00080170c750036005801b00420044031802f004600dc00686b107ce1ba2006c00d07c61ada01bc00f002a00041b78523006e1ac436a868b0142030c25d84bf0982131c054850102ea000c15780dd026604c42be809501e206fa01bc00f002a000400686ad0cf6010425f84c1015214040128175012a17ec001402f8cda0f9432c40118046006c0058001006e003c008802f00761b54374868b007b030c2208365024100ee00d800100161c5401b4039819e0002008c01b00160004291802300ea10fc008810502fe11a408084c10a0210ba01bc66d012619b403a843f0319006e000801b006e00cc31d4037803618ec365800b000200ac1f186d0805f0004067800a805701740af802b0349008e014800a8037002c000801b004600cc0098063031600a431e80cf06be058420585830bf215e2014c50f0001008e000800b0036143c0678029004614840bf863306be013c32340298a1e033c03a8521087e19040bf863d06be0114261811107060f12011c5210c79006e0a486308017002c36f4013806618da005c1070376015400580f70d91002e33586dd0026000400586c880271c5431f400b80ba002a008c7150d1500161f386468003000400286a2801b003c050814f0e210016002800d0002183c0778698800b000400486a10d3e00141f28692800b000434f800d000a1a6c00486a100220164056863480230bbc2b5819500060e0c223837701810036000800d00221a4c00486a10c22183c34c83e702461a92008c00d0002183c07b8698801b000434f8001001a18d41e18654801b00040088001001a1a4c00486a107ca1a7a006c001001a004637b8698801b0004008869900121a8434f86110c1e0b5417280a30019002e00d82d504d60b340a0813902b1001600086a3000a0bcc01d800100220c9439e86f1045a0ef423f86a70c1e184423e83570792017c0ca848300cd001600086a30026002c01180110002183c00480290d3e001434c4029801e0c9400086a102ee13cc2618111061202341b5800c8047000431a4013800219e434c401180021a72006c3e30d49002e32a80018016004c00680110d1e1b6400086448017003400580230c5a0122011c00b0ad2004c00680110d1e19c437386450176))) (q (ReplayFast.packedGroup 4 0x3c315862d00020aac00586e1019e1a3c02084c10a02139c377836f0e2a1b9c00686cf020613ec16182c505ba0c3434a8479024a0e440c18152801b1134093400b800a19c438a86e705a61b3a004c0050002143c3704007800a000401985210d9d001600480070002001417784df0d6608f40138642800f001c00282ef0002036c26f846e800f0014005802700020384087816f00b6015400380ef0d55001e0108006801700140058001037600cc300863b01de0f94320400b800a000439d8012800f102c0b386b0800b002c00080050cde003401186d7002200cc321800f019e1a34366804109821404313862905a604ac1c985e3003e0e543768035000e000a008c005001a189c07b86cc801b0014337800b00021b9400680330d66190c0a78015001e087c25984a100461b5c020817c801b001437286290cde002c00080230dae0034321802b0dda033c3468031000600d428183150cc1003600080cf08d61a32002c00b00020034008803300c6005c0148005003600e436386ab01421304280801900e6139c36840198142130428084bf0152003c00a80010d0a030c0ba8003055e037435e80188037005c005800d002200040148005001e0054169812b0726007c0ef80cf0036007401280a1097e1304054850100e6139c0ba862f0006) (q (ReplayFast.packedGroup 2 0x1c32283cd07861b9a005c17b0a1e0c2428580df01ca020a004c00500160024177800109be003601386b4801700040028009047a1912004c007000a19c400480050c8a04f435a4009800a19c40038645001e0054375800100121b640058003019a011c25f84c1015214040ba868f019e1b82005c0050ce2) (ReplayFast.packedGroup 1 0x140038645001a002400280070c8a18ac316800109ca19c400586d9001e000c33084bf015209bc37383890d9d003e002800900021394338862d0c56)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13933 : (runProg 5 (evenMask 217) (s13933,get4 s13933 0) p13933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h39 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u40 := (R u39 (R u37 (R u7 Z1962 7) 37) 39)
  have u35 := (R u39 (R u37 (R u7 Z1971 7) 37) 39)
  have u47 := (R u39 (R u37 (R u7 Z1973 7) 37) 39)
  have u55 := (R u39 (R u37 (R u7 Z1974 7) 37) 39)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s13933 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1387 91),(R u121 Z2973 121),(R (R Z5998 u40 40) u104 104)⟩,⟨(R u74 (R Z509 u66 66) 74),(R u91 Z1580 91),Z3264,(R (R Z7345 u40 40) u104 104)⟩,⟨(R Z774 u71 71),(R u98 Z2148 98),Z3746,(R Z774 u71 71)⟩,⟨(R u18 Z1106 18),Z2541,(R Z4781 u8 8),(R u18 Z1106 18)⟩⟩,⟨⟨Z141,(R u91 Z1428 91),(R Z3099 u108 108),(R (R (R Z6610 u40 40) u47 47) u104 104)⟩,⟨(R u74 Z603 74),Z1631,Z3302,(R (R Z7465 u40 40) u104 104)⟩,⟨Z811,(R u44 Z2236 44),Z3881,Z811⟩,⟨(R (R Z1144 u82 82) u85 85),(R u56 Z2652 56),(R Z4827 u8 8),(R (R Z1144 u82 82) u85 85)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z1504,Z3172,(R (R Z6859 u40 40) u104 104)⟩,⟨Z679,(R u98 (R (R Z1760 u66 66) u97 97) 98),Z3376,(R (R Z7709 u40 40) u104 104)⟩,⟨(R u91 Z977 91),(R (R Z2354 u38 38) u45 45),(R Z4038 u8 8),(R u91 Z977 91)⟩,⟨(R u56 Z1208 56),Z2753,Z5061,(R u56 Z1208 56)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z1536,Z3201,(R (R Z6984 u40 40) u104 104)⟩,⟨Z711,(R u101 Z1893 101),Z3517,(R (R (R (R Z7810 u40 40) u47 47) u55 55) u104 104)⟩,⟨(R Z1038 u82 82),(R Z2432 u103 103),Z4542,(R Z1038 u82 82)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2858 u103 103),Z5146,(R u121 (R u91 Z1293 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u91 Z1391 91),(R u121 Z2977 121),(R (R Z6072 u40 40) u104 104)⟩,⟨(R u91 Z544 91),(R u91 Z1590 91),Z3270,(R (R (R Z7372 u40 40) u47 47) u104 104)⟩,⟨Z781,(R u98 (R u74 Z2161 74) 98),Z3811,Z781⟩,⟨Z1110,(R u98 Z2579 98),(R Z4793 u8 8),Z1110⟩⟩,⟨⟨Z172,(R u21 Z1455 21),(R u57 Z3106 57),(R (R Z6620 u40 40) u104 104)⟩,⟨Z621,Z1643,(R Z3312 u120 120),Z7640⟩,⟨Z818,(R u101 Z2310 101),(R Z3978 u8 8),Z818⟩,⟨Z1148,Z2677,(R Z4856 u8 8),Z1148⟩⟩,⟨⟨Z287,Z1508,Z3180,Z6917⟩,⟨Z686,Z1811,Z3388,(R (R (R (R Z7771 u35 35) u40 40) u47 47) u104 104)⟩,⟨(R u18 Z1002 18),Z2376,Z4130,(R u18 Z1002 18)⟩,⟨Z1230,Z2797,Z5070,Z1230⟩⟩,⟨⟨Z406,Z1541,Z3206,(R (R Z7010 u40 40) u104 104)⟩,⟨(R u74 Z715 74),(R (R u101 (R Z1904 u97 97) 101) u103 103),Z3546,(R (R Z7814 u40 40) u104 104)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z2451,(R Z4582 u36 36),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1330 u10 10),(R u56 Z2877 56),Z5315,(R Z1330 u10 10)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u27 Z1400 27),(R u121 Z2982 121),(R (R Z6320 u40 40) u104 104)⟩,⟨(R u91 Z557 91),(R u91 Z1597 91),(R u56 Z3279 56),(R (R Z7376 u40 40) u104 104)⟩,⟨Z789,Z2214,Z3854,Z789⟩,⟨(R u18 Z1114 18),Z2623,(R Z4802 u8 8),(R u18 Z1114 18)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1494 u85 85),(R u121 Z3137 121),(R (R Z6723 u40 40) u104 104)⟩,⟨Z665,Z1651,Z3339,(R (R Z7663 u40 40) u104 104)⟩,⟨Z827,(R u101 Z2317 101),(R Z3994 u8 8),Z827⟩,⟨Z1183,(R Z2695 u120 120),Z4904,Z1183⟩⟩,⟨⟨Z297,Z1513,Z3193,Z6926⟩,⟨(R u74 Z702 74),(R (R Z1817 u97 97) u103 103),Z3470,(R (R (R Z7775 u35 35) u40 40) u104 104)⟩,⟨Z1021,Z2380,Z4242,Z1021⟩,⟨Z1244,(R Z2803 u120 120),Z5089,Z1244⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z1546,Z3239,(R (R (R Z7014 u40 40) u55 55) u104 104)⟩,⟨Z724,(R u101 Z1939 101),Z3591,Z724⟩,⟨(R u21 (R u18 Z1096 18) 21),Z2477,Z4726,(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u27 Z1377 27),(R u121 Z2940 121),Z5443,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u91 Z1423 91),(R u121 (R u91 Z3040 91) 121),(R (R Z6504 u40 40) u104 104)⟩,⟨(R u74 Z592 74),Z1621,(R u56 Z3284 56),(R (R (R Z7453 u35 35) u40 40) u104 104)⟩,⟨(R Z801 u8 8),(R u44 Z2226 44),Z3873,(R Z801 u8 8)⟩,⟨Z1137,Z2639,(R Z4810 u8 8),Z1137⟩⟩,⟨⟨(R Z193 u66 66),Z1500,(R u121 Z3149 121),(R (R Z6831 u40 40) u104 104)⟩,⟨Z671,Z1656,Z3357,(R (R (R Z7697 u35 35) u40 40) u104 104)⟩,⟨(R u18 (R Z906 u17 17) 18),Z2329,(R Z4014 u8 8),(R u18 (R Z906 u17 17) 18)⟩,⟨(R Z1199 u71 71),(R u101 Z2732 101),Z4929,(R Z1199 u71 71)⟩⟩,⟨⟨Z391,Z1525,Z3197,(R (R Z6974 u40 40) u104 104)⟩,⟨Z707,(R u98 Z1860 98),Z3489,(R (R (R Z7806 u40 40) u55 55) u104 104)⟩,⟨Z1033,Z2418,Z4258,Z1033⟩,⟨(R Z1253 u120 120),(R (R Z2853 u103 103) u120 120),Z5108,(R Z1253 u120 120)⟩⟩,⟨⟨(R u74 Z497 74),(R u27 Z1558 27),Z3247,Z7301⟩,⟨Z760,(R u121 Z2096 121),Z3614,Z760⟩,⟨(R u21 (R u18 Z1102 18) 21),(R u121 Z2519 121),(R Z4752 u8 8),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u91 Z1381 91),(R u57 Z2947 57),Z5491,(R u91 Z1381 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1388 91),(R u121 Z2974 121),(R (R Z5999 u40 40) u104 104)⟩,⟨(R u74 (R Z510 u66 66) 74),(R u91 Z1584 91),Z3265,Z7347⟩,⟨(R Z775 u71 71),(R u74 Z2150 74),Z3749,(R Z775 u71 71)⟩,⟨(R u18 Z1107 18),(R u18 Z2554 18),(R Z4784 u8 8),(R u18 Z1107 18)⟩⟩,⟨⟨(R Z162 u8 8),(R u91 Z1429 91),(R Z3101 u108 108),(R (R (R Z6612 u40 40) u47 47) u104 104)⟩,⟨(R u74 Z605 74),Z1634,Z3306,(R (R (R Z7466 u40 40) u55 55) u104 104)⟩,⟨Z812,(R u44 Z2239 44),Z3882,Z812⟩,⟨(R Z1145 u85 85),(R u56 Z2658 56),(R Z4836 u8 8),(R Z1145 u85 85)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z1505,Z3174,(R (R Z6860 u40 40) u104 104)⟩,⟨Z680,(R u98 (R (R Z1761 u66 66) u97 97) 98),Z3378,(R (R (R Z7710 u40 40) u55 55) u104 104)⟩,⟨(R u91 Z980 91),(R Z2355 u38 38),(R Z4042 u8 8),(R u91 Z980 91)⟩,⟨(R u56 Z1214 56),(R u56 Z2768 56),Z5062,(R u56 Z1214 56)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z1537,Z3202,Z6986⟩,⟨Z712,(R u101 Z1901 101),Z3519,(R (R (R Z7811 u40 40) u47 47) u104 104)⟩,⟨(R Z1039 u82 82),(R Z2434 u103 103),Z4546,(R Z1039 u82 82)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u56 Z2870 56),(R Z5154 u36 36),(R u121 (R u91 Z1295 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u91 Z1392 91),(R u121 Z2978 121),(R (R Z6262 u40 40) u104 104)⟩,⟨(R u91 Z546 91),(R u91 Z1591 91),Z3271,(R (R Z7373 u40 40) u104 104)⟩,⟨Z783,(R u74 Z2162 74),Z3816,Z783⟩,⟨Z1111,(R u98 Z2581 98),(R Z4794 u8 8),Z1111⟩⟩,⟨⟨Z176,(R u21 Z1467 21),(R u57 Z3112 57),(R (R (R Z6622 u40 40) u55 55) u104 104)⟩,⟨(R (R Z640 u5 5) u45 45),Z1646,(R Z3314 u120 120),(R (R (R Z7652 u35 35) u40 40) u104 104)⟩,⟨Z819,(R u101 Z2311 101),(R Z3982 u8 8),Z819⟩,⟨(R u21 (R u7 Z1151 7) 21),Z2687,(R Z4857 u8 8),(R u21 (R u7 Z1151 7) 21)⟩⟩,⟨⟨(R Z294 u66 66),Z1510,Z3181,Z6920⟩,⟨Z687,(R (R Z1812 u97 97) u103 103),Z3441,(R (R (R Z7772 u35 35) u40 40) u104 104)⟩,⟨(R u18 Z1004 18),Z2377,Z4182,(R u18 Z1004 18)⟩,⟨Z1233,(R Z2800 u120 120),Z5071,Z1233⟩⟩,⟨⟨(R u1 Z417 1),Z1542,Z3207,(R (R (R Z7011 u40 40) u47 47) u104 104)⟩,⟨(R u74 Z716 74),(R u101 (R u98 Z1936 98) 101),Z3564,(R (R (R Z7815 u40 40) u55 55) u104 104)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z2464,Z4662,(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u74 Z1345 74),(R u121 Z2933 121),Z5431,(R u74 Z1345 74)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u27 Z1401 27),(R u57 (R u27 Z3012 27) 57),(R (R Z6462 u40 40) u104 104)⟩,⟨(R u91 Z558 91),(R u91 Z1598 91),Z3280,(R (R Z7426 u40 40) u104 104)⟩,⟨Z793,(R Z2219 u108 108),Z3861,Z793⟩,⟨Z1115,Z2626,(R (R Z4803 u8 8) u36 36),Z1115⟩⟩,⟨⟨(R Z189 u66 66),(R Z1495 u85 85),(R u121 Z3138 121),(R (R Z6771 u40 40) u104 104)⟩,⟨Z666,Z1652,Z3352,(R (R Z7664 u40 40) u104 104)⟩,⟨Z829,(R u101 Z2320 101),(R Z3998 u8 8),Z829⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z2696 u120 120),Z4906,(R (R Z1195 u71 71) u85 85)⟩⟩,⟨⟨(R Z298 u66 66),Z1514,Z3194,Z6935⟩,⟨(R u74 Z703 74),(R u98 Z1847 98),Z3471,(R (R (R Z7803 u40 40) u47 47) u104 104)⟩,⟨Z1022,Z2381,Z4246,Z1022⟩,⟨(R Z1249 u120 120),Z2804,Z5090,(R Z1249 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z1549,Z3240,(R (R Z7015 u40 40) u104 104)⟩,⟨(R u7 Z726 7),(R u101 Z1940 101),Z3602,(R u7 Z726 7)⟩,⟨(R u21 Z1099 21),(R (R Z2483 u104 104) u108 108),(R Z4734 u8 8),(R u21 Z1099 21)⟩,⟨(R u91 Z1378 91),(R u121 Z2941 121),Z5452,(R u91 Z1378 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u91 Z1424 91),(R u121 (R u91 Z3041 91) 121),(R (R (R Z6570 u35 35) u40 40) u104 104)⟩,⟨(R u74 Z593 74),Z1622,Z3293,(R (R Z7462 u40 40) u104 104)⟩,⟨(R Z803 u8 8),(R u44 Z2227 44),Z3875,(R Z803 u8 8)⟩,⟨Z1141,Z2642,(R Z4811 u8 8),Z1141⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z1501,(R u121 Z3150 121),(R (R (R Z6848 u35 35) u40 40) u104 104)⟩,⟨Z673,Z1657,Z3372,(R (R Z7706 u40 40) u104 104)⟩,⟨(R u18 (R Z908 u17 17) 18),Z2341,(R Z4018 u8 8),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1201,(R u101 Z2734 101),Z4934,Z1201⟩⟩,⟨⟨Z393,Z1528,Z3198,Z6976⟩,⟨(R u74 Z708 74),(R (R Z1869 u104 104) u108 108),Z3491,(R (R Z7807 u40 40) u104 104)⟩,⟨Z1034,Z2427,Z4314,Z1034⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z2855 u103 103) u120 120),Z5115,(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R u74 Z498 74),(R u27 Z1559 27),Z3251,(R (R Z7335 u40 40) u104 104)⟩,⟨Z766,(R u121 Z2106 121),Z3615,Z766⟩,⟨(R u21 Z1103 21),(R u121 Z2523 121),(R Z4753 u8 8),(R u21 Z1103 21)⟩,⟨(R u91 Z1383 91),(R u57 Z2949 57),Z5587,(R u91 Z1383 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z1389 91),(R u121 Z2975 121),(R (R Z6000 u40 40) u104 104)⟩,⟨(R u74 (R Z511 u66 66) 74),(R u91 Z1585 91),Z3268,(R (R (R Z7362 u35 35) u40 40) u104 104)⟩,⟨Z777,(R u98 (R u74 Z2152 74) 98),Z3756,Z777⟩,⟨(R u18 Z1108 18),(R u98 Z2570 98),(R Z4785 u8 8),(R u18 Z1108 18)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u91 Z1430 91),(R Z3102 u108 108),(R (R Z6614 u40 40) u104 104)⟩,⟨Z608,Z1640,Z3309,(R (R Z7467 u40 40) u104 104)⟩,⟨Z814,(R u101 Z2304 101),Z3886,Z814⟩,⟨(R (R Z1146 u82 82) u85 85),(R u56 Z2665 56),(R Z4838 u8 8),(R (R Z1146 u82 82) u85 85)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z1506,Z3175,(R (R (R Z6861 u40 40) u55 55) u104 104)⟩,⟨Z681,(R u98 (R (R Z1762 u66 66) u97 97) 98),Z3380,(R (R Z7711 u40 40) u104 104)⟩,⟨Z989,Z2367,(R Z4046 u8 8),Z989⟩,⟨(R u56 Z1219 56),(R (R Z2778 u38 38) u53 53),Z5064,(R u56 Z1219 56)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z1539,Z3203,Z6989⟩,⟨Z713,(R u101 Z1902 101),Z3524,(R (R Z7812 u40 40) u104 104)⟩,⟨(R Z1041 u82 82),(R u44 Z2447 44),Z4550,(R Z1041 u82 82)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u56 Z2872 56),Z5176,(R u121 (R u91 Z1296 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u91 Z1393 91),(R u121 Z2980 121),(R (R Z6264 u40 40) u104 104)⟩,⟨(R u91 Z548 91),(R u91 Z1592 91),(R u56 Z3273 56),(R (R Z7374 u40 40) u104 104)⟩,⟨Z784,(R u98 (R u74 Z2163 74) 98),Z3817,Z784⟩,⟨(R u18 Z1112 18),(R u98 Z2584 98),(R Z4796 u8 8),(R u18 Z1112 18)⟩⟩,⟨⟨Z184,Z1470,(R u57 Z3118 57),(R (R (R Z6624 u40 40) u55 55) u104 104)⟩,⟨(R (R Z642 u5 5) u45 45),Z1647,(R Z3315 u120 120),(R (R Z7661 u40 40) u104 104)⟩,⟨Z824,(R u101 Z2313 101),(R Z3986 u8 8),Z824⟩,⟨(R u21 (R u7 Z1160 7) 21),Z2688,(R Z4858 u8 8),(R u21 (R u7 Z1160 7) 21)⟩⟩,⟨⟨(R Z295 u66 66),Z1511,Z3188,Z6921⟩,⟨Z691,(R (R Z1813 u97 97) u103 103),Z3443,(R (R (R Z7773 u35 35) u40 40) u104 104)⟩,⟨(R u18 Z1005 18),Z2378,Z4210,(R u18 Z1005 18)⟩,⟨Z1239,(R Z2801 u120 120),Z5076,Z1239⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z1543,Z3209,(R (R Z7012 u40 40) u104 104)⟩,⟨Z717,(R u101 (R u98 Z1937 98) 101),Z3566,(R (R Z7816 u40 40) u104 104)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z2465,Z4666,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u74 Z1352 74),(R u121 Z2934 121),Z5432,(R u74 Z1352 74)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 Z1421 91),(R u121 (R u91 Z3029 91) 121),(R (R Z6464 u40 40) u104 104)⟩,⟨Z565,Z1606,(R u56 Z3282 56),(R (R Z7436 u40 40) u104 104)⟩,⟨Z796,(R Z2220 u108 108),Z3866,Z796⟩,⟨Z1135,Z2630,(R Z4805 u8 8),Z1135⟩⟩,⟨⟨(R Z190 u66 66),Z1496,(R u121 Z3143 121),(R (R Z6785 u40 40) u104 104)⟩,⟨Z669,Z1653,Z3353,(R (R (R Z7665 u40 40) u55 55) u104 104)⟩,⟨(R u65 Z872 65),(R u101 Z2322 101),(R Z4002 u8 8),(R u65 Z872 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z2698 u120 120),Z4925,(R (R Z1197 u71 71) u85 85)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z1517,Z3195,(R (R Z6938 u40 40) u104 104)⟩,⟨(R u74 Z704 74),(R u98 Z1848 98),Z3472,(R (R Z7804 u40 40) u104 104)⟩,⟨Z1025,Z2414,Z4250,Z1025⟩,⟨(R Z1251 u120 120),(R Z2805 u120 120),Z5091,(R Z1251 u120 120)⟩⟩,⟨⟨(R u74 Z486 74),Z1553,Z3245,Z7296⟩,⟨Z754,(R u101 Z1941 101),Z3603,Z754⟩,⟨(R u21 (R u18 Z1100 18) 21),(R (R Z2487 u104 104) u108 108),(R Z4748 u8 8),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u91 Z1379 91),(R u121 Z2942 121),Z5461,(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u91 Z1426 91),(R u44 Z3069 44),(R (R (R Z6572 u35 35) u40 40) u104 104)⟩,⟨Z596,Z1626,Z3294,(R (R (R Z7463 u40 40) u47 47) u104 104)⟩,⟨Z805,(R u44 Z2230 44),Z3876,Z805⟩,⟨(R (R Z1142 u82 82) u85 85),Z2644,(R Z4812 u8 8),(R (R Z1142 u82 82) u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z1502,Z3155,(R (R Z6857 u40 40) u104 104)⟩,⟨Z674,Z1658,Z3373,(R (R (R Z7707 u40 40) u47 47) u104 104)⟩,⟨(R u91 Z967 91),(R (R Z2351 u38 38) u45 45),(R Z4022 u8 8),(R u91 Z967 91)⟩,⟨(R u56 Z1205 56),(R u101 Z2738 101),(R Z4956 u36 36),(R u56 Z1205 56)⟩⟩,⟨⟨Z396,Z1531,Z3199,Z6979⟩,⟨(R u74 Z709 74),(R u101 Z1891 101),Z3495,(R (R (R Z7808 u40 40) u47 47) u104 104)⟩,⟨Z1035,(R Z2429 u103 103),Z4358,Z1035⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z2856 u103 103) u120 120),Z5116,(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R u27 Z1560 27),Z3257,Z7337⟩,⟨(R Z771 u71 71),(R Z2112 u97 97),Z3619,(R Z771 u71 71)⟩,⟨(R u21 Z1104 21),(R u121 Z2529 121),(R Z4757 u8 8),(R u21 Z1104 21)⟩,⟨(R u91 Z1384 91),(R u57 Z2953 57),(R Z5771 u36 36),(R u91 Z1384 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1390 91),(R u121 Z2976 121),(R (R Z6070 u40 40) u104 104)⟩,⟨(R u91 Z541 91),(R u91 Z1586 91),(R u56 Z3269 56),(R (R Z7371 u40 40) u104 104)⟩,⟨Z780,(R u98 Z2160 98),Z3810,Z780⟩,⟨Z1109,(R u98 Z2573 98),(R Z4787 u8 8),Z1109⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1447,(R Z3103 u108 108),(R (R Z6618 u40 40) u104 104)⟩,⟨(R Z616 u108 108),Z1642,(R Z3311 u120 120),(R (R Z7635 u40 40) u104 104)⟩,⟨Z817,(R u101 Z2307 101),(R Z3974 u8 8),Z817⟩,⟨(R Z1147 u82 82),Z2676,(R Z4847 u8 8),(R Z1147 u82 82)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z1507,Z3178,(R (R Z6862 u40 40) u104 104)⟩,⟨Z685,(R u98 (R (R Z1763 u66 66) u97 97) 98),Z3382,(R (R (R Z7770 u35 35) u40 40) u104 104)⟩,⟨(R u18 Z1001 18),Z2371,Z4114,(R u18 Z1001 18)⟩,⟨(R Z1222 u8 8),Z2784,Z5066,(R Z1222 u8 8)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z1540,Z3204,(R (R (R Z7001 u35 35) u40 40) u104 104)⟩,⟨(R u74 Z714 74),(R u101 Z1903 101),Z3525,(R (R (R Z7813 u40 40) u55 55) u104 104)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u44 Z2448 44),(R Z4578 u36 36),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u18 Z1318 18),(R u56 Z2874 56),Z5215,(R u18 Z1318 18)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u27 Z1395 27),(R u121 Z2981 121),(R (R Z6318 u40 40) u104 104)⟩,⟨(R u91 Z554 91),(R u91 Z1596 91),Z3274,(R (R (R Z7375 u40 40) u55 55) u104 104)⟩,⟨Z787,Z2207,Z3823,Z787⟩,⟨(R u18 Z1113 18),(R Z2589 u82 82),(R Z4799 u8 8),(R u18 Z1113 18)⟩⟩,⟨⟨Z185,Z1483,(R u121 Z3136 121),(R (R Z6626 u40 40) u104 104)⟩,⟨(R (R Z643 u5 5) u45 45),Z1648,Z3326,(R (R (R Z7662 u40 40) u47 47) u104 104)⟩,⟨Z826,(R u101 Z2316 101),(R Z3990 u8 8),Z826⟩,⟨Z1181,Z2689,(R Z4902 u8 8),Z1181⟩⟩,⟨⟨(R Z296 u66 66),Z1512,Z3192,(R (R Z6924 u40 40) u104 104)⟩,⟨(R u74 Z698 74),(R (R Z1814 u97 97) u103 103),Z3469,(R (R (R (R Z7774 u35 35) u40 40) u55 55) u104 104)⟩,⟨Z1008,Z2379,Z4226,Z1008⟩,⟨Z1241,(R Z2802 u120 120),(R Z5078 u36 36),Z1241⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z1544,(R Z3234 u47 47),(R (R Z7013 u40 40) u104 104)⟩,⟨Z721,(R u101 (R u98 Z1938 98) 101),Z3572,(R (R (R Z7817 u40 40) u55 55) u104 104)⟩,⟨Z1095,Z2471,Z4670,Z1095⟩,⟨(R Z1355 u82 82),(R u121 Z2939 121),Z5441,(R Z1355 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u91 Z1422 91),(R u121 (R u91 Z3038 91) 121),(R (R Z6502 u40 40) u104 104)⟩,⟨(R u44 Z583 44),Z1620,Z3283,Z7438⟩,⟨(R Z799 u8 8),(R Z2221 u108 108),Z3868,(R Z799 u8 8)⟩,⟨Z1136,Z2632,(R Z4806 u8 8),Z1136⟩⟩,⟨⟨(R Z191 u66 66),(R Z1498 u85 85),(R u121 Z3144 121),(R (R Z6821 u40 40) u104 104)⟩,⟨Z670,Z1655,Z3355,(R (R Z7666 u40 40) u104 104)⟩,⟨(R (R Z878 u82 82) u85 85),Z2325,(R Z4006 u8 8),(R (R Z878 u82 82) u85 85)⟩,⟨(R (R Z1198 u71 71) u85 85),(R u101 Z2729 101),Z4928,(R (R Z1198 u71 71) u85 85)⟩⟩,⟨⟨Z390,Z1524,Z3196,Z6940⟩,⟨Z705,Z1854,Z3475,(R (R Z7805 u40 40) u104 104)⟩,⟨Z1032,Z2415,Z4254,Z1032⟩,⟨(R Z1252 u120 120),Z2847,(R Z5092 u36 36),(R Z1252 u120 120)⟩⟩,⟨⟨(R u74 Z489 74),(R u27 Z1554 27),Z3246,(R (R Z7299 u40 40) u104 104)⟩,⟨Z757,(R u121 Z2093 121),Z3613,Z757⟩,⟨(R u21 (R u18 Z1101 18) 21),(R u121 Z2516 121),(R Z4751 u8 8),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u91 Z1380 91),(R u121 Z2945 121),Z5462,(R u91 Z1380 91)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u91 Z1427 91),Z3096,(R (R Z6606 u40 40) u104 104)⟩,⟨(R u74 Z602 74),Z1628,Z3300,(R (R Z7464 u40 40) u104 104)⟩,⟨Z810,(R u44 Z2233 44),Z3880,Z810⟩,⟨(R (R Z1143 u82 82) u85 85),(R u56 Z2648 56),(R Z4826 u8 8),(R (R Z1143 u82 82) u85 85)⟩⟩,⟨⟨Z247,Z1503,Z3158,(R (R (R Z6858 u40 40) u47 47) u104 104)⟩,⟨Z675,(R u98 Z1752 98),Z3375,(R (R Z7708 u40 40) u104 104)⟩,⟨(R u91 Z971 91),(R (R Z2353 u38 38) u45 45),(R Z4030 u8 8),(R u91 Z971 91)⟩,⟨Z1206,(R u101 Z2740 101),Z5060,Z1206⟩⟩,⟨⟨(R Z400 u71 71),Z1533,Z3200,(R Z6983 u35 35)⟩,⟨(R u74 Z710 74),(R u101 Z1892 101),Z3496,(R (R (R Z7809 u40 40) u47 47) u104 104)⟩,⟨(R Z1037 u82 82),(R Z2430 u103 103),Z4526,(R Z1037 u82 82)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z2857 u103 103) u120 120),Z5127,(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R u27 Z1572 27),Z3260,(R Z7338 u47 47)⟩,⟨(R Z772 u71 71),Z2117,Z3743,(R Z772 u71 71)⟩,⟨(R u21 Z1105 21),(R Z2537 u97 97),(R Z4769 u8 8),(R u21 Z1105 21)⟩,⟨(R u91 Z1385 91),(R u57 Z2956 57),(R (R Z5997 u40 40) u104 104),(R u91 Z1385 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13933 ok13933)
