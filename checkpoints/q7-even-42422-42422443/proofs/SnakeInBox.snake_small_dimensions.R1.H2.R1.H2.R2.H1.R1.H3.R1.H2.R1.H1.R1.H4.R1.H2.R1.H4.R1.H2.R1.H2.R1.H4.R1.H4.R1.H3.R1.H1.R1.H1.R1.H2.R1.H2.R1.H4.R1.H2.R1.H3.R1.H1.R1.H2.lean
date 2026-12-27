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
private def s42701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913400000) (lf 114361021104176) (lf 57349)) (node (lf 103914654638235) (lf 954870333990141982) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515699) (lf 1026915283644481566) (lf 1515699) (lf 1515699)) (node (lf 9003002017000365523092) (lf 15973376110) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 9740061028098481635332) (lf 3244331) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 53330676293657) (lf 1026927929504596020) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658900734477227950108) (lf 1135017068803883080) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1585320401323032608) (lf 5682263784414951669772) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 936836692953890952) (lf 3539285) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1384489) (lf 1144039659006836836) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 846775145632071692) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584177088541343790) (lf 8117306060842591354894) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 13745439023113) (lf 3359103) (lf 13745439023113) (lf 13745439023113)) (node (lf 131404458745999) (lf 8855193845887406506012) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432077) (lf 12013797408) (lf 14027432077) (lf 14027432077)) (node (lf 991351) (lf 6936768489915630878746) (lf 991351) (lf 991351)))) (node (node (node (lf 1138823) (lf 3195149) (lf 8781587035567761784900) (lf 1138823)) (node (lf 121508719730837) (lf 900827139132686376) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362543157) (lf 94569275260968) (lf 4362543157) (lf 4362543157)) (node (lf 6241869907) (lf 8117206978352254140424) (lf 6241869907) (lf 6241869907))) (node (node (lf 13490266249) (lf 3408183) (lf 13490266249) (lf 13490266249)) (node (lf 2617548835) (lf 1080971125435793466) (lf 2617548835) (lf 2617548835)) (node (lf 103915996946589) (lf 864786794020339758) (lf 103915996946589) (lf 103915996946589)) (node (lf 15369789637) (lf 8781343810401557757964) (lf 15369789637) (lf 15369789637))) (node (node (lf 29138736029715) (lf 3490145) (lf 29138736029715) (lf 29138736029715)) (node (lf 11342766217) (lf 7084252369413516525592) (lf 11342766217) (lf 11342766217)) (node (lf 55531042054213) (lf 846775145766289422) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194321) (lf 8117504219226196017166) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805780629) (lf 878307490654584856) (lf 10805780629) (lf 10805780629)) (node (lf 1369155863667154984) (lf 7084333436405832597532) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750412361) (lf 990882084149420068) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523833403) (lf 8117504225823265783834) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409392645) (lf 3326229) (lf 1409392645) (lf 1409392645)) (node (lf 86440483642843358226989070) (lf 107215270019136) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 864792845361676440) (lf 9297996775047603634216) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332555817045) (lf 6051252706886319079432) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 95119098552483) (lf 109964249792584) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341883) (lf 1080973869248675912) (lf 8523341883) (lf 8523341883)) (node (lf 15504023753) (lf 8781442889593360089100) (lf 15504023753) (lf 15504023753))) (node (node (lf 117108257235091) (lf 3260781) (lf 117108257235091) (lf 117108257235091)) (node (lf 163831125229602) (lf 783720903363379224) (lf 163831125229602) (lf 163831125229602)) (node (lf 1477224663142137864) (lf 806241100255068180) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 111830139851395718072385586) (lf 90169885884436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426501156891) (lf 94568469520412) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 434227) (lf 837755300651417628) (lf 434227) (lf 434227)) (node (lf 14295916691) (lf 882808885621522483) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675216444) (lf 7674728328156437577760) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7231862348606289805445) (lf 3178785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105014032031887) (lf 900827139535339566) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 837768498280611892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 8117414143935113560072) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 11879440521) (lf 3457353) (lf 11879440521) (lf 11879440521)) (node (lf 8412526040113556504708) (lf 1135024766928781398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260913) (lf 12013600776) (lf 35738356260913) (lf 35738356260913)) (node (lf 137454927306978) (lf 81373390077966) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 61026184060967) (lf 83570937561112) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679555) (lf 1112485875318915098) (lf 1679555) (lf 1679555)) (node (lf 8121131109) (lf 130851816718356) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 1035913685531148316) (lf 51129237069845) (lf 51129237069845)) (node (lf 101716973625493) (lf 1144000075715575836) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804051) (lf 1112503470323793988) (lf 14832804051) (lf 14832804051)) (node (lf 2089211) (lf 107763145932836) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 8781587024572645507120) (lf 155655)) (node (lf 121506572230805) (lf 1035935127282958366) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023609) (lf 7084387480700872769566) (lf 2023609) (lf 2023609)) (node (lf 1761491) (lf 990906275217506384) (lf 1761491) (lf 1761491))) (node (node (lf 9740205152083657170948) (lf 3178801) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10625756967207516209176) (lf 1135014320561684532) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187741) (lf 131952938975328) (lf 106115557187741) (lf 106115557187741)) (node (lf 13060754226330580041762) (lf 7231790286609372577804) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 936845490254872712) (lf 3490135) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 26940786647049) (lf 1135033563021803622) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526449) (lf 12013633548) (lf 12953526449) (lf 12953526449)) (node (lf 9372026984762366017742) (lf 8117360104038119899150) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330320810210796666888) (lf 3473791) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1071961176731410574) (lf 783720903631814684) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 990906280989720716) (lf 936847139521822752) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2089207) (lf 8781442897289941483546) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204363) (lf 3326221) (lf 130856648556636) (lf 1204363)) (node (lf 8117414157133615939732) (lf 1026927928699289640) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362543145) (lf 7084333443002902364200) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 7231790284410349322248) (lf 8255135771) (lf 8255135771))) (node (node (lf 1269899) (lf 3522871) (lf 1269899) (lf 1269899)) (node (lf 811043) (lf 900827140743299136) (lf 811043) (lf 811043)) (node (lf 9298023808194401697964) (lf 837768493180338228) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443547813) (lf 87970325725196) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716168319113) (lf 6198817661073102192664) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910645915652) (lf 12013649934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507191877809) (lf 6493947549655459119124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349897) (lf 1026904287253135384) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953460911) (lf 783712105122873372) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076936) (lf 1071955128611618852) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980598971) (lf 7674584212968361459744) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 4630683653) (lf 4630683653)) (node (lf 10551816850933027094542) (lf 125355869429860) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4094124059) (lf 9371810772940340330536) (lf 4094124059) (lf 4094124059)) (node (lf 68725987057749) (lf 7674566185375712411656) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1216014783430647814) (lf 3506497) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 125906229436579) (lf 109964249989192) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 131949449314400) (lf 12953575611) (lf 12953575611)) (node (lf 16175112393) (lf 8781496932788888633356) (lf 16175112393) (lf 16175112393))) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915460010125) (lf 1080958478770372632) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 1112496870032703508) (lf 1646789) (lf 1646789)) (node (lf 2007251) (lf 96766955749396) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 878300893853155356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482931) (lf 8855301932278463594524) (lf 1482931) (lf 1482931)) (node (lf 51132995625029) (lf 12617932860) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549853) (lf 120957017227296) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2617319431) (lf 3326241) (lf 2617319431) (lf 2617319431)) (node (lf 12819095695) (lf 1026927929101942830) (lf 12819095695) (lf 12819095695)) (node (lf 35738222026805) (lf 1080962878159061044) (lf 35738222026805) (lf 35738222026805)) (node (lf 17114521759) (lf 8117450172732132589576) (lf 17114521759) (lf 17114521759))) (node (node (lf 14027202703) (lf 3260747) (lf 14027202703) (lf 14027202703)) (node (lf 6912548903) (lf 131954482479200) (lf 6912548903) (lf 6912548903)) (node (lf 35737953509409) (lf 936847137911209992) (lf 35737953509409) (lf 35737953509409)) (node (lf 24428642416) (lf 6936669404126758780942) (lf 24428642416) (lf 24428642416))) (node (node (lf 2080563207) (lf 3424633) (lf 2080563207) (lf 2080563207)) (node (lf 7449468967) (lf 6420178592157042720796) (lf 7449468967) (lf 7449468967)) (node (lf 1695939) (lf 10335182874) (lf 1695939) (lf 1695939)) (node (lf 8389566549) (lf 6493974574551758274586) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 85771236081692) (lf 18143888187405) (lf 18143888187405)) (node (lf 134702859460757) (lf 9298239962830412316700) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785941) (lf 1071964470836232243) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089151) (lf 120957285662756) (lf 2089151) (lf 2089151))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8781532987974186729532) (lf 548883)) (node (lf 88521223348365) (lf 1135014319085289502) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564839) (lf 1080950779504492574) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 1071977665580089436) (lf 14430150809) (lf 14430150809))) (node (node (lf 92919001325703) (lf 3326257) (lf 92919001325703) (lf 92919001325703)) (node (lf 106113677910169) (lf 900827140340645946) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021037) (lf 1135032461966671972) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 8781316788803793485836) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1812127763) (lf 3195229) (lf 1812127763) (lf 1812127763)) (node (lf 10920688686960707141640) (lf 1135039060579942512) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1597507) (lf 1112503466565697548) (lf 1597507) (lf 1597507)) (node (lf 9372022478413690945710) (lf 8117414147233648443406) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954929301) (lf 878287699444989976) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 954857689472204828) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 846775147242684452) (lf 7449731087) (lf 7449731087)) (node (lf 1693419988264583224) (lf 8781496940485470027802) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 1302559) (lf 1134999473396146216) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 7084360464600666636328) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 8781316786604770230280) (lf 16846135515) (lf 16846135515))) (node (node (lf 17985404941) (lf 3506491) (lf 17985404941) (lf 17985404941)) (node (lf 1017911383462019235) (lf 1026927930309902400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808193998979228) (lf 1035926878395613236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 90169349013516) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416589993) (lf 711652310450946072) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 936847138313863182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974965) (lf 7674539170375017906196) (lf 974965) (lf 974965))) (node (node (lf 6789122479188201341064) (lf 107212585238552) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879686313) (lf 7084360458003596869660) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 12013928496) (lf 14027432137) (lf 14027432137)) (node (lf 16846119099) (lf 7674638256163890004000) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074084997) (lf 3277083) (lf 11074084997) (lf 11074084997)) (node (lf 10805829787) (lf 131954482970736) (lf 10805829787) (lf 10805829787)) (node (lf 8254873627) (lf 1144006672785539112) (lf 8254873627) (lf 8254873627)) (node (lf 12839366271999406669852) (lf 8781388844198808289288) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 11745222791) (lf 3195205) (lf 11745222791) (lf 11745222791)) (node (lf 125906229469349) (lf 1026937276360065108) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 806229004821676040) (lf 12819325103) (lf 12819325103)) (node (lf 131956832239816) (lf 8781532961585907662860) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (node (lf 103365905588364) (lf 783709906099617816) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399305) (lf 16577101844) (lf 14027399305) (lf 14027399305)) (node (lf 2056419) (lf 103364025614356) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539877081226) (lf 900805696709787676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1482805) (lf 8412670146501176623132) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1112510066856788028) (lf 51132995510293) (lf 51132995510293)) (node (lf 1139548161054572732) (lf 8781641058972081029152) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 35736342749213) (lf 107214061633582) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 1026922981165400122) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652608147614) (lf 130851011411976) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 11879587981) (lf 3211601) (lf 11879587981) (lf 11879587981)) (node (lf 11342766215) (lf 1035953267949748324) (lf 11342766215) (lf 11342766215)) (node (lf 11806208975238511067168) (lf 1112510063367127048) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 69826572574823) (lf 8781343811501069385742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429659287) (lf 3539321) (lf 14429659287) (lf 14429659287)) (node (lf 61027123585039) (lf 711654511084814364) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794243) (lf 936847139119169562) (lf 1794243) (lf 1794243)) (node (lf 7852433461) (lf 7674566195271317061658) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 1144021518205829148) (lf 51129505521677) (lf 51129505521677)) (node (lf 9002857885867424759956) (lf 774711505487986718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 13960110160) (lf 14832803989) (lf 14832803989)) (node (lf 17114833089) (lf 8781641061171104284708) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 114362363281476) (lf 1138821)) (node (lf 121506840682637) (lf 878297596123529256) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023591) (lf 837764099965665320) (lf 2023591) (lf 2023591)) (node (lf 14363033752) (lf 8117197971152999383048) (lf 14363033752) (lf 14363033752))) (node (node (lf 13490004101) (lf 3473717) (lf 13490004101) (lf 13490004101)) (node (lf 12953329821) (lf 107214866743354) (lf 12953329821) (lf 12953329821)) (node (lf 139101174472885) (lf 1144052855360962684) (lf 139101174472885) (lf 139101174472885)) (node (lf 7852564549) (lf 7231817308207136849932) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 806225706689396750) (lf 1614019) (lf 1614019)) (node (lf 62129856716849) (lf 8781532962685419290638) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780631) (lf 107213927677976) (lf 10805780631) (lf 10805780631)) (node (lf 1369129474381430824) (lf 94568469954588) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1958095) (lf 12013830180) (lf 1958095) (lf 1958095)) (node (lf 8523849851) (lf 8781532969282489057306) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 3195157) (lf 872488965) (lf 872488965)) (node (lf 18144022421519) (lf 107214062059566) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622745) (lf 9371756729744811786280) (lf 12416622745) (lf 12416622745)) (node (lf 1794203) (lf 84671522357256) (lf 1794203) (lf 1794203))) (node (node (lf 13758603405) (lf 3244349) (lf 13758603405) (lf 13758603405)) (node (lf 10773348927599102173218) (lf 107215269593152) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4362592287) (lf 9298239979323086733370) (lf 4362592287) (lf 4362592287)) (node (lf 15504007335) (lf 7231916387398939181068) (lf 15504007335) (lf 15504007335))) (node (node (lf 83418980840616371454885892) (lf 3539303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959808035) (lf 9297870665461944008728) (lf 3959808035) (lf 3959808035)) (node (lf 44535120437257) (lf 1112510063769780238) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007715) (lf 7231844334202947633172) (lf 1007715) (lf 1007715))) (node (node (lf 50031738740763) (lf 878288799225069596) (lf 50031738740763) (lf 50031738740763)) (node (lf 16174686377) (lf 7822257242551085383708) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 990888683031461936) (lf 5839167571) (lf 5839167571)) (node (lf 8389615677) (lf 103364830920736) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 10805829775) (lf 139651064365182) (lf 10805829775) (lf 10805829775)) (node (lf 138001394393243) (lf 954858790057574446) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 8117360100739585015816) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 10805698701) (lf 3342661) (lf 10805698701) (lf 10805698701)) (node (lf 6641602578041397330052) (lf 1135023667417153620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 882780298319126536) (lf 17114325167) (lf 17114325167)) (node (lf 131956832010408) (lf 8117504218126684389388) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7822230220957885309074) (lf 3391859) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3288719399) (lf 864774697781821464) (lf 3288719399) (lf 3288719399)) (node (lf 745551) (lf 990890334245060628) (lf 745551) (lf 745551)) (node (lf 1728691) (lf 7674728321559367811092) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 85771235885084) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568007182266614972436) (lf 963856090218020892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544200348022960848916) (lf 13154312260) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1720444884832141374) (lf 8117360116132747804708) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 747680011046158471) (lf 3457321) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 53330676293663) (lf 900827139937992756) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 105564659777600) (lf 68723839311901) (lf 68723839311901)) (node (lf 193520556802128) (lf 78074720927756) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 14027071625) (lf 3162451) (lf 14027071625) (lf 14027071625)) (node (lf 11745419399) (lf 125353654681700) (lf 11745419399) (lf 11745419399)) (node (lf 12953575613) (lf 806229005090111500) (lf 12953575613) (lf 12953575613)) (node (lf 69826438291503) (lf 8117288046444081840142) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3391869) (lf 14429708439) (lf 14429708439)) (node (lf 105015240155279) (lf 6862945485923151052828) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925259) (lf 806234503990509600) (lf 1925259) (lf 1925259)) (node (lf 16443547861) (lf 90170288537626) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569877) (lf 878300893987373086) (lf 51131384569877) (lf 51131384569877)) (node (lf 466967) (lf 810742501530304542) (lf 466967) (lf 466967)) (node (lf 134705007206597) (lf 14765416540) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654890127552) (lf 107763951239216) (lf 139654890127552) (lf 139654890127552)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 120958090969136) (lf 155653)) (node (lf 121506840682651) (lf 107212987695134) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564857) (lf 94568604172318) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 15972884590) (lf 1761367) (lf 1761367))) (node (node (lf 9740205143286557491204) (lf 3309867) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10625612834976808796184) (lf 1035935128759353396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11658900736126696718364) (lf 116559776055380) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1859683) (lf 5903624713299868942348) (lf 1859683) (lf 1859683))) (node (node (lf 936845489046913160) (lf 3359063) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 22542605918217) (lf 1144039662764933220) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557105825) (lf 882803942651101196) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192058031) (lf 7231916388498450808846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (node (lf 855780697969049742) (lf 756690507358601244) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 10738393120) (lf 14832738501) (lf 14832738501)) (node (lf 1040503) (lf 96767358402586) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1204359) (lf 3244301) (lf 8781641078763290329156) (lf 1204359)) (node (lf 121508719730829) (lf 954870334661230632) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825639465) (lf 1144008874627416104) (lf 3825639465) (lf 3825639465)) (node (lf 8255152219) (lf 5682263782215928414216) (lf 8255152219) (lf 8255152219))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 303139) (lf 107214866939962) (lf 303139) (lf 303139)) (node (lf 139100905971885) (lf 8855337970971087274030) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789605) (lf 6493974566855176880140) (lf 15369789605) (lf 15369789605))) (node (node (lf 46730922074131) (lf 3514795) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716705222821) (lf 7379400274593406222360) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910847266882) (lf 882803942785318926) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175194289) (lf 8781587005880947834894) (lf 16175194289) (lf 16175194289))) (node (node (lf 101715094446217) (lf 900827138058944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 11879702701) (lf 7822203199355556839452) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 990890335318802468) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114833147) (lf 8781587012478017601562) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 2483134469) (lf 2483134469)) (node (lf 10551681742394114621454) (lf 109964250415176) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1531963) (lf 9371783751342576058408) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 6493974564656153624584) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 25840603750407) (lf 3375425) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517145063587) (lf 1026930679290298440) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 109959216627784) (lf 4228243487) (lf 4228243487)) (node (lf 16175128777) (lf 7231970430594467725324) (lf 16175128777) (lf 16175128777))) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915728511141) (lf 810742501127651352) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 846775146168942612) (lf 14027399365) (lf 14027399365)) (node (lf 2023669) (lf 7674584206371291693076) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426366930962) (lf 107213927710748) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 483379) (lf 9297996768450533867548) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 882808893070671932) (lf 14430134419) (lf 14430134419)) (node (lf 16980599005) (lf 8117450185926272122912) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 10671579279) (lf 954870335063883822) (lf 10671579279) (lf 10671579279)) (node (lf 1126003273486450842) (lf 864790096044884020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616763637916) (lf 8781496930589865377800) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 14026924169) (lf 3490121) (lf 14026924169) (lf 14026924169)) (node (lf 8412526040113757855876) (lf 125353654517856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356162593) (lf 9127780360) (lf 35738356162593) (lf 35738356162593)) (node (lf 8389533797) (lf 7674512145478718750734) (lf 8389533797) (lf 8389533797))) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (node (lf 61027123601455) (lf 1080947481506611224) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794253) (lf 846775146571595802) (lf 1794253) (lf 1794253)) (node (lf 8121131093) (lf 8117504222524730900500) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 1035935127148740636) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702591025317) (lf 1026906485001322524) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 990899676335603763) (lf 14295916741) (lf 14295916741)) (node (lf 17114816703) (lf 7674728330355460833316) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 8781641067768174051376) (lf 286727)) (node (lf 103914386186381) (lf 1080950781316562974) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564851) (lf 837756398552432670) (lf 1564851) (lf 1564851)) (node (lf 14430134423) (lf 1112510068198965328) (lf 14430134423) (lf 14430134423))) (node (node (lf 10268778631) (lf 3211569) (lf 10268778631) (lf 10268778631)) (node (lf 10805829789) (lf 1144021519816441908) (lf 10805829789) (lf 10805829789)) (node (lf 139101174472891) (lf 11543707744) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 81373255860236) (lf 15504023779) (lf 15504023779))) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (node (lf 31338833158153) (lf 1144040762276560998) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953526433) (lf 9396215820) (lf 12953526433) (lf 12953526433)) (node (lf 8855513644349823500462) (lf 8781442890692871716878) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330428900450345598996) (lf 3506559) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781505959783715618958) (lf 810742501396086812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 936836691409895456) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 7231970438291049119770) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335435) (lf 3162383) (lf 8781641085360360095824) (lf 1335435)) (node (lf 8117414157133615939724) (lf 1035935127954047016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543129) (lf 783718700582027304) (lf 4362543129) (lf 4362543129)) (node (lf 12765696388745191374874) (lf 81372987424776) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 11208532131) (lf 954870336271843392) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 8412580087702768582708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369543845) (lf 7674566187574735667212) (lf 15369543845) (lf 15369543845))) (node (node (lf 29138736029701) (lf 3424613) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416524453) (lf 6641539518842936737816) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 9530433550) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974481) (lf 6936669407425293664276) (lf 1974481) (lf 1974481))) (node (node (lf 10805780617) (lf 1026927927625547800) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607919) (lf 9297942725255005323292) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052884099144) (lf 882803945067020336) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 17114816747) (lf 8117306070738196004896) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 4630814725) (lf 4630814725)) (node (lf 88521357615255) (lf 125357413204068) (lf 88521357615255) (lf 88521357615255)) (node (lf 8254890043) (lf 1080956277062631464) (lf 8254890043) (lf 8254890043)) (node (lf 53332555767837) (lf 90169080578056) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1216014783430770703) (lf 3522881) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 99517413531813) (lf 1135017070347386952) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 806221308240166920) (lf 12953575599) (lf 12953575599)) (node (lf 16175112361) (lf 107761535320076) (lf 16175112361) (lf 16175112361))) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 846773498580074636) (lf 94568201519128) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490495625) (lf 9932529684) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 7674638249566820237332) (lf 2007219) (lf 2007219))) (node (node (lf 8043492070650799079562) (lf 837755301926486044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532083) (lf 9298023790048298139676) (lf 1532083) (lf 1532083)) (node (lf 51132995624981) (lf 12617441340) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549821) (lf 130852622024736) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (node (lf 7010483411371519295630) (lf 1035935128356700206) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026781) (lf 1135006073687605300) (lf 35738222026781) (lf 35738222026781)) (node (lf 139652608213198) (lf 8781532959386884407304) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 10805682313) (lf 3293515) (lf 10805682313) (lf 10805682313)) (node (lf 6912598055) (lf 13087211616) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568176) (lf 936823497270362120) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 24428642404) (lf 7231817309306648477710) (lf 24428642404) (lf 24428642404))) (node (node (lf 5838725143) (lf 3449251) (lf 5838725143) (lf 5838725143)) (node (lf 4228243471) (lf 6862900449926877265948) (lf 4228243471) (lf 4228243471)) (node (lf 1794255) (lf 12013748250) (lf 1794255) (lf 1794255)) (node (lf 8389566517) (lf 6936696432321592819738) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 107212853674012) (lf 33537319477269) (lf 33537319477269)) (node (lf 134702322458773) (lf 9372026939125384740892) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 1071964475467087940) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114816751) (lf 130852890460196) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 114361826410556) (lf 548899)) (node (lf 103914654638229) (lf 1144021518340046878) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564823) (lf 86869472444446) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 7231754255613330292744) (lf 14430052505) (lf 14430052505))) (node (node (lf 110511187370119) (lf 3375413) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953329823) (lf 954870335869190202) (lf 12953329823) (lf 12953329823)) (node (lf 139100906021021) (lf 131952939040880) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 5903651734897633214476) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3244381) (lf 10134659219) (lf 10134659219)) (node (lf 10920724715757726105608) (lf 1144046259834699888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 565315) (lf 990890333708189708) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 107761669537806) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 878288798956634136) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695688745) (lf 94568469757980) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712335) (lf 882803944261713956) (lf 1712335) (lf 1712335)) (node (lf 1693419988264583224) (lf 107762474844186) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 18144022454295) (lf 1135014319756378152) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120639513) (lf 810740298346299432) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 6493947543058389352456) (lf 14832853147) (lf 14832853147))) (node (node (lf 147336437276676) (lf 3522875) (lf 147336437276676) (lf 147336437276676)) (node (lf 1351717) (lf 1035935129564659776) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9298239976024551850036) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 7674584201973245181964) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 83418980732527781374738436) (lf 3408231) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879653513) (lf 8412426949922274918424) (lf 11879653513) (lf 11879653513)) (node (lf 8412670170696942895236) (lf 936826795805245454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007733) (lf 8117261028144852451348) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 1269787) (lf 1269787)) (node (lf 12953460909) (lf 8855247889082935050268) (lf 12953460909) (lf 12953460909)) (node (lf 16174948557) (lf 11812134960) (lf 16174948557) (lf 16174948557)) (node (lf 9372081034554964132026) (lf 8117360113933724549152) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221568645) (lf 3293467) (lf 13221568645) (lf 13221568645)) (node (lf 88521357582479) (lf 13087637624) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 9372080988917983051816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 7231916385199915925512) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 11745353871) (lf 3227973) (lf 11745353871) (lf 11745353871)) (node (lf 125905424130181) (lf 1035944475614822484) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325087) (lf 806234502379896840) (lf 12819325087) (lf 12819325087)) (node (lf 131956832239784) (lf 114358605185036) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (node (lf 103365704188044) (lf 810731502253277208) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027399305) (lf 936847138716516372) (lf 14027399305) (lf 14027399305)) (node (lf 2056371) (lf 8117414150532183326740) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 33538661720085) (lf 8855392004271011168284) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045589) (lf 1071960077420576828) (lf 64327672045589) (lf 64327672045589)) (node (lf 2089087) (lf 7231916400593078714404) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3375401) (lf 11208302727) (lf 11208302727)) (node (lf 53328528793629) (lf 1135014320159031342) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860061) (lf 102266125090874) (lf 68723570860061) (lf 68723570860061)) (node (lf 139652339712158) (lf 8117504215927661133832) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 14027071629) (lf 3244369) (lf 14027071629) (lf 14027071629)) (node (lf 15503532199) (lf 1035953271707844708) (lf 15503532199) (lf 15503532199)) (node (lf 11806208974138999439392) (lf 1071955126732570632) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 62129856897103) (lf 7231844330904412749838) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 91277957943850287122137102) (lf 774711505353768988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925315) (lf 1112503467505221658) (lf 1925315) (lf 1925315)) (node (lf 16980549861) (lf 8117288053041151606810) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384602653) (lf 94568604327966) (lf 51131384602653) (lf 51131384602653)) (node (lf 9002839869819446395028) (lf 6641584558137745408030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 13959618640) (lf 16443416773) (lf 16443416773)) (node (lf 17114734785) (lf 103365904662576) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 120959433146436) (lf 1204357)) (node (lf 121508719763613) (lf 878300894658461736) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023575) (lf 864785697729937448) (lf 2023575) (lf 2023575)) (node (lf 14362935448) (lf 5682236760618164142088) (lf 14362935448) (lf 14362935448))) (node (node (lf 110511187370117) (lf 3506485) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953329817) (lf 1026922978950807610) (lf 12953329817) (lf 12953329817)) (node (lf 106115557073053) (lf 810743596881182766) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564517) (lf 84671790792716) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161240211) (lf 3318163) (lf 14161240211) (lf 14161240211)) (node (lf 11342766245) (lf 5829873772398985314328) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 806229005224329230) (lf 1728707) (lf 1728707)) (node (lf 7583965233) (lf 114358739402766) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893321) (lf 878297595049787416) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333678120) (lf 1135001674567352348) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1695887) (lf 11006828580) (lf 1695887) (lf 1695887)) (node (lf 8389615707) (lf 114359544709146) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 1409359877) (lf 1409359877)) (node (lf 34636831121423) (lf 107214464712756) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526441) (lf 7084387486198430908456) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 7674539163777948139528) (lf 14698569883) (lf 14698569883))) (node (node (lf 13758734477) (lf 3277117) (lf 13758734477) (lf 13758734477)) (node (lf 10773348921001831055364) (lf 1135014321366990912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8523358271) (lf 105561170116672) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 96766418878476) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840616371656237060) (lf 3178861) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 19998818338) (lf 774711505085333528) (lf 19998818338) (lf 19998818338)) (node (lf 180325276262468) (lf 1071955127135223822) (lf 180325276262468) (lf 180325276262468)) (node (lf 1007699) (lf 87970862596116) (lf 1007699) (lf 1007699))) (node (node (lf 50031738707987) (lf 756690508633669660) (lf 50031738707987) (lf 50031738707987)) (node (lf 16174817457) (lf 837755299040804892) (lf 16174817457) (lf 16174817457)) (node (lf 6107603027) (lf 1071953475719815216) (lf 6107603027) (lf 6107603027)) (node (lf 8389566557) (lf 8117414157129253093408) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 12819112095) (lf 878300895061114926) (lf 12819112095) (lf 12819112095)) (node (lf 138001528610971) (lf 95669055127598) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053652125) (lf 8781442887394336833544) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 11879440525) (lf 3375433) (lf 11879440525) (lf 11879440525)) (node (lf 8412526040113757855906) (lf 1144030866671910996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 882803942382665736) (lf 17114325151) (lf 17114325151)) (node (lf 131956697792680) (lf 8781587004781436207116) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 7822230218758660702340) (lf 3424627) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228259887) (lf 864774699392434200) (lf 4228259887) (lf 4228259887)) (node (lf 745539) (lf 1071955127537877012) (lf 745539) (lf 745539)) (node (lf 9224480056518695862450) (lf 8117450179329202356244) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521691) (lf 107212853477404) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568025196665124454420) (lf 1080949679992864796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879316) (lf 16577495108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1720444884832075838) (lf 8781442902787499622436) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1122313) (lf 3522857) (lf 1122313) (lf 1122313)) (node (lf 35736342732825) (lf 954870335466537012) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810909) (lf 1080969475228827712) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401323032608) (lf 7674485122781442850828) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 14027202697) (lf 3342675) (lf 14027202697) (lf 14027202697)) (node (lf 15503581351) (lf 125357412778084) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 1112477078286237708) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503584177088541540430) (lf 6493992582353198022670) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131404458762415) (lf 7084306414808068325404) (lf 131404458762415) (lf 131404458762415)) (node (lf 8634058124478226382986) (lf 882803943993278496) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16443547829) (lf 7674584209669826576410) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 878304192522305566) (lf 51131384569869) (lf 51131384569869)) (node (lf 516135) (lf 837764099294576670) (lf 516135) (lf 516135)) (node (lf 121510330671253) (lf 14764925020) (lf 121510330671253) (lf 121510330671253)) (node (lf 17047716032) (lf 7674728336952530599984) (lf 17047716032) (lf 17047716032)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 130853695766576) (lf 286725)) (node (lf 86322065875085) (lf 1026907585788018718) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515687) (lf 7084360459103108497438) (lf 1515687) (lf 1515687)) (node (lf 1540295949585891350) (lf 16577839214) (lf 1540295949585891350) (lf 1540295949585891350))) (node (node (lf 9740205152082650513412) (lf 3326251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10625756950164884652056) (lf 1080971125033140276) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187765) (lf 1026937274816561236) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483))) (node (node (lf 936845490254889100) (lf 3408215) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 26940786663433) (lf 1080990367493259366) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953559217) (lf 1112496869495832588) (lf 12953559217) (lf 12953559217)) (node (lf 140203907735727) (lf 96766553096206) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619751945) (lf 3408255) (lf 18143619751945) (lf 18143619751945)) (node (lf 1071961176731410598) (lf 9297915703657241051164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13758931085) (lf 16577200160) (lf 13758931085) (lf 13758931085)) (node (lf 974951) (lf 7674638252865355120666) (lf 974951) (lf 974951)))) (node (node (node (lf 1335431) (lf 3260685) (lf 120960238452816) (lf 1335431)) (node (lf 6936696433977169445004) (lf 107213658783784) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 3825639449) (lf 6641611585233067819048) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 6493920521460625080328) (lf 6241869851) (lf 6241869851))) (node (node (lf 1155211) (lf 3473719) (lf 1155211) (lf 1155211)) (node (lf 6644080675) (lf 1135014320964337722) (lf 6644080675) (lf 6644080675)) (node (lf 139100905971869) (lf 1080959575597514798) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 6936696424625011425292) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 29139004465171) (lf 3539297) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318121808009) (lf 7822122132363240767512) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953868501719538221060) (lf 882783600276701198) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175194321) (lf 8781641049076476379150) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268876937) (lf 954870333587488792) (lf 10268876937) (lf 10268876937)) (node (lf 106114751783081) (lf 783712103512260636) (lf 106114751783081) (lf 106114751783081)) (node (lf 62128917192777) (lf 990882085961695268) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980599019) (lf 7231862355198526914592) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 4630618117) (lf 4630618117)) (node (lf 10551816850933027127318) (lf 116561320181844) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228358203) (lf 864783495485456424) (lf 4228358203) (lf 4228358203)) (node (lf 68725718605909) (lf 7231844327605877866504) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1215997190170861574) (lf 3408193) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 125905424130211) (lf 1035937878545055816) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341871) (lf 1080980466318442580) (lf 8523341871) (lf 8523341871)) (node (lf 16175128745) (lf 103363488743436) (lf 16175128745) (lf 16175128745))) (node (node (lf 117108525670547) (lf 3342701) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390243469) (lf 864785696656195608) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 882786895388893204) (lf 14027399365) (lf 14027399365)) (node (lf 2056437) (lf 8781388850795878055956) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426501148690) (lf 783712106397941788) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 417827) (lf 9371783744745506291740) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 1112496872717058108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980598973) (lf 8781532972581023940640) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1006706695) (lf 3244321) (lf 1006706695) (lf 1006706695)) (node (lf 12819095707) (lf 107214061436974) (lf 12819095707) (lf 12819095707)) (node (lf 1126004372998078618) (lf 98967590010932) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298154428528259072156) (lf 107761266884616) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 11879587983) (lf 3162443) (lf 11879587983) (lf 11879587983)) (node (lf 1368103) (lf 125357412614240) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 16577003528) (lf 35738222010417) (lf 35738222010417)) (node (lf 200119438671972) (lf 8117234003248553295886) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 5838675991) (lf 3375481) (lf 5838675991) (lf 5838675991)) (node (lf 61026184060943) (lf 6198817663272125448220) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925325) (lf 1112492472388780058) (lf 1925325) (lf 1925325)) (node (lf 8121131061) (lf 8781587009179482718228) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 1080949679992627228) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996881045) (lf 1035913684256079900) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 990899682174271556) (lf 14295916693) (lf 14295916693)) (node (lf 2089199) (lf 8117450188125295378468) (lf 2089199) (lf 2089199))))) (node (node (node (node (lf 548871) (lf 3326211) (lf 107764756545596) (lf 548871)) (node (lf 121506572230797) (lf 1080971123556745246) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466535) (lf 864777996316704798) (lf 1466535) (lf 1466535)) (node (lf 1761431) (lf 1071971072536854608) (lf 1761431) (lf 1761431))) (node (node (lf 11342520455) (lf 3244337) (lf 11342520455) (lf 11342520455)) (node (lf 106113677910173) (lf 864793392365174842) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399665325) (lf 138550008840288) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 31339370061833) (lf 131950724448368) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953460897) (lf 16577036300) (lf 12953460897) (lf 12953460897)) (node (lf 9372026984762365821102) (lf 7231970431693979353102) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345598984) (lf 3539327) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071961176664227982) (lf 837764099160358940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747535) (lf 1112503467907874848) (lf 7449747535) (lf 7449747535)) (node (lf 2023639) (lf 103364428267546) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597579) (lf 3211535) (lf 1597579) (lf 1597579)) (node (lf 8117414155484147122316) (lf 1080971124227833896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8120705081) (lf 9297942731852075089960) (lf 8120705081) (lf 8120705081)) (node (lf 1810651) (lf 7674512142180183867400) (lf 1810651) (lf 1810651))) (node (node (lf 147336437276676) (lf 3391803) (lf 147336437276676) (lf 147336437276676)) (node (lf 15235063971) (lf 107215269396544) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 1080962874132398132) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 8117288045344570212364) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (node (lf 11342749833) (lf 7084261376612771282968) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172896167502018) (lf 16577052686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974449) (lf 7231817312605183361044) (lf 1974449) (lf 1974449))) (node (node (lf 12416458905) (lf 1080947480969371672) (lf 12416458905) (lf 12416458905)) (node (lf 16174686383) (lf 9371729701549977747484) (lf 16174686383) (lf 16174686383)) (node (lf 1513271053890756686) (lf 1112496871911751728) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17114816699) (lf 8781388857392947822624) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9463472261) (lf 3162395) (lf 9463472261) (lf 9463472261)) (node (lf 88521357615247) (lf 126456924831846) (lf 88521357615247) (lf 88521357615247)) (node (lf 67624059232283) (lf 92367030583336) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725987057693) (lf 7674584199774221926408) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 9961593105864873598982) (lf 3547567) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 95119098552453) (lf 1144024269602144328) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 806222407751811080) (lf 12953575583) (lf 12953575583)) (node (lf 15369576617) (lf 7674728317161321299980) (lf 15369576617) (lf 15369576617))) (node (node (lf 99516071190661) (lf 3309935) (lf 99516071190661) (lf 99516071190661)) (node (lf 103365905588388) (lf 6641611576436974796824) (lf 103365905588388) (lf 103365905588388)) (node (lf 13490495625) (lf 12013699092) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 8117360107336654782484) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539944263818) (lf 878304192388087836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466531) (lf 7822320292945868685340) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 16577429564) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980353213) (lf 8117504229121800667168) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 1318945) (lf 1080959575597277230) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 864793394579767354) (lf 68723839311931) (lf 68723839311931)) (node (lf 119861130412190) (lf 114358336749576) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 11879424137) (lf 3342667) (lf 11879424137) (lf 11879424137)) (node (lf 11342766243) (lf 138551552344160) (lf 11342766243) (lf 11342766243)) (node (lf 11806208975238779568160) (lf 1112503466297262088) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 200119438671972) (lf 84671925010446) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 10268893331) (lf 3473785) (lf 10268893331) (lf 10268893331)) (node (lf 7449468943) (lf 7084261378811794538524) (lf 7449468943) (lf 7449468943)) (node (lf 1925327) (lf 10335739930) (lf 1925327) (lf 1925327)) (node (lf 7852564565) (lf 7231844337501482516506) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521685) (lf 1134992877333479452) (lf 51129505521685) (lf 51129505521685)) (node (lf 6936804533563976614036) (lf 1134992876326813724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804037) (lf 1112519962998456388) (lf 14832804037) (lf 14832804037)) (node (lf 17114718399) (lf 8117504231320823922724) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 120958896275516) (lf 9518817198302440767492)) (node (lf 121506840682645) (lf 107213927809064) (lf 121506840682645) (lf 121506840682645)) (node (lf 2023615) (lf 783720904437121064) (lf 2023615) (lf 2023615)) (node (lf 14295834777) (lf 76974940848136) (lf 14295834777) (lf 14295834777))) (node (node (lf 10268778629) (lf 3391797) (lf 10268778629) (lf 10268778629)) (node (lf 10805813401) (lf 963877535123947578) (lf 10805813401) (lf 10805813401)) (node (lf 106115557138605) (lf 138550008840312) (lf 106115557138605) (lf 106115557138605)) (node (lf 6778806341) (lf 6493947545257412608012) (lf 6778806341) (lf 6778806341))) (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (node (lf 10920724719606218145800) (lf 138551552344184) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 680003) (lf 1071955127001006092) (lf 680003) (lf 680003)) (node (lf 7584211025) (lf 7674728318260832927758) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893333) (lf 756688304778575896) (lf 10268893333) (lf 10268893333)) (node (lf 62126769446959) (lf 1026915283510263836) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 1112496871106445348) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161144) (lf 7674728324857902694426) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 18144022454287) (lf 1144021519011135528) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 810740299956912168) (lf 12953526453) (lf 12953526453)) (node (lf 1794259) (lf 6936669400828223897608) (lf 1794259) (lf 1794259))) (node (node (lf 11610988677) (lf 3178813) (lf 11610988677) (lf 11610988677)) (node (lf 55528894308389) (lf 1080969471201927232) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 864793389479493690) (lf 4362592315) (lf 4362592315)) (node (lf 1612353544697692198) (lf 8117306059743079727116) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 83418980840616371656237074) (lf 3424615) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416524425) (lf 8855148807692109463576) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172895966150788) (lf 1112503466699915278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958563) (lf 6493974571253223391252) (lf 958563) (lf 958563))) (node (node (lf 32437673631771) (lf 1144021517937393688) (lf 32437673631771) (lf 32437673631771)) (node (lf 16174686381) (lf 9297969746852769595420) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 16577331248) (lf 16174948553) (lf 16174948553)) (node (lf 2072701) (lf 8781442900588476366880) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3326235) (lf 10000375941) (lf 10000375941)) (node (lf 10805829783) (lf 138550008840259) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 810743601981456430) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492372788973043740) (lf 96766150443016) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 7600842271574514024582) (lf 3260741) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 125906229502117) (lf 1080980471888609364) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 806241099449761800) (lf 17114325179) (lf 17114325179)) (node (lf 1080990369708572840) (lf 120955675049996) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846773498580074636) (lf 8855247886883911794712) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646729) (lf 1112503467102568468) (lf 1646729) (lf 1646729)) (node (lf 1859795) (lf 8781496937186935144468) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 954848892238331932) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025198314593337380) (lf 954848890963263516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 13153894451) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884832141422) (lf 96768029491236) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 10134610055) (lf 3408169) (lf 10134610055) (lf 10134610055)) (node (lf 35736342749209) (lf 878304193998700596) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977629) (lf 1135009372222488634) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144034166482518174) (lf 8781587002582412951560) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 14027202701) (lf 3293521) (lf 14027202701) (lf 14027202701)) (node (lf 11745419427) (lf 1080989264223535204) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421873) (lf 806222408020246540) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856897071) (lf 87970459942926) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 97318524477583) (lf 6420223628153316507676) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 990890334647713818) (lf 1925339) (lf 1925339)) (node (lf 16980549845) (lf 8781370839695903424538) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 107213927727134) (lf 33537050976269) (lf 33537050976269)) (node (lf 9002857884217955877012) (lf 756691605259616286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 16577593424) (lf 14295802005) (lf 14295802005)) (node (lf 16980517057) (lf 8117414165925346115632) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 130855037943876) (lf 1335429)) (node (lf 103914386137229) (lf 878304193193394216) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361316282518) (lf 1026915284315570216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14228717720) (lf 78074452492296) (lf 14228717720) (lf 14228717720))) (node (node (lf 11342651529) (lf 3522869) (lf 11342651529) (lf 11342651529)) (node (lf 864779649745649816) (lf 1026927929907249210) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472877) (lf 7084387489496965791790) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778560549) (lf 7674539165976971395084) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318121824393) (lf 6198808653873847435288) (lf 97318121824393) (lf 97318121824393)) (node (lf 1859779) (lf 720654013691068430) (lf 1859779) (lf 1859779)) (node (lf 1657386792661942320) (lf 120955809267726) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88520954912905) (lf 878300893584719896) (lf 88520954912905) (lf 88520954912905)) (node (lf 1369155862660497448) (lf 1144008873822109724) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16040714383) (lf 16577232932) (lf 16040714383) (lf 16040714383)) (node (lf 8389615675) (lf 120956614574106) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 2483101701) (lf 2483101701)) (node (lf 17044242358287) (lf 102266125246522) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526425) (lf 837761896110571560) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 8117261021547782684680) (lf 16846119067) (lf 16846119067))) (node (node (lf 112711552966797) (lf 3309885) (lf 112711552966797) (lf 112711552966797)) (node (lf 10773348927598900822020) (lf 1144021520621748288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228341807) (lf 1144019866924875840) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 7674638245168773726220) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86321931657363) (lf 3195245) (lf 86321931657363) (lf 86321931657363)) (node (lf 19998916654) (lf 6641584554839210524696) (lf 19998916654) (lf 19998916654)) (node (lf 180324806459400) (lf 806229005626982420) (lf 180324806459400) (lf 180324806459400)) (node (lf 1007667) (lf 7674566191972782178324) (lf 1007667) (lf 1007667))) (node (node (lf 10404224882845128286226) (lf 878294296783290396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827497320616) (lf 8412553052910864777244) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 102157552558725185994768402) (lf 1071955129416925232) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566525) (lf 8781496943784004911136) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 13221666949) (lf 13221666949)) (node (lf 87421577519247) (lf 878304193596047406) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295844221082) (lf 1080959579624177710) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135028616763703500) (lf 7231970428395444469768) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 14026924173) (lf 3408201) (lf 14026924173) (lf 14026924173)) (node (lf 8412490009117514285188) (lf 1080981571400237142) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9371810785588751483038) (lf 882780301741817864) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040943843) (lf 6936642382528994508814) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957683957892) (lf 3473779) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719375) (lf 900803494800850968) (lf 3288719375) (lf 3288719375)) (node (lf 181425459019842) (lf 806234503587856410) (lf 181425459019842) (lf 181425459019842)) (node (lf 2007157) (lf 114359142055956) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 1026906486276390940) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916265447589) (lf 85769960816668) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 936856486645727300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884563640382) (lf 7231970443788607258660) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 40134925950983) (lf 3162411) (lf 40134925950983) (lf 40134925950983)) (node (lf 53328528777241) (lf 107214464090164) (lf 53328528777241) (lf 53328528777241)) (node (lf 11658630518499585720348) (lf 1135012670757371968) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 193520556802080) (lf 8117206980551277395980) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 14027202721) (lf 3391829) (lf 14027202721) (lf 14027202721)) (node (lf 15503515783) (lf 1135032459752079460) (lf 15503515783) (lf 15503515783)) (node (lf 12953575601) (lf 806234502648332300) (lf 12953575601) (lf 12953575601)) (node (lf 13503584177088541540398) (lf 90169483231246) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 131403519221903) (lf 7822176177757792567324) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432133) (lf 1112496870838009888) (lf 14027432133) (lf 14027432133)) (node (lf 16443416757) (lf 8117306067439661121562) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223397525) (lf 878307491057238046) (lf 88521223397525) (lf 88521223397525)) (node (lf 516119) (lf 864785697058848798) (lf 516119) (lf 516119)) (node (lf 134705007206549) (lf 16577691740) (lf 134705007206549) (lf 134705007206549)) (node (lf 139654890127552) (lf 8117450194722365145136) (lf 139654890127552) (lf 139654890127552)))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 8117504237917893689392) (lf 548869)) (node (lf 103914386186389) (lf 1026927928028200990) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515671) (lf 810734800788160542) (lf 1515671) (lf 1515671)) (node (lf 1540295949585891350) (lf 990906273405468723) (lf 1540295949585891350) (lf 1540295949585891350))) (node (node (lf 9740205152083657170950) (lf 3457327) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10625756967207516225564) (lf 107214464286772) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187757) (lf 1135023665873649748) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778806307) (lf 6936642381429482881036) (lf 6778806307) (lf 6778806307))) (node (node (lf 936845490254889096) (lf 3424599) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 31339370061861) (lf 126456924405862) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953559201) (lf 9395658764) (lf 12953559201) (lf 12953559201)) (node (lf 140203773452463) (lf 7674638246268285353998) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31338296188949) (lf 3441023) (lf 31338296188949) (lf 31338296188949)) (node (lf 1071953480082833550) (lf 9371702679952213475356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832738445) (lf 936836688792412192) (lf 14832738445) (lf 14832738445)) (node (lf 974935) (lf 8117360110635189665818) (lf 974935) (lf 974935)))) (node (node (node (lf 1597575) (lf 3293453) (lf 130855843250256) (lf 1597575)) (node (lf 8117288054694580748428) (lf 1026913083346157608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8120639541) (lf 6862972514117985091624) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 6936642379230459625480) (lf 6107586587) (lf 6107586587))) (node (node (lf 1171595) (lf 3506487) (lf 1171595) (lf 1171595)) (node (lf 319523) (lf 1144021520219095098) (lf 319523) (lf 319523)) (node (lf 139100905906333) (lf 95665565466670) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 7231844329804901122060) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3342691) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879653541) (lf 8855139800492854706200) (lf 11879653541) (lf 11879653541)) (node (lf 11953940559313576148996) (lf 9529876494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194289) (lf 5903651739295679725588) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393365) (lf 107212585041944) (lf 12416393365) (lf 12416393365)) (node (lf 11879702697) (lf 8855220867485170778140) (lf 11879702697) (lf 11879702697)) (node (lf 12396716473473078771784) (lf 1112510065246175268) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980599003) (lf 90170691190816) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 2483200005) (lf 2483200005)) (node (lf 10551816850933027127310) (lf 13087637600) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638710399003) (lf 9298023796645367906344) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605853) (lf 87970057289736) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1216014782356905990) (lf 3440961) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 99517413499043) (lf 1080973874818842696) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 126451891093600) (lf 8523341855) (lf 8523341855)) (node (lf 15503794345) (lf 8117414146134136815628) (lf 15503794345) (lf 15503794345))) (node (node (lf 86321931657349) (lf 3162479) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915728511117) (lf 94568201322520) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 882803943187972116) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007267) (lf 7231916391796985692180) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 878297595318222876) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 864776896805077020) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 12616958003) (lf 1744981) (lf 1744981)) (node (lf 139105067049149) (lf 114359947362336) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1543577607) (lf 3277089) (lf 1543577607) (lf 1543577607)) (node (lf 10671546511) (lf 1026916381881040942) (lf 10671546511) (lf 10671546511)) (node (lf 1548349) (lf 1026919682630516788) (lf 1548349) (lf 1548349)) (node (lf 1135028616360984732) (lf 7674728314962298044424) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 14027071631) (lf 3195211) (lf 14027071631) (lf 14027071631)) (node (lf 3154452519) (lf 126456924258400) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 936823494652878856) (lf 35738221944865) (lf 35738221944865)) (node (lf 24428544100) (lf 6493947546356924235790) (lf 24428544100) (lf 24428544100))) (node (node (lf 2080563219) (lf 3408249) (lf 2080563219) (lf 2080563219)) (node (lf 3154436111) (lf 774706007795548188) (lf 3154436111) (lf 3154436111)) (node (lf 1679499) (lf 882803943590625306) (lf 1679499) (lf 1679499)) (node (lf 8389566565) (lf 8781641052375011262484) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 1080971123422527516) (lf 51131384569883) (lf 51131384569883)) (node (lf 134702859460773) (lf 1080949680529866780) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785989) (lf 1112510067393658948) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114718399) (lf 114360215797796) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 8117450201319434911804) (lf 286739)) (node (lf 121508719730843) (lf 107212987891742) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466519) (lf 900806793335734302) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 1071977669606621276) (lf 14430150857) (lf 14430150857))) (node (node (lf 13490004103) (lf 3309873) (lf 13490004103) (lf 13490004103)) (node (lf 10805829785) (lf 878307492936286266) (lf 10805829785) (lf 10805829785)) (node (lf 103916399599773) (lf 125355869274212) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 8117234002149041668108) (lf 15504007331) (lf 15504007331))) (node (node (lf 5570207763) (lf 3178845) (lf 5570207763) (lf 5570207763)) (node (lf 10920724719606218145828) (lf 131954482544752) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7121298999747529801888) (lf 936847138179645452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9372026984762097385646) (lf 103363622961166) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10330428900450345582600) (lf 702645114081869848) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1450033) (lf 864785696924631068) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 806241101328810020) (lf 5436465167) (lf 5436465167)) (node (lf 206716307161204) (lf 8117414153830718210074) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 8117414157133615890572) (lf 107213658980392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3825541145) (lf 6862999535715749363752) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 8117233999950018412552) (lf 14832853203) (lf 14832853203))) (node (node (lf 17985282052) (lf 3440955) (lf 17985282052) (lf 17985282052)) (node (lf 15235080355) (lf 1026926277485690944) (lf 15235080355) (lf 15235080355)) (node (lf 9298010295745849426076) (lf 98964100350004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099004218327990436) (lf 8781370831999322030092) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46732801187861) (lf 3506533) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716705222793) (lf 7379409281792660979736) (lf 101716705222793) (lf 101716705222793)) (node (lf 7822338331541218279556) (lf 936826793187762190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16174948529) (lf 84672327663636) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393353) (lf 1080971123154092056) (lf 12416393353) (lf 12416393353)) (node (lf 106114751766697) (lf 6862999529118679597084) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271053890756680) (lf 11811577904) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16846250171) (lf 96767761055776) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 10000343173) (lf 10000343173)) (node (lf 105014166282395) (lf 131952938975299) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341787) (lf 1134999473396580392) (lf 4228341787) (lf 4228341787)) (node (lf 68725718556701) (lf 8117306057544056471560) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 10671480967) (lf 3178821) (lf 10671480967) (lf 10671480967)) (node (lf 125905692598437) (lf 116561319559252) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 806225706286743560) (lf 17114341567) (lf 17114341567)) (node (lf 16174882985) (lf 8117450174931155845132) (lf 16174882985) (lf 16174882985))) (node (node (lf 117108257235077) (lf 3342703) (lf 117108257235077) (lf 117108257235077)) (node (lf 96768634421388) (lf 8855220865286147522584) (lf 96768634421388) (lf 96768634421388)) (node (lf 1712329) (lf 9933086740) (lf 1712329) (lf 1712329)) (node (lf 2023651) (lf 7231970434992514236436) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 878307490923020316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466515) (lf 954848889352650780) (lf 1466515) (lf 1466515)) (node (lf 64327672045637) (lf 990895284127760444) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664395965) (lf 8781587015776552484896) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 18144022470681) (lf 1080971124630487086) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504349) (lf 954865387127341114) (lf 33539064504349) (lf 33539064504349)) (node (lf 139652608213150) (lf 120955406614536) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 14026907785) (lf 3178833) (lf 14026907785) (lf 14026907785)) (node (lf 11745435815) (lf 139651063988320) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779502624) (lf 990890333439754248) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1957999) (lf 7674539167076483022862) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (node (lf 61026049777679) (lf 8855148809891132719132) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695883) (lf 16577151002) (lf 1695883) (lf 1695883)) (node (lf 7852564533) (lf 87971265249306) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 1135014318951071772) (lf 33537319477261) (lf 33537319477261)) (node (lf 9002857885867424759972) (lf 1144000075715772444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482325) (lf 13959299123) (lf 16443482325) (lf 16443482325)) (node (lf 17114833137) (lf 8781587017975575740452) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 130854501072956) (lf 1106053)) (node (lf 103914654638221) (lf 783718703467708456) (lf 103914654638221) (lf 103914654638221)) (node (lf 1368215) (lf 810742502201393192) (lf 1368215) (lf 1368215)) (node (lf 14363033800) (lf 7674476113383164837896) (lf 14363033800) (lf 14363033800))) (node (node (lf 11342520453) (lf 3424565) (lf 11342520453) (lf 11342520453)) (node (lf 106113677893785) (lf 102263910301754) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 139649520484472) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806309) (lf 6936669403027247153164) (lf 6778806309) (lf 6778806309))) (node (node (lf 14161191059) (lf 3293533) (lf 14161191059) (lf 14161191059)) (node (lf 97318121824421) (lf 139651063988344) (lf 97318121824421) (lf 97318121824421)) (node (lf 811075) (lf 1112519959240359948) (lf 811075) (lf 811075)) (node (lf 7584210993) (lf 8117450176030667472910) (lf 7584210993) (lf 7584210993))) (node (node (lf 88520954929289) (lf 878294296514854936) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446953) (lf 1080958479038808092) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448463) (lf 11006271524) (lf 14027448463) (lf 14027448463)) (node (lf 2056315) (lf 8117450182627737239578) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 34636831121435) (lf 95669055479854) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622761) (lf 9297969753449839362088) (lf 12416622761) (lf 12416622761)) (node (lf 2056411) (lf 7231817306008113594376) (lf 2056411) (lf 2056411))) (node (node (lf 11611119757) (lf 3195197) (lf 11611119757) (lf 11611119757)) (node (lf 10773132748219717271556) (lf 1080971125838446656) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4362592303) (lf 102262635233338) (lf 4362592303) (lf 4362592303)) (node (lf 16040911075) (lf 6936768482219049484300) (lf 16040911075) (lf 16040911075))) (node (node (lf 83418980840614172431630340) (lf 3457383) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6789194545579406164104) (lf 711652312061558808) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 990890333842407438) (lf 1646665) (lf 1646665)) (node (lf 958547) (lf 6936696429023057936404) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 711654512359882780) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953460905) (lf 7084387479601361141788) (lf 12953460905) (lf 12953460905)) (node (lf 1080978823360118984) (lf 990888681219186736) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8389615709) (lf 7231970441589584003104) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 105014166282383) (lf 138551552737404) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001528627387) (lf 864786797510000686) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492374438441811996) (lf 7674638242969750470664) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 9597722761) (lf 3293509) (lf 9597722761) (lf 9597722761)) (node (lf 125906229436549) (lf 116561319755860) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 846775145363636232) (lf 12819226783) (lf 12819226783)) (node (lf 126459139653800) (lf 130851279847436) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 7822122132367603810436) (lf 3359091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 810731503863889944) (lf 1433647) (lf 1433647)) (node (lf 647235) (lf 990873288056397844) (lf 647235) (lf 647235)) (node (lf 1859763) (lf 107762072190996) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 954870333855924252) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337364) (lf 9371900838335818137628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 13154803780) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14093884496544902529086) (lf 7674638258362913259556) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 11208351879) (lf 11208351879)) (node (lf 53328528793625) (lf 878307492533633076) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311925) (lf 1144016571477246010) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 8781641045777941495816) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11879587977) (lf 3342673) (lf 11879587977) (lf 11879587977)) (node (lf 15503515811) (lf 1080989267981631588) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421857) (lf 806225706555179020) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826572574767) (lf 7674566188674247294990) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 3375485) (lf 10671546503) (lf 10671546503)) (node (lf 131403519221927) (lf 6641584557038233780252) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794187) (lf 1071955127940530202) (lf 1794187) (lf 1794187)) (node (lf 16980549813) (lf 6493992588950267789338) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 878297595452440606) (lf 51129237020685) (lf 51129237020685)) (node (lf 516153) (lf 783720903766032414) (lf 516153) (lf 516153)) (node (lf 16443416725) (lf 14764703795) (lf 16443416725) (lf 16443416725)) (node (lf 17047716080) (lf 8781496952580097933360) (lf 17047716080) (lf 17047716080))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 8117504248913009967172) (lf 1597573)) (node (lf 121506572181645) (lf 878307491728326696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515577) (lf 1080958479844114472) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7674485120582419595272) (lf 1794139) (lf 1794139))) (node (node (lf 13490135177) (lf 3359031) (lf 13490135177) (lf 13490135177)) (node (lf 1335331) (lf 1035935129162006586) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 8855301942174068244526) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604253569890156580) (lf 8117261023746805940236) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 11879653543) (lf 774704908015468568) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 806234502782550030) (lf 1613893) (lf 1613893)) (node (lf 1974511) (lf 130851414065166) (lf 1974511) (lf 1974511))) (node (node (lf 101715631349909) (lf 878304192119652376) (lf 101715631349909) (lf 101715631349909)) (node (lf 1369155863667154990) (lf 6641611578635998052380) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1712209) (lf 936847139790258212) (lf 1712209) (lf 1712209)) (node (lf 8523833435) (lf 130852219371546) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 4630585349) (lf 4630585349)) (node (lf 34636696870927) (lf 107214867365946) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416524441) (lf 837761897721184296) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 8781343808202534502408) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980775231620) (lf 3326269) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10773348927599102173188) (lf 954873085252239432) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4228341791) (lf 9298239982621621616704) (lf 4228341791) (lf 4228341791)) (node (lf 16175128805) (lf 8117360102938608271372) (lf 16175128805) (lf 16175128805))) (node (node (lf 99516071190675) (lf 3244397) (lf 99516071190675) (lf 99516071190675)) (node (lf 19998916642) (lf 756688306724732952) (lf 19998916642) (lf 19998916642)) (node (lf 180325276262408) (lf 806234503185203220) (lf 180325276262408) (lf 180325276262408)) (node (lf 811091) (lf 8117288049742616723476) (lf 811091) (lf 811091))) (node (node (lf 10404368998033204142098) (lf 94568470110236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1112519961656279088) (lf 14430150867) (lf 14430150867)) (node (lf 8389369917) (lf 107762877497376) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 13221798021) (lf 13221798021)) (node (lf 10671579287) (lf 878307492130979886) (lf 10671579287) (lf 10671579287)) (node (lf 1126004373065261234) (lf 95669055324206) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 995415378645057692) (lf 103363220307976) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 10805698697) (lf 3424585) (lf 10805698697) (lf 10805698697)) (node (lf 8412526037914533249156) (lf 117660831383638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 9127223304) (lf 1581121) (lf 1581121)) (node (lf 16846282987) (lf 7231790287708884205582) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309060) (lf 3506547) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 1080947480969609240) (lf 7449485359) (lf 7449485359)) (node (lf 1695949) (lf 806241100657721370) (lf 1695949) (lf 1695949)) (node (lf 8389599349) (lf 120956211920916) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 1026927927893983260) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916265447573) (lf 1134992876326617116) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509764628) (lf 936856482619195460) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114816751) (lf 103365099356196) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (node (lf 53330676293661) (lf 1026919680415924276) (lf 53330676293661) (lf 53330676293661)) (node (lf 11658900736126696767516) (lf 109962706485320) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 193520556703776) (lf 8781289767206029213708) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 792721504878035080) (lf 3490133) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 8486285992611741450374) (lf 1135032463510175844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575585) (lf 806241099718197260) (lf 12953575585) (lf 12953575585)) (node (lf 13503521126143398363182) (lf 7674584203072756809742) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768341) (lf 3539325) (lf 18143619768341) (lf 18143619768341)) (node (lf 131403384938639) (lf 756690505747988508) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832771277) (lf 10737836064) (lf 14832771277) (lf 14832771277)) (node (lf 1135041811574325428) (lf 8781388854094412939290) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88521223397517) (lf 900827138461597726) (lf 88521223397517) (lf 88521223397517)) (node (lf 93696104730989123072213014) (lf 94568603975710) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134704470204565) (lf 15972810803) (lf 134704470204565) (lf 134704470204565)) (node (lf 17047617728) (lf 8781532981377116962864) (lf 17047617728) (lf 17047617728)))))))
set_option maxRecDepth 524288 in
private def p42701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21bc0e985770ace17c4332486f8042074c2bb8567014a21bc74281e10cc63afa437c02103a615dc2b381e503ba198c7a6402183a615dc2b380a9014a3a540108f2903ee198c7c3402183a6278405491351ed20684054884907ca3ddc15180a51d2a0f7c1e8879103a644d47b480a71dce26dc6af8d610056008414e825b04aa10740578827103e246c4b9886f20ae0adc1ab836d06023e2435d82fe93c302a489a90ff1ed1272e41488c111db23b42ae49b7814a02a474a91351ed20064014804300723ddc71983e520e9227e46888f09093074c2bb8567113e198c424498f9052230447b489f8ace15dc0e980a50cc6227a22ec4d308b91e462bb8567014a44dc14c8663229e1e44424889f913e079c0f28eb6913f3afc0f18ff4909302a4052914a8f23453c863913705260a6c14c91350ace02942b780a713da263c4db89cb02c60f0c25f84ff22821fcc4f487810ebe10cc3c8896512de260c491889f10920ffc0c682e500f60e0c08189c50b6e0b9c17589bb0d8e27828a7c507226d453605391089033258c40c514b9f023a540fd8f86a2930e0c17d8708a26f433c05280a7020a1fcc89b5147814e029489b8104a1db10ec0514981a1da26028a2c82d228725d449e51418aee15bc338513f8296089a89ec0a5014e027c07f513b82f209aa89ac26d226a1cac89b50cf8aee02a42b780a70ce219ac30690cea27317c411251378ace02942b780a70b6e154407f513584da0294053810482db15dc2b7816d099e19aa899c32d05b1114e1e181b508a544c61e18452a25f101c201826aa25b027407f512b918644a64c18980a24f04340df5125a22a02ba891c0ad000606fa468c97511a144862f6852ea23f1c842db511d837e446e828881ea22f445c05651198be2197a88bc525222b20a446088d8a22717c40ab5111a0aa031a465c8cb119a25fa887c96b112d443609683d69157260c45547958f021e52885c4d707054426265910887df1dcc21d83c909320b441f750d3a1a60f5a4abc95707ad442617783a50705441e2b78567220b153c2db50d587821d9486a510383560a72880c5e10eb543563c0842721a943fe014801921fb06840aa50fb89b21c14177838ca1f3136438550f7814a0d4282ec30f07fe4174439488787fe221c42d50f583f23a7a864c02b0032435c1f9849505b942ce86490b2a1d30b9c86d489d89aa43a2408c81111390f5e1e083d6a1e3259c47ec97b11f9432608f80a9014a432405480a521e143ce0f08f6ca1e307a40ea81ed1d3d43be1e48499086a1ddc1f8480f8f022124407896f0f2543b64c18964a1b710c43c090daa1d7436418a487992aa21e2874c0a921cf0f2c3d68464a1cb04bc32581b51e65438e463896992d625a2870c18d21bf42bc4b743f587920fd286ec705070d431e05483cb218d436e18a879321b321e44aa896ca1af0f2421a83f0a1ab1e4c1ea90d3912a259a868c16f09b609aa867c4cd04d5432686481f7216b078474950b38152029485990b4a19b25d44314f2b9e5607947a950cb9022232a85ac0a9014a432a859d0b32169432e8598f32a19302a40528ead1e7e07747b950c1a1820632423c96b108d431e264845c926f255449b4957908a062a409c81312ae1d02422c845112b25ec44a50c59026227c1ff50c3918e21de4b588769263260c498484383160ffc82e8842a183211c4b588c692a725544a94f2783e23c9a85fc7a30eb505b62bb856f0152029c016802b00420064336816d052209aa85ec6bb083942ee3bd83f2a173155485bc1ab014542d679381f11d0142ce8588e8303b63a3a858c1e503ae3cfa857c80f1091410e1e59042a15b0f2c3c487ad0eb542ae3c286850d6942a61e483ee87e70f241f950a7834a028a821c7ad2085240e2aa80a28713260c4814387870e10441c450a585560bfa851c8d52143252c41e509f8c66072a84ec3cb08be1d3420e43ed87920fb284dcb7b186211bc61d509987961ea423150978796117284ac7750fa1424e10a85fb0cbd42460e981f703ca3b847768251211f04540e5508d8a1213f420e508b927e42264b188d2a07b016481e488792d6228a1b9c783098a1f741b9898912aa221a0b6c16f02da19b42bb8034a10f010c842c0af21070e7441089751115420621f9044a0ff25cc43e4809815e208c40488d30a4d41f6412907b9296245283cc5130d3a149a83bc5130d3a012c293480b9016220a83ac19d02a941ce02585130a4e0af4838c8d720df246c437487f92ea21fa836c365019141ae064904fa09e21fa834c6390af5412e021904b015d419e3df86eaa0cb0d7c19d506392f62562830c7170dcd417e1ff889320bb260c44f505b830a0a1282cc87d12e6207a82bc87d0675415640f905392e620aa0cbc197083941464b9884ca09f25d4416504d9286246c413504b85764126411886d92c621b21fec3f907fa13b2823c6490ed21f02490c923124118162dc8604827b04f40a380348e1f166438750458f160bcc20e504389aa1192820c4d50f5a118281fc59d01a9196e249865b045d0b1616282d3006940f62c28530a07712e413c84f0a0731e24383903785f61af2655c427085a32aa81ac0b7052a08ba819c3b1206302dc1aa502f86620c7c20e502d884211a427542cd8d0a1aca160c2c1059a00d23c7c7810f1d2d5e210842b16ad) (q (ReplayFast.packedGroup 6 0x35c71c51c191160e7a8dfc87d12e622228ddd199046246ec8dec1ef03b23a6a8ddd17722c23a6a8bbc6e9222715648bb893a912f466411885590dd2391c47d80d71d52078c8914731a332098c3988897222607640f98f9ca227444c37451b992ea2442889c4e71282252c45d891508fe46bc2248f9c912f466411885590dd223ec7e4893b03ce45da398d19904c646e42c6823122261ba42c387e50c5a098c118893b127a25044b989751296218c44588bb038a139c1cf83a105ce0c34184873103a607640f5865f0fb717c47974731850611fc241818503060f0c25e873112d6261c224844b1e5e1f6c38f821f17d51cc6451889707fe1cc41ec41c5909a18b4118855911f611240e281c1021a074c88c8f3aa37301ec8dbc59f071e0422889c58d0ab23f2c8db8f9f0dd2139c0ec9123127624f476b897312ea213443181bf0506042c086817d1ec2087c02a9112a333163c2c6858b23323c7c3f286e9127a25d444586710aea162c8dd839f09be46d638f87fea35f15648dc51998b1a162c0539199202e1ba48cf8941202a252c48a91af1f72037c72f919101b23b128d7c5590cee194c0e981db03da3e348c68f50a33316342c5919901be46bc8d08e6f22c6036470a51b1926a25ac4c351afa33203642c6858b234e1f9433885750c72162c374919112763a6c4b9887d2355469e8c88ed6a333163c2c6858b0ab2469c05580d7235e46648d086e9236a39ba8d7d1af23621ba48db858b0fca19c42ba84e70b1624f44ba888b073e46ee1ab91aca37319dc8cb51b78b1a156481486e9236b19dc0f991b3928241ec32951b1a35e16348d3858b0c5a461c2c384e7014e466c3f087e50fd23804374893d128225d44a5888b11760e7c1d0835706020c2406a8feb002e0094013807700ea15ec20e91b107a20f8424181eb1ec146c616f86a30dc146be2c6858b0dd23f2c3f2893b12e621f4338858b0b1a3f2c3f285750c723dbc8d5d1ab235b1c7c38651ab86ae46a6224833ca34f029c2cf838f0b164674273918b12ea222c1cf8357234b03548d1c06f02114686738919f8c5a45ba8cec58d0b163f2c84887e51f92466e3168670a3333bd475480d71c8d465e0f98652a32b14642c280590d5614c28c9c115213d464601c9168a31f07bc058518d822a18e40e5518b927a1ba28c4c039015d461e3c687890ce9168e2d085570cc619842d185c71fe9460e2b1855f22ff1e343c4866aa2f30774893517387a20b7a5e6c03901091a0e1ab833c8b47168c2c791790b0a160c3418bcd22e63c748b18e78a2e7160c3418bcd0b0a168c2c685590ac615842af917320523b543f286710cd608c412c82631f9208ac7ce81ef22fa448c0588f5f0dce207c2fa805d0d2625cc299884d0c2606fc0858156a2e7168c2c685630abe19dc84882590ce21f948b18ed6a123458c7544bcd8b1a163c2b1855f202a405c78786770fca45cc7dc46838b0a168c2d0858d0b1e15642ab85630abe45fc33b86831cf23aa48b88ed68d07158c2b3855f0d062f3405881d303ee079447d86710fca3d848478f9e979b158c2b38ef5212202c2341c8271236250c341864d0dd123ee12c885984c63dba341c82312c620ec40f8973109a20a446088fb104e246c4a185630abe460c6ff8fcb1e3e38147008e030a0e0964338866d0fc2180c30486e90c921edc3dd80df1ce200e42a48bcd0c2217d42f9829d1ec21d6c10086831f3e04340df85bd038604cc3a084bf03022564124897b10b12f365e682950c39460e2b1855f0fca19ac338881f12e62134413891b1286158437486e70f6a1a4c8c18ef5230b141c3fd5183846209641318f6f037e042c0868f3b0bea017429986130ff646060ab849702b545fe2c185850b4616842c6858f0ab2158c2af90291e3a3b543f28671046209641318fc91f3a075c891917d1ebe17d402e80b10dd21ed440f882112e625d44268817037e042c001800922fe055c0ad849722c945fe0be81a5010639ba8bec1d722f945e62c6858f0ab2158c2af8f13203a1f94338823104b2098c7df8f930cee406c2c38ecb03ae45e480687cd22f63d5c8bec257021a4472428c94b10a145ee2f882210cc145e676580b1103e45de4b9884d22eb11240e048878e4e1c320b3c1c10386059c4438248a2e70964338517184b245be3f28670a2db014c051516b8f8a1f2c3ad51239276250c4b9891b109a209c8915169a2aa02ba8b3c5f502ad458e3df9162a2cb1c7c400516383f64586374915fa09a02c28aec9e1122d456e27f850b083945662b0856722af0f3c1e68034a2ab4134374515386120ada8a8c4df0ff5453e0be828101460c041d0514b8f6a1ba28a0c8010e0a1fea89bc91b111d43fe3f287f6a18f0964336505791ee24642d485590ca13fd602291169f130cd40d180a29eef01742c185fb0a5d095e02081e90159094e129825708393b9e17482cc9d6f19dc2d74e85808202cc82686e693c3246c4a149b78b0a02fa339c05f0a6519be339856b0cdd21be029854b0a6521263cc87830dee1f5a22ec3c9029210e41f8402987961172010c02910de00840e98791226a15dc2b380a50cc627840d0829c8053029489a8021136e2784437884903a61e4400c8029051e05541f287fb113a0d3c2564d618546412a6afc08313db20ac4b9881493c33a8c0f28fb2936f) (ReplayFast.packedGroup 6 0x11e40f181f5104e198448d888f073e0d5c06a802303961f6a341d16f1dad168e2c5858d04b246842b3838f0162209c48d8943111e1b9c34985a3073e0e841ab830101aa005c0129139233e46f22d1c0b1104225d440b881f12e6213441488c111ee162c12c812b0ace1ed4272846d09c21a0c06a8063233e168a89cc35105b9168e01c858d0b0640742d18539060a0212341c0b1104e246c44186828b4716342c785830ac609b42ac8dff1c0640740b385391f3e16bc10185a291f710d428748bb8a32014c2a58530838b22ec09587b5071e18b40e28ed31f8e463c0f784e7104e20a440f8821123623044b989750cc6197444788d9109a218c1cf83a106ae0c042e38fc70b1615642ab81050212029c03780d50462098c1418f9b044a05f40df85fb009e028c00190190a6e14920e2c12b0b1a22ec3da838f0b160414084806f038a23ec3168ed7233e198c32e8263227123ee27380a70b1e469c316858b231e209c410891b12ea223c431839f06ae03541188263050e168c89c865c838b467475488fb2226207c4b981c4a34f423c77a81ef1cf1424e1f0841c91770e3c08285830aca162c847909311761f948cf80d32359424e2c68ed31f8e02c427388271236223c469c35f073d22ee1c78105021201bc2b3858b1f963b5c80e84e7231e209c410891b12ea250c44788630dce0e7c34e83571fd60354028823105060a1c2aa914e825704ac469901311763c3c8498ec50b0216448d39016a3fb08c48f3c35d0189469e2c591e69057164480b858b1056467c118835d018a01940778e5ea127164480b8dc91b9a162c37491692322250c01b80450086010472f891b201a3f7c7a888270a32151c2be852f0a6217ac2ff86a50bf602c43ad901503ca18dc36f8f8d015215ea469c8d3234e03cc84951ef8d3a3f9a8d3c12b0dd224ec4b9887d105622ec78d909311a603ac73680651e3602948f791a9067a03147cd8443046207fc31c81cca3171fb433851618e8e1d443e85093825622ec469909301f2462c4ba888b234e45841cf51f59c2a458c737516186ba45828d3c8d3025622ec84980f922c216448d384df23e947ee39291f98fca1c324dcc9b90526273a8fbc351172d47d639291f38fca1ffa8b0ce7923223872849ced322c245a48b181e303ea01148128f9b1eba40643198583212547c63d4845ea3db14743ad51bd9ce20c247f548d391a622ec09591bd23da0d748f785810b160d7c8f38f1ea3df0d7478d51ed89ce47ae1cf888b23d325d48c551e78e4244128dec8d3117604ac7e38ef50dd203bc49d8e4712e620ac43e91bca3970d741cf51bd80ca16447e587e50b160d748d480c51ede08c431c867091a722ec095838f020a234c0e991cb03d607cc8de81ef1d163b548f2c57f0c664462469c8bb11a6139c8c5897511160e7c37489431236209c058835d1cf1478e4269126916f25d445b51e1988211a461b51df887a143a8eec449235211fc43e89731169476e1e882bea3b30f840ad51d3a0fe24ea45dc8bb01b2474a893c559224d474e45d812b01be039c8e951d786ae475626f839ea3a73b4c8c88e6ca3a33b5c8b19028a34f469c73851cf86ae0cea8e5cfc71d5242440fa919122d23f2479d8e47008a3efc28c85471eed471639291778afe44128b0d1611da522ee09591c522ee22ec8e2812b2396098c06e91cd9f8e07647cd51cb9176074c8e280a70256472c0ec81eb03e603748c9cf9b1eba464c81251af88860cf245dc8bb238a04ac8bbc0dd202522ee8e2812b117608c4131917701ba3e6a45dd1c52396139c095858b235e1ba4053893d128225d44a5888b11760e7c23f83570886035406e80231f3618e40e851cba38a04ac06e8fc6a38b029c8e281d3211e3ee476281d703d207c47c68f51202a098c8c9508f814e423c13191bd1ede078c754508f83a6472c75491bd03d618e48478e8aa397074c0f781fb03c607d47e48f6f23263cea8e2d1c522c23b128e2c12b0ab2234c27391c50462098c8b08ed31d361ba449d893d128225cc4ba894b109a218c44588bb037e0a0c1d08483021604341e88e8b2396038c70a51cb82fa0c24758805b02aa056c2f8822aa38b234c27380a70b16462c8e2897511160e7c1ab80d50046458474d863903a21ba422191c9928211fc8e3c94b1175471646984e7235f1ba44a0894b11764666224847e91a71ba48af8ea88e632304414412b8b1e46643988f0f0dd2250c48d8827127e258c469893b12e621342c7855702563bd41288eed222639e48d781d303ce077c78e8ee10c5a161c849865f01d63c4c2e38e1d0a7200fc29251af8b1e094477682310ab245d2889c1e3016104ae4a1891b104e25044a589150b1e46bc78e918f1cf204ac0f591bb1dc104ae2c78941129624548d78f1d1286246c413918f1cf2161c31684e7117624fc4b188d3127a25d443182310aae0a0c14384830b4246ec770812d0256444c2928eed1e2608348e1c5ed0cbd1cc68cc8259233208c43988fb904c61ba47c691c31cbe471406b8ec4a38b15640eb9122a3871ba44a0894b122a24ec4b9884d23223b148e181db03aa40548dd8f50a38715640df810d1ea2470c8dd9014a387156433b8652a37718b42c3821f2231225e38f87df0e191cc6398889690cf252c4334897a33208c413188972376470c0ec9176a387))) (q (ReplayFast.packedGroup 6 0x18b487f812b22e248aa87fc12b0e26162c916919f21fe08c413187b5025648bc38d91cca45f1c6c415cfc71f36139c415522da45604aa890c5190b0615340299120a4571c5c38d9026a45314642be852e9ed73dac7528e9703b63b1a7b5cf6b03ae07c47c74f6b9f7607947b55227902e48964ba88209ba3373c6e8841ca44705f4910c5c70c39463628c805f0a614106054918c92970f2c8204557809215642ab85d10caa149448ac9151296235290fc62d0cbd47761ab91dca34f1efc374487da34e21f290ec7e707021c3290dd1f10cc511861e584d308c13a4e74981ef03b207cc74f4e93a43607ec0f38e92a4373ab40f18f72a43328545208391147146ce2ac87bf2365485e106826aa42b0f2c23052138be21972908c75b107a14742bd520f87a2056a906c8670505482e273839ea4131aac16f51198c5a446249ac96b126944160e991051db2079c0fc8e9d231a3a32882c1d303c607d40fd910491232304448520789be46d63f291b4a40316fc3ad51ff8fca45428d9d1b30dd1250e413891b128647d63ed86e892b325643a0482b8892156441551998386003c19f5175825a0a0a88bc17d050544167d0918d1ec5423e01282dc90bb248c42e4cc18c7245ba41cc1d91d3920ae23f81c120a222d2414c1d92331206e28c854d1eed059e34986e6825704ac0b38839103620a40798ec490531ed42c580e71e1e164480b87250fca1ff407c82931cbe45bc01c80af0aea209c89b9174903720e40b3812b0f6a206c80a88291d8a0374787859123fe405a414c38f211e40347dc81f10162209c48d89430dce20a446088d90f6a162c022869d1fbe1cac660882b2209330634985370fee200436d87e90656143a415c5570a4a19242d88cc09037059c41c8dc91b9a04ac3da858b0aae15fc88b8f0f0b22405c31686630cba171c40d80a51056087c34189731ea24034467804923ea149240dc7b5071e3b147878591202e15fc2c5872510364804806511782ce04ac3da883901ba3b142bf862d0cba206c2f6900c903715fc316858b1036445a8ebc65123a346e4478493d927a25d447851758ffa475c386483982ce404c2c6901702561f6e3da91a087c710741f1875a8d07160c8ba416782561ed40b392070d061f6c2c887bf23fe40a2341c16701ba1a0a044c9751071021e0448001010d46962a7861c8d0704ac90387bf02ce1a0c80d908f8b16223e395857d24111a0e0b3872b02ce162c882816701ce159409592070d0601140b3858b234a423c27380b3104e246c447839f06ae47ec1af91d0a2eb14648ba865ca22f01142ab86630cba074c2e39116a40f481c0b352098a8616da903c57f0b1648163959104a2eb17e42f3917491bf25ac46f52038c1e19aa900c5b70a8e03fa8ffc72521fd47d629b911ea3c7010401d8e149077258c41d51bd8082012476551ad821a070a8d5c969123d213642691a792e6233a483c96b120d2196177838488bf0f2c22f481b8a6e071639585b682cf04ac3da8167038a168c2c3862d0cc60864106881b0c5a162c78d8591204e467c3f288650cd5206e2c3862d0cc608647e384e70cba171c40d820d1f36087c7ae810d04323f1c0e980d71cda061401d81331076258c44688d29037161c3168663041a08642c59027233e08c4134881aa34b1efc7e441c5825607142c687b50f7e40a48d0c7e5233b1c7c3fb41c582ce04ac3da8587038a08648c9c62d0cc521a64608868838b059c2c3858d0b1e04ac3da858b0c5a071478f919f0fca198c335820d10cb05e413584cd0ff507162c6816702561ed40e2823104d2098c40dc587014a0e3c2c58865103545d641e857a90cb18b43f2865d0cd61e342df85ef0ff6143c200883d0af614743ad90970f6520f636f86dd0eb5206e31685871f963e7c27381d90cc6087c7b09127109a25cc4308283030a035c73841c582561ed40b3858b233e162c2c680d7234218b42c380a51f96139c331865d03a6087c10685c71ec23e7c0c2810d007604cc41d883d12c6252c446886510360e7c14483570b420354031808282cf04ac2c581670d06168c2c7858d038a1f6c8e887e522e2037c2ba863923ea00e405788271236220c8b1858b23563e722d1c7bf2049071609581670d060e3c2c585590b1e168c27381ef231e209c40f8821123625cc4ba888f109a218c1cf83570fb642441188263038a19dc8ba8f9ca123029c8d247db8f7e3c72341c7bf1da9168e8488fc8838b139c1434167825607140b387b50ab218b4331865d03a6085410185c70d063b4c7ae85a31f351a0e316858b0b1e16343418e791e3e3bb477080b1103e45bc4b9823123c51a0e2c686828b4702c4020810d103e208c4b98963109a20ec2d146838b16096406f862d0d0646840588039103e208c4b98963109a20ec8cf85591ec23e7c08685a3838611c409c4167838a04ac2d18ed30b06406402285630f6a162c0578827103e208c48d897312c6223c426883b02ce3c6c2c887db204d059e2c580c104b2037c8cf8e6d204e0d7c1cf84791be637bc2b1856704da18fc3da8559073e0e74272846d09c211dc18281671f36080c33091930396171c0858138a273005c01291388b4716342c7856302561ed42c585a31e3e1f6e8b787e505261fea2d1c12b0b1a158c2b387b50b16096406f91a10d0600e42d180af03a6) (q (ReplayFast.packedGroup 6 0x2082946c251251918ee31d875aa60b079431289cb01594c0e126928ca603134449152ffa44e02b297ec1f70ba23fd297dc2b502714be62e88132a193209c40f880b20a6432297bc00b01914bd602182a30166416483252f38ba21492978c80325d94bbe2a4903ca5db207c05952eb807249a4974d05501654b9e3f2866ea4d3164493448a3926e228a972d05906754b8e2a48530a52f164494b52e190a2157296fc59b0ce14b762f185f30eb506a631281c2832f06a40cb52db91b24b6639880aca4c30a7c93052d780a617d495a52d580160312969c05502b94b4634e82a30dd6474c19d52a380924a8a94ac71f12b61f9494a52cf8fca19aa966c1a10c394b2e08681e1037d05de0b9817700694b2682980c6a58f214441880c692eb093c4ba81cea58b1ed437552c3a09e0cea92dc0590b0e496a960c7790c014afe3bc86aea57b0a8c19d52bb919e189445250698b3241a295cc5990af54ade0c08080a56b152c29752b38aea256a958c727255f14348f952ad86ba4ab441680c8a55b21fc1ae88e500260cea955d2630a4d4aa61ae906b24954a9e452893aa5334a6419d52a5921e1942951c6e721164a12950c84112894a7e3559266a53b0a8c34e833b23a61b9a94dc33b001a4a6644288eca52f019483652958aea1c22949c1e5016149b6156926ca523155430e528f924e24ca946c1fd24e94a2e1b6833a8bd717ac3ad498d91662632944c1f7008202ca356c6a50d5a1d6a943c63912b54a162e88528a507432c3a052818fca1ff20cfc05b033d49fe4a686fea4fb414431281bf0022229293dc625235949e635887d30df549de221833ea4eb04540e55273807202b2938c58300ba17ec29a526f80ca031a936c6a324d71adc348526980ca0db4064524f80ca0322925c35d0679487619680a2a43719c48fdc7ad09aa117a8f8c009018d467e1b28700865f0964466431d863a0cbc20e518b80ca031c8b8c231119944761ae90c9819242c6005833aa05b160c933467b924219ea7c4c91b0f813b9e829898380ca25ee1ae80c892f300e492549758796486a404c045101125ce020911c92d710d486449638a26493a4b0c59d2439225e36f889692bf013c7c4495d8b3247ea4adc59922dd25662ce917092ab16648c549478f0a3b9a496c1dd21610b363c282cc8d6b1e1435a46b38f0a1aca292c5130a4914a628985288a47144c29145278a26149a302c7870c091e4e3c087928c0f1e1c30347d98f061f623eec7830fb91f563c187d48faf1e0c3eb43db87820f6a1eac3c107a90f661e083d8925712d48164923879647c2466c599233d22ce46688b290f7233443d485f919a217a425c8cd109523ae4b588ea914325ac45048c192d624aa406c8c1101922fe46088be910b23044424871918221c242ac8c110a921064608840906b230441a48e592ea239200ac975002921ae4ba886a8c57248c31549099246242247fc92311fd238e49188e29253255449648e192aa2382493c97b12b1246e4bd8978921b25ec49448ad92f622b242bc98310ad22f648d88bc900f258c40345bd92e616f2452c9731149200e4b98802921725cc4a3474192c21d0247cc95f0e8123ae4ad874091d325743a04689924e1a22315c90d0c55239e485862a8b7b23e42de455d91d21572472c8e70ab9229e475855c914b23942ae43ff914e0ffa451c8a507fd228645183fe900b22841ff4015900a0052406c80d0029201e40380149007200c00a526780a614c2437c51910dd26de05289b69093131442446738a3219ca84fc0a9213d073605481cc839302a40e441cf8152073a0e8c0a903a140fe053903e81ab029c06a4b57885a2d5a232c3cb08c9118e1e58462839702a40e545c58a36171205fc0a5017d14be28c852e823b0f3c08e43f187920fc281bc78b206d1af63c586bc8d231474348452d8a3214b229ac5190a6914ce28c85328a63146429842b1879a0ac27bbc5191eed40f628c903ca4cb171c32f511d83ba043488e80b2833f10740cf83e102a9498e4688816a4ab144c92a8524a20b18c488252618d260b72410c8211059470e2c191c2a4bf157c2b5865e929b246c4a650c78b36431a92ec6a10d4e1d6a92dc5190bda14d292cc59b0c5a431a92bc6931d0920864ba8820a4ab04a404152538b0617b490f525180b60b72927c0450d3a2022410c821015d493603880730839492e5e68083249310bc82e52478f6a491634986eca4871ed4920c61f0cb948fe293923da1161b9a40ec8c1103948ee28c85830bda017c29752398ab248de3df8652a39b153c30d45a38b46473480952358c1a456a919c4df0ffd418e1ff874120c62282171c32b08390b6e171801d05b548ae3b987d0a3bb143c8d4c435087a05528aec25d08394416317875aa1ff002c0404f71a2ba1baa454c335083920e645481ef107122a675581e31ee1220e405885290570ffc46688a88b4720ac06c90ff025647340538259220a1c4c2c5922b1da6168c3f2916f016218e48ee88271f360e5448d88832351213e4ba884ea46348c40f381f31ee148c67e681d91f4148be4c390cd92d21e3a488d0cd1221420630e86db21021b42916c6db0db21a2c35e482ba1fe04ac389858b24561f948e68fc70b46409427381f323ba19c41188263105547762c585750c721c348ee8f9aa39b1c6c09550ff8b16) (ReplayFast.packedGroup 6 0x512e4c785ac92eb25d40e5544983460f7e1ef8154a88f209c41980af288b00040635443913e1492a20c1e5008a02b29bfc18503aa0434099883720a641449bf50c38852430aa1fc87911d150f61748312a8771d843c75439831a19fc425c84b124950de31c81cca86b00d48ab82f50839430e18a90c309e150ce0b1827703191e9e3d287a70af550c626287d6a85f005c01282e0a85b0d7c19e542b8a32160c2bd54298b0e086432f54278a2614e440454258eca1e4aa11c7a1226150862649214a83f1da432787c0a83b1e643eb541b8ed210ac23b910c901f1d8c407818aa83312ec2765417897213b2a0ac57d24cd504e252845ca8231ddc22e53f9825a062a230c1c708c14fbe25c93e9885a1e4c9e9d0e309d94e662c785ab27da032295cc62d25714e2e02180ae9133404c9f788991cbd4abe1a280bea47f4e644be4899913248fc2c78ff301b63c3a91fc03f0a6e3fcc9fc92af202a4f9447888d125e63d4402a88ef0a2648fc4528fdf0c4a0d147c68205017d4abe01f92af1fbe48fe28990790d3a235c91f89e10e2a1bac3ed9016a55f015c1a293e9017e087c7a85119914a24ec3744ff5854e0bac19d4899807e14dc88c8ff50ab23b147f988991ea24abc80a867703e250044118825244a422483d88f10a4e194c3718eb6a55f163c787858d202e37246e6803f0c5a17c432f81d3015a208c84485270d26258c7ef832724d31c8c3f288cd0da61ffc13386bb21193fd6762803f0a6e500c80a88991ea217c47a88dc71b964054289862d0cbe074c10480ad1fea3e3440f88a510121db434a934c913300fc289818504ae07a497f88231fea00240348819107642242ea8131010e149c21182b507aa0c3c43c8898a4ab4e2c93a51199fe64f5401f85371d8a3ee492a8f51223240549eb803f0a2616a42d587130a1a1ffc3f2901701ca3c3c934882d11a223943208524a233085488c5255a55e495403293d2a55f16ac3898715255e405aa07c215243d503631693daa81718cc32f54098aea197a92ac03f11e223cc91288d110324954056531f80aa087c05f45ff80764c7a2f5c5ff0bd5501e31c9405840a49d2a01d401131e4f92a00c03927ff07c405653fda7c216a29fdc633039d4fe67f980f11f714fde0d6819908394b3e2cc92cea5934b2440a527790fe489447280af0c3e001493b81cea7eb07943128650a7e721fc91288e5016202bc0db8005067d4fc6151833ea5e30a8c97853ef8a9240329f6c83511ed4fae477905324dd4fa601d834501b602fc78781d30b1e01949be931f1f1a206410688f327ca40529f3c235018d4f9633b85a8a7c74f74438c87112894f8640e88f6a7bf1f942cc862d0cd54bfe01c92fea7ab163c9ea53dd85460aea9edc59b0cd94f6647a85aaa7af263c05753d59f723fcc9e9c0e51e1d4b7e12c92dea7a3010405753cfa0a622229e6c35d20a641fc9e5d0b120d921f6025887d20f14f2601180a2a78f18e40e753c5a4960d74405883301894f0e4688524a083098c82053a78ef64e9a93fd27f114d4f060058084a77f1ea490a53bd8bea056a9ddc69320794a9e9539376a0e341c415d53b9806a050c17053b780aa16149a553b5a54e1b9a9d9c6370af54ec6025869d0a514ebe43f924aa75b08141189040a757069430e53a98c4a23929d3c2d521514e963f28708a69715249a553a38a923dda9d0c36501954e7e007939d86ba0cea993c1cf264e072a836c59120d94e6e2138792a73321dc18a5397882e0e129cac2a300294e4e46a88d9214220749c7d38f02654e46331865f0eea1e943ad538f8012020a9c6c92111f1498e0328049263e498c979538b89a6073a835c36d20d64a2a979c04925e54e268a19060a70f022443f93858266003c19d53838462032a9c0c6ff129a20ca9bfc06526714df601d8065263e205c40a884f20a64ce29bdc23524dd4de602c85850bda152429742b185ee1a3c15853778d3a41829bac23124e922a619088a8a6e706bc0cd841ca6e3489412b52a5a0a24a929b7c43907e14db64208918a6d714845585369805e042c16f83d102614d9e04e82dea6cb099c134841ca6c7098c0e8536184124d7e08a81cea6bb15ec0e787af08bd4d6e316865ca6b314bc29886a125b94d5e0be8284a6ab0b2401a48b391661d029a9c82713c21bac3da865ca5ff07a497f931ea3b3069c8ec5351870242429a7c07500ee10728aec26122b94d363138629120b176c47f88f88c0f16e430385db11fa24129a5c5f50a5d4b1e3128235258e06fa9a4c10b02654d1e01282dea68b43144398314a68720f483447118e1a1afc3885341834e065420e533f867e4164058533d8462031a853c04f214d4cee02880a3064a041299cc235224e031a99bc10d02654cd608a804f266717c40d28156a66318242e252e9a5d2031a997c5ed0a5d4cb635886d6a6574c7432e5069815241a2994c665039e4c9e2698922a64b15a4336532380ca020a990c045015d4c7e0c28082a63b1a4c962531b86ba4af2228c44f08a2418a090c2a3056e04844035319a22a4a1298bd0a110494c561618034a6271ea4230531182aa055c987c77d21514c363bd83f4a5170a8c94551db8b8e14848ed8158a617272c8c4516780ba459a984d29713da0202983c02f05b9494619386da82bf49441f8415982be006c0ac48218072)))) (q (q (ReplayFast.packedGroup 6 0x13145788af51092261444a88ad12361e44ac28a4900424d9c1a8849b069e2a6c53f846713ba0acc3b587c1226207841ed5585875e29223c8ca27072656143c84af1898a1e6457c875f15e2289c21887932b1355844b24af195f22bc4917943095e31be43628af0ab0f51f453f50c182c610ac8609416a2bf457c375558587662922aa9c16503154e6e3b2939a805701fc18a4021913a2c04ab18afd014a0d441a78467090e123c24682b3155e277453f84bb004210843b583d51126225489488c5283a13b4015871715e94d9e05283b32aa500ae1da80a500560064053826d01fe2b8c13f828113ba26a42509366ab071d7c3c955818ed60f5aab7c7a1096a029cab787d714ce1bbc1d18386aaff1d941ea557d886a55ee3bb90a8aaf305241125577915644c2abac16f04d555ce19282dcaae306d44ee556f8dee1e84a18556d8f3a44c2ab5c7990fb155a62688464aacf1344386539ba1c64e6aab2c58f2223444493955638152124484c5561a2521f62aafd07f067955763c9955b8f82543648d8966a9f31644a865115808a02bc88a93b0a093412415e53e98ebe4fa288dc62529f2446c05855598f9a198aaabc417071955562bb856701520294112822b02a61972aa9c49506a155363d087d8837f55340df555180d601b4450554f865a03faaa6c559018d552e05282cb06a555263be815321ad551e43b830eaa8b0db49685543a25221caaa0c819010154fe05480a5044a08b40a485770ace10e410d83f128221df432e553d8fd2096c3385333809e4f24999553b8be218729e7c0cb279e0e7aa9cc1f1016154de1ce8429073d54d61119242aa670a8c83255318f925462a97c7cf0eb554b618483a0aa570f5c3b8876b0ca954a60888163037d532603394c8aa4f019c0405521a52e0d94a90552586ba548e4bd9521a79e0e72921c0572485547e3ad883d0a3a4ae2a8ec7cd0446161c8c9551b8cee16b2921c349017d416e0f6905a916f0434044884f116e04cc0e1847f0b8e490aa8cc7c30eb5545e20b8336aa2b10e41f6550daa1a0322a89c573006908e60358239018d4b269648082aa2308c40be829caa1f137c143508f802e423aa86c833129a1c02a85d28b20b24a22a84c58f00ca16ac9f08084aa0f0d94841d0830161540e2ad80112a061124429950590160cfaa81c44903ce070a125c1190496072aa80c43707d953fe1f282d8a9fb081c82054fb86320aac16c54f983ca06fa83ed07d016153dea259288a9eb014c29954f3884e0f62a78c7bf22a953be1e184bf105553b617490aaa9d70aac0cf54e9898e1f72a73c58d0e2a16b28c6c57d231953962c685aaa9c7261c3ec54e185ba0b6c15683e70eb51576224855d114e21444059198a0f3012c83c88d71016278434e82a320e60cfc37583d108861ed425754df8c4a076c0df52b5809a161495a54dd8e3616b449e86e6a9b700fc29c8524a9b3011429254d78a9217b4a5554d58afe16daa69c66d051e186aa2ac57f24091d1e3a38600a5b3194c96c89188e6f1d543a387370afa180239bc7550e8e1a2c29886008bbf515405845d98bbe1cdc2ec53f9884a4fe2302c16b0c09063e32487690bbd06260c783f9031153463cc87d4a99f1614297540b841a502aa66c09d087e06c2421c53900ca163c40f882320a6206406480c7010a52840b184c305ce10bc421453580b214d29fec0650b1e4ff404154cb8aa24eaaa64c0692189531e19382daa98b0c3c86c8792a98702dc1a854c18e5e16daa12c3d9112a5092a5fc5b90bb550964b39424a97b01942c7926f13da5282a5dd137239552e648689668b5314e42d45347802e4d1aa5bc58d0e3216aaa5ac5830a6952ce11a81bca963016c0ad94af805e0b7aa56c58f0b5152ae2c1852ca95308840ac54a78ec61e4a0a7c587044602fa0a0c14f028200d2a47c6ad00be14d2635c10d0082523c0e14c6187923184a538c6b08e62e2aa53cc6108e211bc5cd4c6187960f2463a8c6108f62e32a4bc3cb0792525a63ec7c91001318e6318c7d18d611a463a4c63a94e31b42388c62a94f11b423b8c60a94b00fc95594a0a91b0544a4654a3842a17ec02e815ca94314e401f8082a93f163c0644d5f8b1e01946af80c8a93b0194694549b8e3e1b6a969c3c9079e4b4aa4cc7cd0cc1525e10d85070f9a12aaa4ad225292723c42d5480f886604b4407549180a20b7aa47c851104a02caa46c77d07e5522e03280c48e7b44a43c184c528621cf4862548992362612861c4b707220b9c8615487a252247205ac0b506aa014408154858b1e032aa41c58f0b5552060248524a8ff1b8c5cd547d8eca4e6aa3dc96912a151e62aa861aa8ef01148928524a8eb163c78254738aea15aca38c78b0f121c22a37c065010951b602d8154a8d7044c0aa48098a262022a34c5710aee103ca33c07922ad4f661cf812b226e4f62a32d24d0145447e2ca911ea8c7163445254618e3616b2888c0652221517e2d786e70a6e1a4c29948878fca221aa2ec7170dd1516e0be9348a8b3079431281bea8af07dc9449455a0fa1942333c8f111a24bca330c6610ac6199a96ac35d073e222c444887f20a64b5419d537d83aa4df2a29c1d7016151169129053288a02b2a28c04527fd45568aa80b2a13f080c84f544f8c72094433652cb8c4a4b2a48ac9150ca9513629289150ca1) (q (ReplayFast.packedGroup 6 0x242cb05c6710fa61c02b04d30705ba074401984d128694d461ab80d726a24a74758535181ae0cb49a85607841a18cc332535180de0144051832d00de4d441bf96058d7642929a8c1af26e645749a8560387c20b62af7c35f2bdd58068e992bca22f445c30e55ffa286222aafec1d90ab957ee2738449073e557c4444c9d89ce112464e55f9822a08140ab55f7822a081ca3655f5841a57ce31981ccabe3161c10695e0abdf4af48e99376ab5f18e4ad755ed8d3a1b9aaf5c00f04fe04caaf4c35f0dfd579e14f82dcabcb133428755e383a612aa3e7d5e10cbe1f3c88255e18cc619842f79104a6c318cc9b04f7383de07d479e4f27814e01bc0289156925b24b479381e903ee3dca793c92d1e4e3cca9aac2d726a94c1e00d9306abbf0f241e682e0abbb0c8c1f082daabb718940f28652abb3098c81f802303a13eee3c4878d04b219d279bcfbb03f607dc79b4fbb9f7607d479f55d783c607d4711484da5e6213496555d58b1a39c2ae9c04527af4f5c2d555d19e764bcc7e455cf8b1a3f2aae6c5391c8d18663348618ab9701d4133860d022606540bd55c982fa0c0404355c7830a17fc0048130ab630c8cad855c58b1a40a2ae1c3cf0796073aae0c58d1ec105ce0b9816f28d94dd61039374ab7f0454103805b07ca0572adec63d0c7556ee13180d4a82b0f0c1e28045282956e62ac8652ab6f31ec24c8c68ab6b512c05655b3803e00cc16c55b187ba0b6aad7c11503a156b63bd90a8ab571e340bc841cab531e2c36955a7a11e0352ad2c3e505b5568ea2895a1931e546a749c04b1d254bc602192f0a6b315249ac533983aa4ce2963c1db258d29263b88a48a18309d4860511b83ca446aa52c539294931ae0ee8c6aa7df1d7c9f752958b324a528cfc717233d563e01d958ea2a700f48a955038026540aacfc7610f254dfe01d937ea893013ca245469881a51a297ec51325f91a2628b86888b7b14542de528580924a12abfc4272afd53ee02894faab3b12ecab554f38eca53ca9a5c05d2695508e2609422a66318d4998528784a24a1a93dc1e124f548f691e8526ab37166c13484d901a94c7e2c3931eaa6b161ca9a5549892e5522abec4992af9533e02c94ce8a6b161429a548d88725232a09c777282549b636e926c913f227c2d5415f82be0b6a44fc89f0a4d56662aa86daa66b082499a559789960e2aacac7170dfd0f1e0f283c687bf069c1ef424f83fa093c57884c905390f1e1e383c3035143e687c8708aae70144ab954ff80b653fa98cc04526324a22ac9c3c50782010c15e480d8b1e144c1e383c500ca14e401f85ab101a23daac8c5d1276126de02c89b6ab1f0f1c1e0958d830a04c2a0ac0af2a0a209a2a3c5472829562e1e183c5067d561e2c288baa2a70f141e09152ab0b0f141e08043056d199e33393e48393080422a824f039155c612886390402072aab7c9190e624a22ab1c59329a955561b29086aa9b4dcc0515333834a4ccaaa5d51b2a7f263ca9c54bf83aa449a88ec8ef20a623c443f911ca8ff21b44405411a44e021aa05c4c305ce058c4bc53eb827e00d29b3d47f172d47b628d91eca653161c10f81150c664ca4a025057902625da420c6770a7200fc2e8818503da415c40e8841271d4cde2a49194a51b0814820518d830a45360ea9336a28f24a434f42bb8102002c15d50f78b1a1c542d550d18a8a1aac8c650cf8c724a32866c6330406470a838c58f27d64f927b5c58728153a4e8388526960301642f694ce95fb1cbc07f4af98b1e4f9257ac49126012bc608a81c895c718343364aaf8f3a1f0254dc76f07ad29fe05480a514cf3a4c7b54a49825e192ca5f4a278efa05449b749dd829254fa4d4c2eb0dea0b324b5c77d02a225aa44ec761075710c43c9402194920eac233889d155e2be4010898712d21e44513954b2b0d1e462188794804302a40108afd0756119c84c8791153522761d58467113a0ed487b489d80422bf41d584670152426454d846914fe11ac4ee941113522b8c140842b2a96289c44e8b0109822bd41cb84f1118644a4ab7489d8152008457e83ab08ce426454d87f10fde2abc5718af915ea11ac25a846914ce10b44ee8a4914fe25c4a08954b219626a45138281072e13c2424c8c70fab25a43ca43ab8faa2274557884915362bc41d547d58faa43dc52447d5913a2abc1c787d515e3231c4b48a6795f228162168794913b008457e87f1113a1434867489d80422bf43f88b01113a2a6c26087f50f2226144569423228e0a4c14c957114092276054848b891642621d5c4b515c622741d584ec913b008457e827f13ba129c524484980422bf4ab18a488fab02a40108afd21322a6c25a83ab09d51e460108afd0fe22c042b7c4c12a99008657c875f00421e44866897c80431ed4010856f155e227454d80a508ce11c42398a4914fe27741a8850d2aa91e46010856f155e2be43af8ae3113a2a6c3ce80a9014a1f0431f864d13ba292424d83510a1a08aa2b7c021113a2a6c23684b515c615bc4d4828127d22be22b7cae30042227454d84b508da02a40538af927d209b413c90d114090f6e894956a875710b457c402180421ed43fd40218756008453343ab96021e64053914d144e0f6c1d58af9070e1d7c21886ef0f26259489487d487b7132c1d485790ade029c8a4838680432c043cc87b5014a) (ReplayFast.packedGroup 6 0x33062ce82631981550e01f83090d3a4f728bac0d722a30cac7694c6d8fb61baa4c6c717129a44dc4f0835f0dd21c0437f839d073e54dcace9543287920fe405906f27ba0e4c95e432b8672422447988d520f6235c4f08539107e263470a8e550e360cac48bce4b0d3a4ddc37687db1ce10cae29c8e552b9a1c6c1958e39122e5754738951b2c11245e29c8e552b9a0cac71c871b122e1b9c1ab852118da033c4668e6f0cee449e312961c931b035c41f833911aa428446b89e11d761c6c4c68e9b224e3ac434e93770dda1f6c76b51279d76147c754806f0a6e0144893832d1dae429c0518e8b02fa46f40ea810d026614848304339867237c441fc53919c2035c68443398672454476990010a6e144c7368fc711724094b0d8f9b0c4a57f4800803f107e3f9c184869d22ea4f74ad3c8710dd545d63da91a12bde409a41fc59b00ae20fc2e385d11eba572c10e83e5248605742b18023005e5034171959b04d219c241fc03f0b3614a41a482b308ce076c41f91751eb920fe34981db0c4a06140868133107e20dc41d913720a2244c96586550ca208c413c86e307420e7c18083572b4d586e45c9025007e166c1318639280a3d742e8928527621a4c7f396212026168c3df8ae30ce21f4c3f487e505c6409cb0d86d70dd21ac449d890b0df524464888656917300fc2c391bb0c5a3d740c296231f36075408688b71fce4ec42e391730cba404c3da84e707a6120c098883b117122de8dd8f5d1f36075431685870b3654d480985a309ce112445b886312920a0c1188671119a1f4c813871706be1c02b11c59b04c63dacafa85c727623f9a88cc717223147268e486e8917f22fc4a251eb86be47aab10c63904160d24a1b81cb08aa04641719306abeb18e4a9a921b2be90aee83788190575587e1a483e5043a12bab0ec1db0ca157f680985a32bf957c6af887c30f9244047b553298be24ca2b0dc7130db61a4c29492850b8e3dac812515186724542b0cc38104d240fab0bc9210cf158562cd961321220e041bf9372ac270cb4037826901a658149b95611a65a1bfab07d3730c394a9e28992a6ac1b04541038156ac170c8435d86d8a933083ca4c515181ae3b4a19cc5130a72454470a95cd1caa1c6c1958e390672575473895eb2c1339bc1af95ef2bf6392ca9a8e5eabd71894a8d905fa8c623ba19cce391caa1c6c6718cdf0672392c02593b10d3a0a8caf685c7127624fc4a0907f10da219c83d92bd067e4f7415e835906b6112418383911cbe45cc73786770c4a076c2e882872a5608cc82f51738b0e18b4111865e8673395471c871b0a26245c1ab8c6d00c6033c4668e6f0cee18940ed95eb069245cc19c8e2b07ca0874a1786cb172d0ce63128513009204342e88651121e4144401833924f545ce0129173281a38aaaf5c12b2bfa397aa06c34929fd45ce28985d1250a1944349890f211e22941a485a298db166c63680d4922f1c6cafd8e5f2a6a39bc33b862503b645cc48b91ff8fb6194a8b9c9e1226e1ba41cf87b523fd31b61598e390e3608c4134826705c631b471591bb1cde19dc0ed91730b4646cc952c34922eb0f9410e8b8b21aa2e62636ce390e3607540868c6d1cde19dc31285d1254a537a636ce39021a075408f95351cbe139c22481bd10a6278437386e90d261ed463642e386360b8a636c62d18d945cea8d927d11dd31b671c85872a6a198c32e8e5f212e02dc2f7844905b6435c636432b8e3614e42cd82630656575473885390c72501471580490e360d7caf7960f1c961a4c290805722ea4a3c43f9173285a0c04221839d2bea44dc737935191ea546a947c9492c150cae947835706564a74725528f8c72098c2cd80d52bb2008c0e5820b24350cae31c8263280a38ac8ba805706ae0e041bf832b1276251483f8891067a0e7c22184e7286e082c72f432b809218e437386e90d2614843da91ff073e222c43f9173067a0cac221841d023207428b9c08910fe0cec007829f22e604e28bac1eb03da397ca9a8e6ea2a301bc06b8ea91d76263474d91751dae163438d8d0b1a0e14dc28f851306be57bcafd8eb11d8a014419680a3214e05f474591bd03aa4a3c83093b5250a24ec4a08ed51216557c433870103720a0c3e687d322a14a3e086858d0e36144c29086990d2a04cc41f8837226e2534a31839d0dfe18a4313928f29d945d629b859b01ae263474d8ebb0e363aa48938eb127623aec34e804b00de0a8caf6893b127e250483f886d10ce4af49ee82bd06ae0c041c89091214e08c474581d522e9449e29b80d71d5201bc028832d214e028c745817d035e075428f91bd1d761c6c9a885a1281a14842e886e71daa24ec8289171224d50362ac810d03aa04cc41b883b20a2244c89386510462233476a53519d761c6c28991f5127622943128ed50fca1c7c466919d0ffe09a43e6850e931b14dc2cd80d71d761c6c75482630c7242441ab93511dae16344c68eb12c1a4dda4c6c58d06ae18e41318ebb0e3601bc2cd85370a3e144c0538051065a429c0518e8b02fa06bc0cd91bd2c1e1a4c290960906a22634374893b127e25144f0907f1076224447a833b073e57ac2d6498d88ce163413181b30f6a2634a8d8ed5041e50343088660931b23c447a887f11ca44dc4a6833d0f360e7c38084b522622634ace560f8b1a1c6c830960d9276))) (q (ReplayFast.packedGroup 6 0x1ffc26f95310cde19c430485750c6e45ac4b087d1212a143c17183eb0d52069ca5855318462098c14381db1f0539864208f490cee00fc8dc88d129b6149c2e386932cd639847f95241a48216a494188f10a2623947a490030c4a4a347c152839082400a920c677200548f63168db51b6254c27fac0671ca938c6304875a8f5f1ebc23148978fca38c43fb4067912e019cb148fa69d6f11ec86a4897912e019c38d8eb7296e16ac6c28d811f9659bc2d14eb7a48200fc47888d10a4e1a4ca6d85c722861c6c28995d11f9259ac37485a30c8a2392482d58b25050d6608b933080cf019c48296290e360d6475b8fe886b3225c033890506b138f638f86d286b300fc47888d10a4e1a54a6d876d11e6206447a894d226e0d644789143237258a438d8fe90cee21048d38f411fbe08748208f790c4a076c32987b523423faa482c71b1c7a16ac2c389050b4538f644b88f111a2536c2e391430e361ba43da858726b538469e082b6920b088c3e6919280cf225cb3e8e3d0e36019ca5b8eb720510d662c68ff480cf1c6c01f923d0d2623c446894db0b8e1a6434a88f5226e2534479881900ce0d64b35890486b32344a6d871b22861ba428995c11fea23943228f6680cf23c446894db0e36450c37488f3103221fc01f923d0d2a1a6442081850bfe1734043800b00ce0c3419d833f20ca0f0c3ce8e11124e0d6271ec71b2a6a59fc71e5683855a1a42b40c6630b8e1ed4a6d908b0dd159fe44b9241aa6a1c6c47891430dd21ed446894db0b8e161c28985a324822392b3ec71b2cfe16ac15985a308ce56de1a487e523421c7c3ff8c9309be4354adb49058e3623c48a186e9007e2344293869529b61db428985a32cfa2394322879b0b7637dc6fd8904acff1c6cb2f88f0acfb1c6c47891430dd200fc46885270d2a536c3b688f3103221fc42081850bfe17346fb80870016019c6fd830d06760cfc1ac879d124d59ee316914ba2961972b3cc35f2bf559de0c295c7010e0f44b39c30105bd1b8601982ad0af61e9c37056718b8e52c2b37d26d234245aca8fc63524cb18249675239889207645db4e639c62468244bcce5112e391a71fc62d24c938f62d185aa912f225cb148e4a9c63161c31692cf0c12388e3e187c92a3d225e38d88971c4657542d54e23abaa388c47a88f10566144c4728e3d0cce18944c68e3f251a38c271ed6131ced388eaea953511e2234443f8e230b8e5204292800520ca0cfc7318e31088611249b08e3e9c4723c428988e50c3e1c6c47891430dd21ed4b3748978e36225c2d58eb71c4639ba44bce3d112d39860f992389c7b23c4468887f22861c6c37386e90d261ed47118e3d1cc21494002833f088638acb0f85a29cc3171c715966b0b4538f69798e6e9c4754d42d14897ace2001402488f110fe450c38d851306760cfc37488e506ae110c3da861f112e388cb0f8e6108921efc9af8e3c9cc3187c73086252bb238d2711c61f1c5e1894aec8e22912f1c6c47891430dd21ed4221859d2ce61124b3796771c4633442fe85e9112e49b43ad56778b0e59d61068662ace754d47138cd72ce649b42fe85e9107a1d6c3f587b2ace7161c10f8664acd7015c1a4966aace323c428988e511a2149438d91430dd219143da861f0b8e39bcb37c5870cb959b627388d2acd708741f2966982ba00bc17041238246200aa98d26d2a614d7e102935eaa631f94967919d0c1254c2b33c89d2ccb24dc4b656639d6258a638d9628a5070d7ca1688a50dd20e7ca9b87010f3a11b42dd928328313fd646894db10fe450c38d851306be562c19d833d2bd223943749537073e3fd4005879d096a1e142dd94a1124e060c402566186b60422b2fd14323e90d6e06b8d0d06b55976349832d2cb7155436b435b81ae0d6ab2cc7172c51240e41f88d690fb21f495e41a38346240a1adc35b1da5595e25082dea43b01442aa921cacab1894a315653846221329cbc413272d594683f833aac9f1a74749564d899a126c287564b88ee4352b24d0d90625591e1e483cd05bd591630a865cac87000ca6f4381859610dc25083ec86b7035c1c0432986520c6420e435986b20d6c402438187023aeab20c357257958fe41e870cac7b110c1a0563b8aaa429ab1cc207039d58de0b382deac6b43144398312ac6705bc20e490387c251b21c0c71b06560e04b148eb0870301ec19582b3120658cc19680511a1201bc1bf83812a9b1554aa64903856601ec19589032c673b5ca5b88f52c2716344c6490380de40fc19680511a1201bcb098902ac63064c089817aac5f088432f562d92fa1f02b15c94d2bd158a602596278d3a48f2b12c62503ce1572291c5c70a45588e2688384ac4319a43fd560380a20ca4b0155cd805e0b62a54c3e5295145d626c84cb0ff50cae19591752a8737d49f1c53919c945d619580d71a19454634e8339a7c61b9a195d15122ea0cac19c88d520f6233c46b90012b9a41bcb1095431fcd5886726804b2c131a7441fc9e1107e1b9aae6c9e12b9a5822b0ec1db007e061408692f8ac13015c405913713c23f1c813871706be4194830839d073e0a7c349830109ce0b741a49012ab9b4144b04803f1f8e33047cd961b2b9a4092b0dd1bb116e06147ae56099c92330471d95cd1ce646eca9a8e2d20260754086844922e206f2ae6c6250fb6076c37585210ca9) (q (ReplayFast.packedGroup 6 0x18ae3158067008a02bc41389e11c4a14e448b862b1c4a14e40338045015e209c15994b12c2639c2431c1a510c518ae0338045015e209cb048067008a02bc91288f1104e278440f8e250a7214dc28991f5131a366c6cb8fa71fd61634a2e946320c2539ca8d87670a421a547f4862b1e82473e0d2953a8c5702bc41389e128ba1e6c411883b226e07a431581330502061c0bf839f07420d8c1b09634931b019c7128045015e209c4f091f50a72473c7e595cf1319473e037921d034a05f40338e25008a02bc41389e1104a219c8fa859b104620ec40580ab281a1684ae086e703d2148414281330462003c8e79090a81b01bc90e81a502fa019c7128045015e209c4f091f5244a23c429c951b281948f63b3879b0a421a5491e540d808a02bc411883b104e278440f8513131a505437486e7114a380c7b087670f36148434a81e9247b04cc315c10f021a18aa8c8c693293545eeb158826a0af01bc8bd4e25a0ae38948c88715247a4012a01c61d2b921b6a91ec7131b6a36c4730519180ce415c91e940312c6011405794772322489447885af0c9257447ea523da81a415c72a4e25a0ae5034033923d1c4a019ca069057247a500e47c95d2a47b57d44b188090dc63f5402280af104a41ec72a8faf247a400ca01867703e256e2afac9631faa0114057922511e216bc7d786772ba348f4801553184361982a58c0450fb645a2a54c4350839503606f806f00ce415ca0689631f5e40147ea87150b1a16ac4789225243a095c0d28f48a9270cb436d540d80de02ac4b18fd51b6a36c48bdd6152439415e03380450e3602bc4049477244a1a6434a85c711e252dc2d585af0ab245a42d187b50c92119c8d08dff1c065714316866122f6083cae08f9f0b9a31ac557879d20ad4f06a399186a7271a4c36d49558b8e4ec20e0c62d12a9019e03380d903814d36224942ca65b068494ac21102a94a0e2cd825901a907060e08ed2a4b317dc1f5815aa483171ca6d509f86024cb2805c4cb0ffd070603380d903813fd63c687890cdd3e1e3df86ec8383019c0e0853901be38520e0c1c11d75398612c87e5252a19bc3ff86bb2469232e46584ec9c8708540ab41c180ce07042c68ed70b46241628391b487c7084c1f28158838307041f1871b0b5623c446894db0a26450c76a88e50c8a1ba21f1c1c100ce390c03a807707c616342d18ed71a1a342410d82590c5a255420e93f71cc10f8eb148eb1007e018c38d85ab11e62064042830111e223442938693004601dc03a8025002e0b7c01f871b0b5623c446885270d2a536c3b688f5129a44dc43f914311de09b428983e31dae342c48243e387921c6c2d588f111a2536c2e3859d24da343412c862d266219c44aa87eb07c5390eb318e430b1a3b5c2c5825924b218b48c380d50c1a25541bf85a31a124fdc20e821b1cc3140414e4e438e3616ac47a894d1c86166c12c862d01aa19c41ab87d30e023b5a721c03f0b5623c446885270d26167412c92590c5a461c06a860d0ce2255438387051a121b820e0c1c11c290936126909e96bb289c1f887770cc115763e6880086b718942ae432b86421554ad5861a8383037c033c32b06b6019c0e0966088ff137c23f41c183824002597c5271647422c37548d38f6a198245cc71711a522de21e81b0838307047e3481d90be2492258c1eb026507067368e930b3607042588f7b04c618e49468f43030a402c7f6820d1ed619b43078611165e2d741398b2289630704258928d1f3512c673681c1096240948058f5c896300fc8dd84b1116e3cc2258c59b1c85070673681c11d263f9a0e0ce6d117239849208f87119e235446c907b103a076c82886250b36144cafe862503660d2410e83e51fea490c2e385630caa1ed4b0f84b1088613240e0846504621eb43384f87807e3e1c31285132bf9490673688b92049452e10e83e5281a428e017946c9cc33d74730902491733a4c8dd90a311723d0a749c03f20ee1a7418488d91d2620749e048b9830a22e446c881d010e0c247f350a3836600fcb0d48b7830a22da805c03f030a4bcc2e881ed27253fd61f2821d00ae05640ae817d005e021c180940c9f0f149c29286930b8e59aa730d2f321465872721c2632be936e63df91189b6f020c042817d060252c21acc5e506b1218e2f894a88dc30b8c369406786b60cacb30806710c61b8447cc58d20091b8603388630dc223e2636c7152c4d23e672188f111a241dc7ea46e180ce218c37088f91f6a3ecc38a85ab0a2623c447788d12caa4bcc73048f998da23e49f285ab0e2a402a47cc03f11e2234429386990d2a40149418f49251a23c446894db11de144c47288f92caa3e0a47ccdb71b724d347c346e198da1b847da8715292618b42c3914311a2536c2e3914a8c5718ac47c46e18dc2390e2d58e258e2a4012370d1bb18da18b42c3859b00ae00fc05388f111e60224468881929b6149c2e386930cbe19740e986e12cee3d22636ce431cb6163438a8e251cb2524c38a8c6c9c4b163438a85130cee169c47888ef11a259549798e33251a3892636c8d12286161c8dd8e252902171cb3d486380ce218c7ea90770d3a235c4f08c6c90c73fd403388629e6b41047c1486390c63eba730cf35251a3da2431c59d247a49046da8db1200619dc4208f492b96398443188f10b5e1c4c93687e52342) (ReplayFast.packedGroup 6 0x4cfa8b2c0f722ca4b3497b872d01fa393434e850d008a02bc41389e109a14c7626d87fea5ef4594966872d0a1a4bdc29b931d008a02bc41389e12c5556f638a86e8a9e31c54373531d8e5a143402280af1046422498e831f0ffe1e243f38e4b19c24ec49fb9220a5ef4594966804512c64ac49818e50a2cb03dc97b92cd29e203f470e95bd19da33a48b280451cea59862c8836d2191459639685370a1a31f4193926d22ca1ffc36c87c30fce1aec3ad93f70bc21872adec50d0a6e0114ade83270e5a0114057882713c2200436d87b50d261bb438a8e70ab7b0c9c98ec50d015e209c4f0931ca9e303dca78555fab7a0742a78d2f70a6e0c9c966872d008a144ca78955f01fa02bc40f96611ce639d42c888a50c4a38ec8678e2d27264c62b30c045015e209c4f0872d0a1a58ae73887150dd2586e3da8800aabf4b3470e54f1a5ee0c9c2868045015e209c4f085372639432686480aea887510c2d552f781ee03f4966955f25620114057881f20a6209c40594871cea0db419d859125ed521e02293031ce1502e0fd94f0a59b03f4a0592cd2c36019429c85370e5a1434022851f2312208c40c90891002587c180808102fa521ab0fd6350ee61b6ab0dc50d2312209c4f0962aa59b502c29c85372cc203f4396850d008a3c84b0d961f127e422429492850b8e4b3477156718d521ddc16d56638b8e4f0ab30c50d01fa0114057882713c2502c29b85392cc2587a98ed165263a526ab30c0650a6e011405788231032209c4f0872d0a1a31f428f962b0ffe2004b1a8301010205f430e861b0cb219a414e56358db61b6434586aeac5714dc396832710024c7436d56278d261baab0fc72d10021ed4375961b8d261a7436d83271dfd502e02280af2abe4ac44118819008a0194041808512c603f41c78065244a23c44118819103e414cb0d858f21ee031c9278dff1c06502ab0dc0651046206440f90531bde37cc8138591018e493c0b184c306de25e2aafd2b1008a02bc91288f101fa3c6c87b8f1ea5db11240f1955f25d958561ab82310189584e35496098d461d6aafec1a72bef17dc30e51018bde4402afac7830f0a1beaaf1c72b0db557463da86491002137c14455b987ca57daa6cc4f928231fa43ff54038e56500a0e2c57f03894f06022852729b21a4cb3853038e2a16349eb52c58f6a54c28eac30928224e2a84fd4ed2b3a1bf2820c4492abd0936104904080cf093403390009cc3069490e44d1a58a20020dcc7d30ff504de28382010539019e7308067049a011428980af104e207c4f091372782409c38b945d0f6a04dc7ae81a1037222942d1821304b20a741af91d48373187c9818f9b0c4a56e4812413780ce09347309027008a02bc41389e128ba1ed4830871709a24f04411883b101644dc0dc8521213e168c1af9065285a0e741cf800f088601fc26f813702660f44af1509f80ce0114057882713c20934730902720c24f040dc85370d261c5c4a6913706be57a484f839c83730114057882713c251743da90610d2a1a646f98def04da207c289947725fa171c2e690252a62198480985a304061ee44528f9b1026187c48e89650cba19fc3c7855f04b219c4609894b037232daadcc5f1042a1982268c24d09a239b2a58c521026539869e0824d1bea37c47304e43834217c47214e618e3e3982091c12301054f0603384d1015604228ecc05b23b1134606f824d09a23f1a8f7c9450e624e2a82bc51d055a00d279ac3c902b513460338045015e209c12684d12c123f9a268c067049a3cd4adc9057008a02bc41389e1065a06942aa80ab0b36424426886930d46418481b8f6503d21b643898e8489a30cb4028819b034a155403780a70dae1e2c17d90370eaa1d5c28e82ad26e600d416e82df09a204741a884a1286d415e0d28555008a02bc413880b00de02ac81f8357013a025482b94b1232247ba82bc59d00de029c38f916f278215c48ab9056ab73155402280af10464224037921d290f521c7f354b1a57a3d0a9b4c60d28f147be02280af104e4c6441f88cd1fd93cd60338045015e2094433824d046252c40be81a52b920a0cadc84df09ce093480981a500ce01bc05382691eba155402280af104620ec79a91ef0d260144196964726d13cd602280af1046422441389e10a52418498c85c71e6a40aa9b4c32d00a205f42aa86930dae4da43c5937305560b7c16e803507a212844e98521027557260f481d704c63cc2adcc17d2a7708c49038282a963019c037921d0aaa09347f38045015e208c8449487a4424ec291ec3dd08393cd63e68e25ac42185a47cc63303a109367128539049a3954a43824d1c4a019c80288f901be3ebc38a80450a263cd4413881f104648944f09463107623c4a8d923d2bda3f5291ecfaf1b5e36cc037921d02fa06947a481e9008a1b9c91e86e89e6b095c0568f4903a6075c79a548781be019c1268045015602bc41389e11b6236d482b91a11faa1ed434e86ea849b1c6c12654158ee61abaa06c79522f726043eb4ce38fb2521c33e498da2f602ba315c3dd088109360338e250c56037c29c898d008a02bc91288f1104e25344f0881f0a26575473885ad28c64184374879b0d321a543218e6f0c3e338c66f859b04b24a3c338835706c21f4c94186fb004642ac12689331c72189c493498da962019a48bc58d0dfd))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb4b7a56f78d56535ab7ac6ab0a921b6ab79c72d0ab95bc62c185ed29ae491c9ad56ef80724c0ab76c3a701a938c62c185ed1c615bae3f0875aadd3006c998535193c24d42b73c7b50a0a5b963968800adc71524718d4d726b61a9c35086170f8638c2b70c69329ad49e63fb92790da15b7e31c826303955b7613195aeadb70454b1c53f18dd60af423893f08d130a9434456d9801e0d02b6bd2e125955b563969392ada710c418756d18f7e195a8e4c44903b24722b67c77707e95b3649d94f0ad9714640299156a0b30d5c82c56c9808602cab63ca3b056a292ab62c04703d60f4c09856c387a60af2824c1f507a6412405956c1927a53c2441c883037931b60258c6cad7f0144a4356bd9d5219dc76a56bb8aaa1b627c7d0890a513cce0ee8f8e9e573cac0f181fb1e655ae60f48e84a0b3416495e56b7801e0af2a97c7c72a5d5a2e3c587430e9e5a2ab5ac2b521a95ace0f88f62acd350fc91655d786ea48b271ac3e52cd1389eaeb8e3503ba389ab34c05b2cd15abe03285fead5b1644964432386460c5c20e51f1846a47c4a6f56698a4e149434985c72cd10be6a1a82f908390e36202838cad571124b55438d88060e32b55c5592331424e6948d2d0eb5210e8c480452126210ab51c23529bd5a860d295b8a66715549995511aa22031ab4fc6932b31593ea1f8073245958fe267870c9ee7413c19e4f359ee6404a1bcc37706f120261e78f348247048c404869306661cb4acc55c9840e49d2ad8c505100155de0229660a95314148da548787920f3416c543f8f161b622aec5050ab90de61bd841c824720243498379064e21f40915427846a5aa243ec54f2bc50de69e0838f008a0de4a13869d20ee0a8c43e8b2f11ae2364b27907310161cc41738423067e02cc18a84bd08e61e740eb957710e5509e9e08e4a86f34f041bc5403a05e1b6a9e0c123008a02bc41188190a9e51dc2e388090d26500a9b3c3c929514b36a1f830ea12702bc91288f1103e414c2c7922712f349bc13b94ac8247048c736969f02464b349b393c1064e2024349859b12f2035400b802500c601dc03a908f2c8e0b7c97f83b5076656a47ae83e1212525e609192cd26ce509c8098357008a02bc4118819104e202c4b1838f2b160cec19e800b054e111404181831be625e2a13c327008a02bc411883b1032202434983432b4a0b6c1e896af1eb94f0602288090d2602bc40f90511046206441d82630462209c40593c1064e0d0cad282db2b920f44ae38f5ca783404c0f796a91f354d9e09196a0a59b048cb515269868653fa6dbc72d0da5048e09189631b6e39061938e4a9b6f5a7c09194870b3a0df4404869312c6392c966948712c620243498e4b1b6e0f2493482da9b6f0df4b0287232b521c8c13388598fca21621bcd16512c63902091d69f008a258c98194270d26048c9b3832706f20df42ce8db7259b03548479269876646d26dbcdb72d3e258c0229303015e048c9b3832706f21c8c1be882510ce208c41d881928ee08c48ec92691a9a37240f481852b8e4b341415269ad3e258c0229303015e048c9b38327284e1a4c1bc872306fa36dc413880b103e4144ad491d90db608c428f826327825acc797884124d23e729e0c7232b520e3c055889924d216228ecc3432d4936dea1386932d3e258c0229303015e048c9b3832706f21c8cad4837d2c0a1674411908900b6591c6db936501aa009403a963e9b6f0f840d393c086f30c9c02280af104a219c411883b1032207c828882710164c0ca3b85c7284e1a4c2cd872d06f236dc7b081e9030a4bfcae3806307a2035416d823106860a0c96690169b6f166c7008e052b4a572c80b8db701aa008c03b91d9211a424ea08841c9b6f08c413196b31f3d0de67008e05015e208c40c882710160d5c1ba83790676002c97f8f611b6e572c84953679fd65ab42ce87230fca1c3438785750d7645bc3f287231b3236741338859a11a1ffa091c045015e208c40c8827117a202c1c79303103e51dc2e394270d2a1a6434989632d3e45942898fa71f9635fc6c1832706fa167439196052d563cec2e6885901aa005c0128063211e0b7c04294a102460d0c1e8842f030204a41538fb9061e25e4439844510261ee42404859808a4c0c057916512c63e9c7e5837d103e4144413880b284e08c49b38fb92d6621629b3cf3b1b0a360434983432b620b6c1de915d092e43bc7b781dd26cd5aae2ce837d1b0a3604828805b2b4a3ee4b5580d50046009403a91d92c7f0b7c20e83eb0fda0d64b1f56ab9b0a360411896b32d563dbab02c0772c095ace0f196a8ad631cb436d56af83d2571ab56c37d1fd55aae8ae811523b15aa622496a7867e003c0de56a58a0a0ef2b51d1651f8d5a864b18fe6ad3f02ac8b28100ad3b1c3c2ba86bb211a1834967569b8cb21f428b2c0e522c95a6635786d0ad2f07ec0f18fa0833f07f40cf56958f6a12a2b49c3432b61531621894c4ad231a74597568f86ae4322b46c8d5214204eab45c6af0dad4dbe3bd936ead131a4c98352bba5764bca964c06525915a1e3c4870ead0b3bbc0ee8ee2a0bf417c87b50a387ca428ab3fc02f003a05720cfc115033d428e85194feacfb07d40595227a312489c99155a586865692b3dc8f1228656f2b3bc7890ffd58ae2c793d6a5ef1a4c98c52cd83ea04b423480830016) (q (ReplayFast.packedGroup 6 0x20b442796bd16d607548dd8d42ad7b074c10f81bd021a350a5fdc1d916d602dc5fd55d991de539a9fed05320a247c297fc6392b85490611892fe9a3719dc01f8d1b1a7a2be49fe805511e205f44689241101154ee1e583cf046208d45e58d66a77b52fc06352ff87960f3c5e58d74a3f316648fc4c678eae1d2c1e482b307a61a743578c66a4130cccb7e51ff879a0f249044f77864a5afa041cd811b625bb4b9380830a6e5af468491ff1bf2160c7bb94d70bda4d6c97f8d4ca3ff34242cf867703e25004412907b049a38041be91ff0796187c31295d91ad54bfe34987b504ae41343754083ad7a4bfc28c80a700ba455c03183cb1a1200e4b6e8d6b03ae49cc4118819010605f49de52ffad7a34246a6825703d2061497f882500c6219cb978e0106fa54ec81f572f8b3e0932b96cdd70a723382b93d6ed1b62375c68480e12b8e3382b81c7270a0a4a02b76c0db1b614ef61e483cf27795af60708ce0acf708343dc55d7843e4b4aa7ec06f2d9552fe1188bcb8c7207425dbcbcb08e22eda93cc20f0f710266b6594cf00de0412047c08f0132455a923c76b155d33160d982269953043496348e78c72082cae147b98c66570a2ddc2230b0e55622aec3cb079211b423b8ca8849b03842ae9279049a16ecb7696bd0e2a1634b768ed52a3623dc43488f3103223c48a18d0d01c2385437785f52e3a1a4c35586e51d6200f439695d70c9e33122ddce151a0e342c38a858d1d96144c29c803f18da16ac75888f111ea0c9c8a1884f10fe23444a685270a4a1a4c34c86952b4a3b1447285bb0dd259ec3dc892711d636dc4c288e70d620764b5486fb046e1f62126c7150b1a038412694bf2dda39bc0f891632a36397c47888ef29fa489471c924701595bb638a858d1eee14dc2d5893d2e4d52fe12687150b1a52fcb769702ae53075c7ce5703ae3a1a4c3558fe92b474e2c919d04d29e1093638a858d01c248cc7328123008a14dc12695a31cdd0936ae580e119c209342f88e3903ae02b441389e10e5a56f4a7887b50d261fdc840c7e9210148ce38a858d0dde52fc01c95c71bb6406c1268f9303ae49cc4118825244a206443388f10b5614dc2f89232addb3ddc29b96eeada311cc19f5639801a518aae3c539024549e676980e11cda00e46fa855d0dde571c80994fd1f36075c0568823104a206443392792baf17d42a49232a4f33b4cae3901329fa3e6c0eb86ef24f1571e76980e11cda00e437781ef015a209c4f092792b8e40943df9728ab8f17ec93885832b4318b4995527981c239b47698039015a20944338823211220646fa90192e5a14dc91985c7276214a4b818fe6a4671cb42cd86170c3a05f493c82310cd248cc14154db9276243c37386510d26171c29954ab822a1164b1c53c183e65b422c5c7b522d11576070855d0b16163438a93c11c56385412b96fb104e489473789e111e243dc29b8f8ea783162c2ae859b27823a2ca558ed52d7a07b40c287150b1a546c47b8869050a08c4479881900763434377854924f152ae9e08e319a12343471853c18b1a1c54a5f93c129563d7aa5fd5a1280152ae01c94998b0618b42f6935b23861ed40e99154a783166c01c87150b1a1bbc070818504ae07a4b7d8827104648944f0881911e216ac29b8f8f1bfa37e4396927904c609a41338227205e2c9c916840503613e3e2c185ed1f1e4d6a923c0072ca93e3e92394aa8b1703847368f5d0b163b4a720c77b0eb5162e2ae8df504ae208c40c881f20a200ec0c286ef0a9239042c58f8f24f31cb493c4f8f8462098ca5f8f9a9c83095c4118819103e07a401d81852782166c2a48df11bea1bbc3968e31204a502c72090131f1e536403b8075205e48b29e0c59b0a9237c46fa86ef0e2638c48128e4124f33e3c031807701020c049164f8f81aa5bb4aeb4e418462098c93e8f9a9c631524718455d8aba03847c78e6501c238ac38a80e11c2a048c0f485371d0a1a4c34e8e412d613e3e2ae87150b1a3e3c7ab8ecb04ae07a4413922513c2253447885ab0a6e1cb474286e90d261ed493c4f8f8e2a1634070838f0a2614e401f93c118da16ac6858e8b11e221044688ed529b6149c2e385d50b9a1a544728f8f03d6075476294991d353e3e38a858d0b5623cc40c88f10112450c7c7879b2b794b360f68ecea0930ad4a784f8f8bfe01a40c280872b8e563c96644b1896204c429084770dd515760708f8f1cda3d7476990191fce07a434e8e8504ae4c643898823204a20ec824855d2025412601c81850d3a5b1400790489f1f0384736832701c25cbc29b86ef1eba3b4c80c8df52daa3e3ab97c0e12e5b3b4c9e09018ae535ca4375572bacaa23bab94c6932e394d469a886e6ae4f49c4b92c69329e1148e3498522ae4702c441389e12e435b54a78571f8d565c7602e85f50a9214cab8dc1d71f2d5c6602d8343064e0f940ae802f29fd5c0e3499702ae2f1914ade57158c72486cad7487190e20af2b89c9670f1d4bbe34992eeacf71c5433b87bf2cf6169ab88c5c7299d5c3e2e3970d8a92533a5aec43916b94b3621192ccae17098c33857098a6e48ea7c7c1230a6e0114396922d082e10140d8861d04ae171c7c78822ae0b5c1409157078c121802b82c5372e070c9cb5853db8c72098c9ed570182364cc2b7fc5372d615bf62a496b0adf719dca7b56f9864e) (ReplayFast.packedGroup 6 0x163c9274d79809e41d26b3c5f102b1239e31c83cb079e239a6aec3c9079e015494a4d1b91ea5392668c083193b0f241e78055265931e61e683c900b60b7a633c539296e4fb494b4c09807e01246674c058612421a5fec1ab0c392fde10187b897e318943ed8654978f148409c4b6da8ee2da62e38b3d83564a424f9c0e100cd239e12881d0908346fc1ce408f86120d7c60a408381060e3c2cf884100ce0f341e4871b13e6023c4ca8d9300a2239c41389e1065a58da473c841011e27cc041838f0b3e019c4ca8d931e4e15c46bd88e70162514c0e995c31acd2c862fa815c811f023c8db80829417167c08449f3811e020c1c7859f0212020c473938b104e278438d91f511ce020c1c7859f1082019c4ca8d7b13e601bc2cd80d504c6359c0eb92f51bd527ce47390592715265605394fc91cf023c6844861a7320004b15484392ce1e4a420c59f01060e3c04781048ccf0d7c3334817a34640fa3acd0390db1199e1ae8d3a8ca319dc02486670ba21564a2645ff8a72210a092ca8508d22a82047cd8101060e3c092808f01ae102c2008d990bfe143c1c7840d08160e0c1e58d291b921c6c2c7835d223a3274a8d8d6b2cf637e22ffc04d079a0f241a49132811f023c6eb8083071e167c033871b253a0d7469445a986ba4a722aec5392c5109be23a8c2e824b023c041838f0b3e041c041838f0b3e02660338dd6811f0f341e480590132023c1a486ab05c1023e041838f013201642ae840d0816103c047812500de0e0c473826b0b5209bc6bc8d3f1a3e35741ae81d5046a02dc5b445a987920f3c10e808b02a909be09280830aba01bc0318d290b1e0d744bd904f257904966c08083071e023c6cc8401081a0cdc6708083081e100404c826f036215741848d4d007a018c1e481850102265459e80b7102e2c74092939484df08742ff408f813226dc10e808f081e10040d880831b0209bc6a6818519c109be200840d071e0cdc3298b3a811f02644db821d0416074c02c814f01060e3c2ae80630a320294206840b081e01bc047826b0706533c2e38d811bf219dc1378d3d1a3208d41ae8bf684df35ac3ab87530e961d643128651121e414c8289339212502666e4809901063604273838f08161004287855d0b3e041c06785a9016e21042ff808309ce100420781b104dd21061e583c9180a2db42378c0884df210413b826f178d21065ac8273164116a63a9874b0802103c1e583c918c62ff43e885a918f206c413b8b448133020c1c78519014a167c04c834d011e465204cc40b0802143c28c80a50ea61d2c1e583c9136e318c047969b0131205667983091b51194e67083091b3117fe2fa92d28b5317ecaeb421f8d2622ea041cdb10106087c6c0455d814a146402c9156843f087c69444b18bea533a142c8f1288a23ba10fc4b1043e075c2c780b1103e414c82891f10aba0a140918dd7224237e2142c21f0962075c058855d0b1e08d440f9053018e0004031800b104a219c4119089288e41bc205840f036609ac2d480530b52025c3ab874b0b52014435783c9050a30045fc8bf1056a3662142c5a9012a014402783b5050a36646eb8d4d0d3a4ec409682bc850b0a142d28b348b5314dc1e683cf0b520ed41d880a302fa0a142d28a0b141a00d22d4c9f513e6455a2aec4b1046a087c0eb956519c112c66b584b1043e4bfc0e98ce107960f3ca5f95648963087c258881f0aba4bfc0e980b08abb4e2c6ae8f770686463c6b144b18aba414c10f80ab0b1e167c1e583cf1ad602a497f93610c66074c1078d4d03a2010412b8231104e208c41280c713c220ec433806300125b2c6eb81230a6e375c6e484b102fa4cec6cc835318cd12c625882828abb414c2c783cb079e157410f80631bf235ac05496cb1bae048c29b8333214e5ac497b8d4c843f3424076821e8abb031c1188bcb1ad5087e2ae90530ca6087c2c785a919de490493745a98aba163c2d485ff00ca33822ffd05307960f3c9de45a9843e3424052840d081e33442d48d670a320164a3345a9908214e468d455d8ca6342410f8815106e2184477890f22de157497f8d6a8abb074c2ae8d7519de081410580651ab2373c2ff8185007614dc29c8de5299e46542e38da307a604ea2aecd6b15f214dc33b81d307960f3c102820b0b52533c2e386510cae187c0e88231050a0a1c2ae8cd7030a350a2d4c6770b1e4b846a385a9199d4b8633b92e12a76416c66d52e18cee21042e893c119ad45be0768d0897f70a8c404c0472d85194e684821f2cf635aa10fc58f043e202468981db0c4a4ff433b88ef121e539c32987db1a292026205840f036609ac11a858f101204346fc8625258e537c00692e0901303b44044b6b8b1e4ea2404c8091ab22c6c6674809846a163c02a8b6b19de19dc0ed862527fa218448782850ca205f42e3880896d7015411a858f24de414c4778b1b16d643dc707859928d245ba5b5c539276e379258dc58f046a49bc41680650c4a4b1c00888e4843f102c20781b304d6342411a821f044654d41a380ed263e26dc5b381d5199e351c69f853920f1087e07682350b1e2dac2248cd700ca49bc416882f10322fec58d821f1a8606149be94a10a6e2c046e14b1b99ae08d4200840f2376350c0d8818516352fee22481d5036e350c47295d70a2617ec6e14b6b846a0f2c5fd8cd724de))) (q (ReplayFast.packedGroup 6 0x1dc17891ed13ce274c4e389bd0fc227ac4ed89f10dee51eabbec43907e206941e4977d211943663c890d92da55df622e843907e242a436c97650ad21584902913302014f1e21c90a90792423415583f1027e053422e856b07665de416e93c72ef644cc2b097650db14f1e07693c6aef704045338077039e15c49f5577981ea4f1e9e38a66aeef1334bb757758b8a1ecc3ad57738f12133c9b3577189961e2c17d9366961b2c345879354aedf4f1c13544fb899a13ec5788a66aedb0a5c0a481b0aed71d0c0d083f0aed321bc0d848f9845e23e411250f5aed243d474081e71d1d43d60ef90f4aed307d4795474987e21d2408e576585ee5d92bb3c64f0c9a2b3abb2c2fd05e115ae21c84c90ad6143c8fd89230e5a1fda68bc763298933ee67d824d1a2d4c2e3df8b9a8ad70a4414b9765099215ac93a90968ad715ac2b8930aaecb10e426483f10e8a117abb1c04128155d86bb08fff0e2a3feabb0c71b0e2e4082bafcb93173619245c853eba6aa56b2178c14d27d50bb617882eca8a70bbc0699452aebb10fca66809d2a2d5d6e3d0912906be50c2b88c5372e215d66052973e8e0b1c141c257578dbe15eabaac8a928c95d4e2c0972ead835b0487b57438c5a08648e153d58f6a56f2985c5632e854a4e03381049fef164ca2a4b6b8b1e4474a3049e58b1e08d496380c700222dac41649cb90fe4e5447243c7a526272c2aa8e5f244a23c44e5853721ee152433b83c72b8e3edc95890109397272c1e3d22511e2209c4f08ff30e3604ac1e386e8939718940f289cb0e5a0e3c91288f1104a41ec40f8677015606cc31f93d5078e19542e3861d1f72405c0d0871528c608b44f249cb8cee46d42868fb8878f0f1c31289cb25250f1e3da867703ca189428980070a2e14540568827103e202c8288ff7078e16ac8d087b70f76372c7dc90171026570c46d8ff3261614f27fbc7150e361ed433b91a11fee570c7de57518e3e46d430d960b24695cd6165973485db0bb401a574f8dee1314ba6c79313021f729d5c5f527555d2e34e92daa8af1744a2b56b7ad6e04e2ba4c2ef07155d1e3be82e0ae8b48cc05854098fd2135c3384e118aca5022435c03d1116223443588191c210afe01e808085730afc00282b8ad53213c43f96a8ad2311247b6498980965a423a8c7450ea21aba4a9c7a10fad1c7637b87d70e3a254c4c449518dea1c744a8893512d21acc39a8792ae87425c22f81150c7a4d72920c41108060cda83ac7bf2481246683a8918ae83163c9968af8a43718e4ad795c924355766a3195d8ae7f0164b1385850b324ecab9ed6c129cd466641e9198ae77164c2db57398d3a568a9d9c51927664d62b13c5652c4d5cde15f807f026151ee2d2879128f61c72b25c2b52c955cd621b957a89e70f2421b841c89df13cc1fb84ee8adb15ac2b687b2ae672eb41c98beaae631d94869d0d328f9309e25b84b5184d17ee2c185faad3707c40f48f52a48f11c492356058636581292cc05b24b15936146964ca33f16448cf563181ba5a6a92ac11524a947fe02f91fe87b31dc41ec41c184b60702038c0712c613eee2cd8fbaab0710c4ac14d89810636229aec0a926b9476e02591da88a30f0c228538f80764e3aa70d64729c14ee602d93b8a72315d49c854c18b265302b97c5932409550618480392716412c411800b2a815c9e444839caddb014c355832d0a660b6c513916cadcb1aac43756dd86da527ab65c62d28515b262b1866c922f1c5448b48878b32221aa2fc5df104e48942e389e111e2517ab61c04127d95afe0be921cad7b15348ca532d91e24cb4477569b81b6019ab2bc36d27314f862d593e1264558de2a486d8ac4f1b7c9ac55d7a2d2570e3da95658a1a5b92a9dc58f0e3644742d554fdab8e019aa6fd62724cd52fe2ca9204a89b0174a2653a18b224e82906d20d106152de2a18b00a95706848d2548383f65b22a34d65705b9519e34e9318a8a7135c1c552db808a4b6c294544d8a8617d49145371a6e220b2a22c6330412197aa07c63d29554ff63498534a7e70d941cf53ed86ba43229dec06702054c2e9859395802641921a0d04f06814cb6427905323e14c160228513260917ee2fd940ea5ef1c5c8d352f58ade2604a3e52e18c5a4b3c3f286091c461fda969c71b255f546c4789295a286469a948d04d2a7149de38c858d0b59490605b8b84a447082c92143d9884a04b41ec51a380b60f941704e979d8e3a1c0f08e96a33314642c192b8a2df079405641758b8605d408e513380ae4aba83ac855110a466282cc0831bb938fe021962a9aef21848b7972d01ee020a430c8611c7e347c041916522de348a430c08322ca38fc83a88610e2a36a48b78dea90c3163c1e7948310c223c41b6913320b235da8b7c05f064e47fa899d2250b1e02bc058800703a649da82cd225015e001c9f94e3fa0b21c4c38a8d29008602bc412907b0106459483a8deb0a1a38fca4b8e0f11ce03dc2a48d7719e6200431281e5244e1ed491186549c7f010c05788231076020c3a9874b07920f3c6e9913310021f442c194a317ee356c6bb81f507a6043471f8138a26720040e98dd301061d4c3a583c9079e1f4432c94a317ee356c6bb83d3021a04c40be90938a92187283ad2b101054166021962b1a51359e10a81a11acd3dde1e483cf21f9379600290649b9f) (q (ReplayFast.packedGroup 6 0xb445bc47a5930206944c0814d0872289c05e83c9019e10548ad89090f4a13ec049856b13760cdc16580bf0b02041cb1889c5171926ee1e480cf082a456c4c0814d023e02f448484fb099a5dcc049856b137610e44848a270f4a21f40838067138a2ee45e08bbb17862ef40c790f1287527164e2900d2d221efc2248bdf0cee3e524e2cf970892403a4ddc439274e1e1a4c0c0bd0792033c20a915b121213ec148951502da0b0c21c81b100f60fc43ae82b31301262ea4d93c6930302eca668b7317321e3c218896d10f20c4c1738b88858710e40d8807b07e21d74a8a805705660294a6680bf058e022c16189c713d626f4173878f08625922484c149045102f606784cd012615ac4848563039a074422e814913ba1deca8a80bd06a2260205ec0bd13030cb49834909819e13342b58a2712120a5ca09845d02921deca8a94cd130240d49838bca930318cc32e49098ad6033c26694368d1f1e3c303c9810add13ee0e980cf099a0a44bb980930ad6289c27d860715e21a3c53386611c22497c3fa870d06a224244c589bb120e3a540f78f6893773a840f78f74931707640f18ea3120e3aba484cff3120e3e447de81d71d91241e38b835f18b91e9629a93a7136d1a3e30381a50d1d1d2604e86d68d1f1e940e98a270d1e15ac06784cd0c0e2bc40a684fb2ee6024c21c837503a6198405f8107274e14d403389070e923f0c0ec8f96920f403c7c581db1f6d1e9634797730e561fda347c0cf099a074cbb98a270d1e497c8cd468f83a610e4abd80cf099a181c0a697730d1e0b2c3c3468faee6033c266860703a61ddc3e887a522c20534347878786ea02fa3a4c1f303ce3db2347c09309f61fd421c80cf274e1b6c04f854f0da6041c4b086bc8c0f13ec06784cd2ee615ac21c9515036201440e98b5d2166022c303463da55a002c94c460783a62d74a8a943706ea05b474b80bf058e00d42dcc5690ae219c227dc4ff019d0f0e80981f903ce3cc21bac55f0ac619c2067c4390126033a148c0930872132c067c50f2ed64d9a049c0930c7a05b42b085670872033c9f5829106ea54540a6976505da36da1bac291012618f40b680cf0ac2159c155850d05850a461ba86130ad633ec31e816d052205ac2dc42c388720bc401a951500a206c2148c0930ac2159c21c863d02da033c9f583c901c20a6c1db83bb0362460c178908d05ee1b4a067c0930ac60dd4309855f0ad633ec31e816d019e05ac33640cf86ea024c30985630abe033c336416d887204fc3a4416b85225dda049c16b06ea184c21c90a90e860f2484684fd2b5a13ec67d868f012640bc6db816d2eca0d4c4e1416b856633ec049838f144e05ac161832707850b0e3c384fb034215ac09f8cfb2eee029c303843907920bc49f582c30556423439695a88f0f181c27d83750c2605ac1598cfb01260e3c513832707860ea44dd82f1055616e2303ccfb0ad613ec0d281a106ea184c09f868f0c0e153c08080770b735dcc33743c3937a275c1e187632ee2531417489e28787271c4de8d1713ad05ae27d8cfb0126289c21c8bd502d61db45f193a7173105ae67d809306ea184c5ec816b2ee62fbc2b58bc1144e2f541e184cd16e21814484898b0add0f0e049856b19f60dd45e0816b2ee62fbc3d0861317b20f0c5138bd50b721e1c4f589e9034204fc21c93670f1615bc5f28985130e249c48386850c0a2f8c5b893eb0c0f033cbbb416b812615ac67d8375178227ac4f48a2717aa184c5ec8bdd034204fc08f82ab05e201dcbbb8b7102d61814484898b0ade2fbc3f88bed0ed2192430349bb93aa27a44dd8d17138933ee1ba809f13bb10e4bb6468fa2660ecca8a814d017d18f6054856b08720f2427d813f02922bc49b081cf05221334bbb85710c7a1a3c846902f00ee5d949f58db68d1f1cb43a187890d1d13ee1ba84390a1a29fa049c72d0125057e15582dc81270edc0af877b09f61d343c480930d1f1f443fb409388720edc0af95ad0ef60fc427d8419027e1aac4ee81d306ea14dc513922d24be3844a38850d0b8a4d54049854f00f233ec0918dc503de35f22e2c5610ae2197a27dc3c908720edc0af95ad0d461dec27d910507e204fc1ba81d3144e184c33085c52a3113ee21c83b702be1dec1f8813f2b5a0b5c1d989dd03a60dd42b5809f0d1e104427d80bf01b6158403c93548d1f0dd41db843902be56b43bd83f1013e0a6c309856b076604fc0e9977905ae27749b3977b017e036c2af85632eee19b20afc6d32b520ecc4ee81d306ea15ac21c97710536027c0d8854f029a057c79580bf01b6157c2b085652eca5dcc03c870d05e21a3c35e4f2b827e074c21c83c914ce040457881cf22ba15c4bb2415f88720ecc0e98a27079219843bb957b02be0aac8464e97a1ea3a5c79581f71e653a5e87a8e9694ff15540d849dd8aee159c05480a503a6289c32f850d14cd0dd651383750ace15dc4ee829b2efe197c53f577f87660dd44ee89beaefb0b9ca624d1785ce345aa3dc78b0dad4f1e35e86d686eb1cb41ba48399072404a916c3b3263d0dd61ba877b0e860f2436d84fd205d0dd621c83f1034210e4854832706ea0ea4513845d1c22497ca1f843907e242a41e486db0db21a8c882865f0ac25d94bb9870d24590dd621c90a9064e50fc21c83f108ba42a41c783c9211a0aac9e3977d06ea) (ReplayFast.packedGroup 6 0x1ecc8f64af18c725b6a53fc68d05e1275628c86ae931754343c34981ab0610c4875496b8ec61e3a496c9b70d5d1b567e497291da913d64ea8ece87e7041c5de80fe8633012494285d12d190a465e98bdb0c922fa209fc9811d4e4b3474440bd925a29fc74f8e8f03aa3ab204dc051063100860498495053600840a894cd291a10e40d8809502be423c4b5930720ae027c4c54091812243cc79c409183b607b479640218126008424a849709322e8a010c3f3034a008436a809307e60f9409f814d0522024424a8439013658c405e8eb51c32141475f83091839026e14d86d501260fcc09f82910122125424b848502d62bc404d8ead1cfa3a7c11a8c0081370a6c04983f3029a125424b80bf0b02141408340218daa008404d83f3029a14cc04983e5027e0a440488495092e10e47678de7017e15840d284f51cd23f940108ffd0612307417683368dab026c1f9814d0a66024c1f282910122125424b848516ba02fc2b196db172a406a27ac3f30136024c27a83b707764d9cbb286d4972b02fc2c09631053605f434e8fab1fda3df4780858f046a0694727803f0a724b225aececf0d3a3ad253fca7f216a3a0a53fc1ed03b63a024f4c1e11d290fce21c829b0362022c04a9769299a026c04883f3012518eea868aae87e71b6c3f986d70f16125424b84850932119c1e48ba309f255340af83f30eba18ec5cc8b8d0d1e2e7231dc63b14fe31cc64a8c970f3a1e1c26089e894ff1d843c7896712361d8453f8c870f0e31ba53fc96511561d8453f8c8118ea326429094231eb607547e14a7f92ce246c3c3941f0f3231da31dcc91190a31c46478c1d0ed2193c3ce84312ab90a4604d80910126125424b8485093210e414d863b299a06c4bb486db07760a424c0c9811eb607a47e1498183e207dc79c429180f6137c36b86db2ee21fcc4c08b99172a2dcc5c482910ec243a24c0cba30e2602ac4c08fc31e7e3ecc94993d10e42038c4138fd11df244dc9f94981815607a44c08f5a8c7702ac0498439029a04fc1f280bd0c7526063959292817b0a6c04e83b713020cdc0848597017a481231dc09b012610e41e48a7f01360534299809307ca04fc14d8091092a125c242849908722ee45d1968b2bc60fa40558497090a0f2408481052526029c4ea8af10c7613345ae4bb997322e545cd8b8d16e61d84371879d08622e5c3c987f312ca2e7489484c10fb129fe27a83bb13e1026e04985050126125424b84991746024c14d8439013e06c41f483e5013629fc30985370122125424b848509322ee45e087f3178a153c0844bc5827e44f405f8561017a5d943694bc18536106409f913d013e0f243fb80cf0b6a02fc08385610ac6159403b9775055e0bc25dcc49909f25dcc26f83d126ce33c46d387f706121c4c43583a094ff024c24c85370122125424b8a7f17722e8c2a490791ff92ee65d18fd894ff2ee4049843907ca29fa04dc439029a026c0d84bbd8b0202fa5dcc50701252eb62c793e097475d7c5d68ba319192eb6327864d190518eeb6d940f0c752e8e3258c86970f15e4a894b7d8aee15c401a49f193e21b6a5b8c04d029d2d7628e83c926ce4934157803493e3411436840918126125c24c84390cc20544048850703610246049849709321984a46849500a2024418cc31902bd0246049849709321984a46805102a212542f0861516ba15dc2b886330c62047404889f096bb024c24b84990cc21844bb986630abe19aa4f8d47b29c102460288091262927a6a4487d893bb041404580d48b8305d408e85c10c2d2756b8d8fc293a35acc79e49c58b8218024ddc5392ba5260614d912c817b159c2b082ec812710e404980bd08220a6c28749098f32131c6714453897e114a3d2c4c72ad51e1e2398aae8e3b1e3c8d5867c8bb327344eb89f113d615ae3b1868e89f7277c010803482db27444e98034819f027c14d85b5021102f604980bd21de05b406784cd082a5dcc1e4915b0fea0694084854f06e70dd4b9d43118dee50c205ec09302da0d4405e429197362e445ce8b8d17122e645b987692eb625941d540bd944e13ec05e816d05222e4406784b32ee60a5c163c7630ed22fb2161d1290add0a5e5cd8b9d173248bcab54291852e55e20b6ca2706e6161c0b6941326b505b614d8373144e05b43fa866082db0dcc14884fb017a05b42c382c3263e0b1c51380cf09665dcc2b5866117762f84b9a87a10e390b1e1b9863f014a13ec06784b305225dcc049856b144e10e45ae86610b8a047c98f957b05364e9cb9a82c705661fd4178808b06222de45be898117050c463c385d90cf22f045f787a1062119e621894a68bb3259c4b788fd1242176433c96310b3e041a3c3cba317ae2f545e98bd108621d84ba7437389f6033c26684b305225dcc2b58a2708721e943bb94132af60acc3e887f50f2e1e1c484837317462f5c5ea8bd316fa15bc17384310726551c4c3471d97c22e945e78bdd17b62dfc3b186f722f60eaa1b9c7a50eee504c21c957b0fa21e5c3fa83c9019e10548ad82b309f6133425982912ee6024c2b589090f0e2604188cbef17522f9c5c1856f0dee0b9c1c989870e3a0dcc43b859f01820c4403d810693031d8c3c7896512da44a443c856f175a2e1cb9982e72da51e1ea0984392af6015cb9a878692132f145e087d9130e25a4a1d8791177a)))) (q (q (ReplayFast.packedGroup 6 0x6de6f88db1016a1c7c38983cd0792020c0db949717ee13040e982150432356c6a18d3d19ee09bc8899745244a1a4c47894e50a6e1a34667902d1a8e57b4a488d3e8d1b0c2429c8d3f23fe351a260c0830e3e1c4c05a8db1036e525c1e48d670106356c6a1826f0dd21b9c3da869318c20d4407582f1199e0c2469f426f81062fdc69e893b128a414c398911319ee03ac667929701b234620dbc1b71a9907f649d907f2a6506de041840d08161004207826f19a206dc0e9821303fa374c6e88d011ac60f1c058898f24ed06de1378083036e19e426088148cf30f241e78d788983020c1e784c107361ed4ade89e111ea53940d091672e5913066c8830919ad0e6e1e583c90a0e12aa137c08304de0e6c1088d5d036e067440a439b9c1e458c68a426f8ea61d2c23387d101060f2c1e4826f0736344c26081d32e8a1a4c63c83550532318a260c7530e96119c3e881b706aa31821cdc2111aba06dc0ce8da3061233ba137c7530e96119c3e880830f7e469c49d916304de020c10881fd19f259542898a551a0647fc1aa426f98c206dc64e8354836f016c7bb40b59b621c7c38987530e960f246f8808304da06dc1378467016a0acc1cd8355043208443e8868d0982234c3df87f3051a35641e98c39186624245f944c18d1a24b4623439b87960f2460c8c1708d211c44968c1a816b119c0e980830ea61d2c05a8da923fe37ac033839b1a2a086402b87d11c1e41d4a43439b8cce420a05ac46703a6020c206840b0b1a19e41af839b19fa47fc68184c100ce548c1c58063182a286450b80b522ad0e6e23387530e9608643e8868d0736222c8a191a70dce368c34982f08cf302c441389e1226e1ba433c83a0898333d40338d0284df09bc260835f1b5247fc6f580670ccd1306041826f0982141c109821707960f24159835f1a2a356c1a780412d2a45a2260c35f1ba509be0e9840d081609bc2608dd31b2247fc6e180670716348460a9507016e3402260c26f010609b4206840b0a0e0e141e583c9185230546138c250842129c2768c2d118e1dac88783d484df020c206840b0566372410b8385069e30520dbc1b707960f24137909b125a1304238847316ed13061e583c9185e11ec5bc41b787960f240db84c1187630bc5bc87f30fea310c61f8c41187a1e643b2947d0c9a556a260c1b701061c7c38989d9137e25dc25e84c10736222c43f8a31188a1fcc6284a31a57a43524dfc7f5137d25de0db871f010627641e583c912ee109ca3e90d512ca259c44a8a311836311c2558b9494631c7c38985070fe6374c5188c53172a308a518d75b2a6646fc1cd4977988a28c462787f312ee0f6c6284a31988a1fd45c18c4f248e193462649d9879230c42838a30836f020c13683cb079206dc4ec8c2e9463374c206840b07920d7c1c28c2493b312d461a842d0f73212427641b789be020c136842114fe12d427688c7118623148878969115644a448d947d036e1fbc4ec41b78e3e10342058401081e0f2c1e484ab1ba616345cc8dd1248e1ee45188b851ac606dc88c4b99989e1e74ac08b95226207845b94b958ed60f545b3c2b3069929fe26f808304da10342058401081e0f2c1e48c1916f229fc62084ab172a2d9c6e84b9589be0f2c041826d14fe0f2c1e484ab187e435415991930b0e0d525b3c3cb0c9a30f253fc4210fde310c61f939b283127662b78c5084df0f2c1e489d908d609ba4ecc3cb07922ddc2348b78938b19343e049bf988a1fbc3b2868f189124b61e583c90fe61fd46298c41186e4bd462748d387960f246188471187521ae23d886a8d1b0f2c1e491e10cf30f2c1e4846d08ee30ba2e1c6e7228a25ea2e0d04f293d15de057938b008a364a24cc88b087321fc95e43f393e626546ee435baa060d6a178c0572c8d0b5e01e82c986120ce2163cd2323fe347a14bc58f27d906ee4138bbd13c2171c46986ec82d70d74698414d8986058c862401591ca0054067c1bb067d024e29c8bac81170194a5240218872024c24c8497092a00843bd808b053606c40a883e502d6033c0a683f3014e13e40a7936700ee0bc4346892d0212513435740cf8f1a1d3c3c48617125a033c3fb416b8a0a024a045c1ab0042024c24a8497090a12640458b9d07ca05ac16382970ace15dcaac90b3137d0b1e16883e50ef6119c01885610ae255645c381cf017a27644eb89eb13de27344de82c70cf2192431d429782d610e40498b9d07ca008416b82c9011613e42828495092e121424c803505920b443bd83c90d561a8c2aa82970b861fdca1f85c102365baa2e1c6930d7e1cac38f8b952526170a14bd7710db21fcc39581052526034c14b813f0cc21784af9811c852f2e645cd8b8d16ce1d7c25f82968b8734146be8d491bc237b40f4974482d710e404984f9092e12141e4802300de49340b58ff4829f146428e86ae811700843bd8093092a125c21c80a5009a02fc0458561029e42ec53f892c829f024c24a8497009a02fc2b0808b029e26dc05280210ef60f949aa89c501260f9424a8497009a02fc2b2848501160084052856126aa158c04f877b09320f2430b878d02ea170c0e686690f6658225dec045177344942944b878a3614642b086630c0127664ed89d926a92df616b82c90ef60f249aa8b8716fa2d725cec0210872069485d4b9587924d9c92682fe96bb) (q (ReplayFast.packedGroup 6 0x1c649eb4c2f825e0f5a616c649248d30a621a843b05bd309e2b08569240930962139730977301143498bb8984718043549746983b12641ce4c1984160d1c4db4c1785ce0e4cb6948b185d61be4166473b829254522ebc8fd12361cec2eb4245897e44c4122885d11610c3e1738391061d248e49191fb0ff5300625b93e897ef18e40e54bf38b1e0db486480050002170419d4befa0c224ec4a290530e622fb68368001015d2fa61848bd097cb167ca7e44538f3a114a5f1c43b05de0cda5f0c29301a603fa5efc5930b6615ea5eec0d321b92f6635585490ce515b631b87e10ada19c208bc11700b608841f285e902b92f5e01f92ab28dd169e8eb85a697ab190ca2e4841908254ca5e9c71b06712f4638b9520979f1c6c26041fd83fa41825e5c57d297d2f16413880b2a652f0603288ef20a65b72447c593111d2e766f280ae9733049c0c590df28f92e5632685db88f604bc2ed4b8588662e0e3af955c96f310b45bbc271282d2d5e13d93e893bb27740844b21885a09fc9e994a694ff135cb194a558ed611dc1ea4a49850213b2518c6370cd524062108771149211d4480881107ad285ebae82b321a9276605b822e8053071c01448ff82c609dc9fc489b89264efa2edc76907ae226c40888ff12fe176c39dc73b0f8126fe00280b29313171c9fe48618b1e163473f4667836e01746d8866701e2340a333c05d0d1a06dc33389891bba36c4b9688608ccf03946d841b78cce36c407a8db1036e048c68441b7937e199c3468db11a12338429b808507960f3c6c080e9293a34a42c991772e7637e42b185652802207c82995771c02276411881b693b303141ab8886937f199c4c4c0fd1b6124b62c888ec8ccf37c43338db10106459468446678cce36c22abc1df0a261efc2ab92ba92130a8c34e9077131241cc46b84712a09239e02190c88d1b36c407d890901ee36c202ecdb100ba0f3607d80f7121101761e68db100ba37c40728082877f5684a6b429187960f3c31c936280bb24244738db112120efc1e483cf1be20a4402e94a31ad607746a6405d83a60f241e7868d03ca077402e8d588d1b074c1e483cf1aea07dc69e805d80ba2c82148cdb1125a0a446fc8db1077e35dc430868d015a24b4411883b104e41bc1e483cf294633846e48d991ad63534a6b810d07a61a4cb9b492d925a37e44bbc5ed0b06086c90f492d925a1ed42818085100124b61df8d770d1a02b4412907b104e27844308d6b077e576c2d286e885230efc6bb868d077e21846b586250ea618fc3a587d1015a209483d808507960f24ae192d90caa16941e385c7052232cc65c8469053232fa484c0831be11a3601c804319a50efe34689091a1e150c3468909077e343a484c0f51be123069be971126fd1a363338d0886b734a46fc8dc91ad6163c1ad466781e2020a2a2c7d118c50f362a283bf8afa0214b9d439b860221f2178d5bd13c2346a042c72d01090b068c4904d20c106de0e882351ad502d6308852e810b1cac042409986ca1644a9140859be202d4180871f0e26103420086cb0d9e06dc19b82c1010a0264b8e8d4c810b0e6c04283bf00be14c41789158877f36ac6f58d230b1a0d940329522873733cc66a8ccd06ca4f34b934085807e527404242c18e261c7c05a86cb0d9e06dc1cd840d08020cdc041840f077e015caef972d0582036403c42c180ae029415983cd07960f241e782c114f22a4456480b721aa11bc0b640858a720214a8488191a7623cca7245778a7254221dfd72d1bae342402493031c010e6e20680b508021c4c38f86c50d961b3c0db83370566020c13683010792147c8ca805f2bbe36c41a884671a1201048b487b50736074c14a804127a23a148b488270ece44dc1ce83a1096e2d5c27693e9118e2304887869f07aa1a1465842f1881a103c03c41b78aee0bc4180832d036e020c33380df077e363c67f97391b550efe1df892d00921a344848cf48d1b0efc9e89169104e207c4f09137129a1a32496cd231b265554681457786020cb40db808305e2037c2bb8c9d1a9915de1df857719fe33d4681890999fa1e7e26093768aef0efc3cf8577104e207c4f09137129a56f4346c8d30d191e7e0418d8f1a8236ac33c869d03a65d12178c05311760b1e0469158836f020c6d481b7008603ac68a41b79b7a45446f589952b0e34ec14b8d14816b1c7c38980b51b6206dc6f882c705e21e7c03389951bd51e7e69d858f0cce5b0c68a42f18106037c206840b077e0e2c1788d290983163449d890b2bea2514448905306ca467c836839f2a6e12ecb1c95510f3e538a178c3bf29e256f434982f10cce13049e88827103e44dc4a6880b11a654cc68f48d38b1a57d48298365233e41b41cf95370f3212ec40ad55129c51a3668f93771a45199e075808289830f2467a836519fa41241a78c5485e30144b2342c78e3e37c40db8db1016a1c4c26082c719e633343338537279a24ec40f82f127a2332a178d4f10d261a341788cd28d1b53c49bb8693207a336a333cccd0b1a447487b42c786120b1c6d48d3b23fe01946f585390cce4e62163c309058e5bbc87b88f111de450c82994f1252e1a4c67a82f11a3d0b1e184853900fa0b1c8368365105a20cc8a1894d29e256f448b876729da194e3428933121a1a7a260cdb1016a194c8ff809884df561c41686932711) (ReplayFast.packedGroup 6 0x1d743b3875f0d5e2bea79bc6f516153cce15986ae9e5b11dc2368a749e5712d423684ea985f286c23b8a1e8e0b13643824b5d899e2d720dfc1d7037d05a626181688ee31dc4617430f88520c3a5f0c3a917c12f761d68bdc9e0710948864901825e2402778c54b27553bae21995529d4318b47504ecf808a149a229c47308a53b262bf921e9d8f0154afc4ebf874e514a75ac37f2c0935d60db8d749b5706dc6d54eaf8e2a4a3a195c3350655048643681209d5b1c54af54ea58aca4e42751c54d2dd93a862bf962e8ca307b43284e998076563274ac04326050936136824c9d1f59ecaf84e8980ce041a743d6c7142938467088ace9d0715c42b4825515c53a064e18473147d39fe14c89da96bb15cc2b8841509922d7271bcad90a422bfa56dcacd1606148456d4e33949614845224a6994d214845314e27940e1484500418d908e063270dcac50d8a2882708c52115c9383e57b852115a937e628c851b0efa1802647ca7d025e2b3a4d2cc8f14f6049c4d24de795aa04bc5424de59bca077476181df1d3137967a78f2d03c63a22646c03103a615c40e78aa515da32345084dd38a32406c28c81e11f2537464fc812f140137263bd86ae901f28344d78b0f15aa2a140b1880e9acf00cc00f87731acd37168fd8d429b8715cc2b48dbd899658fa6dbc54f2e7536a63718a4a9b4f158400f83b3017d368e2b0801f053202fa6ccc7750c011c0e28e8703206d36468fd8aa29b1f007c01390b899fb33f41b6835f1e0536063c487a323d929562108a549afb19244ed4d79945a0ad45424d778a32406a6bac66720b135c6b54882c9ad7098c68cc5711a3127d64fa8a03050227f2179c2f30d79359e3bb82de9acb15540844d63951e273c68f846f2e6a29da6aec77d07e9356e53b8471151d35669b58aaa9a9329042368a569a8329042348a3a93eb09dc13a8aac8e7728e450a8a3b13ea0b9c39d8a531a8226626a3ca3b1a8728fc2388a569a831e042189583190a25c269fd667128d31be33b8c6e9a7b4cb4a8d4d3b8e2a595a690d3f70881347e4e78a8f08e62aea0dfc00f0016414482981be9a37166c05386372ead2f0e1b69484976f2edc23484771785212e42581889a3300c40e5848f03a1334e1008251286d06fe11a81be97c7334c5f181ef03e607ac7474d13aade1952687c915250933fe880933099fb3ffc1ae8f188e671ccc3ec4cfb86f6221a61ac71701320d94000908491db144c47649e9986a27a475f49c58ebe1e644e2438b88061014069838b19f31bbca68428d899a0a342874241825a090267bd0e3196133d633381b700ba35ea678c4cb075233ba640c433190133be14d91de99c70d244db4cd78e2e335626095bc99a73cdc5f18e8303f23ab2668c7a90fa131ceb01802f03452f8e5f1969b18e63b1a5f1cf371d4929fe31c859b2e1519d621e84cb14fe10740b8867492af1094093876b08f6255a1d2c3a517c511960e38464999f1e1c0ed84ec999b1df430e4ccb816e0d3a662c6592129134e0e384d3113532fe251973499730b2ca8043af88760ebc2874cb384da3312658c4b709d5327621a84950a1d32661748314992b152c8b64c91a92a02c25c2d00303c23d22122c79d170906d60da8244937322a42aa946491ff4d3c06a4241884a56020b4c0c302d20902422c991137227244f789d7084a23fc09688452b01323e0978129133932360da82731edd02f64de89c9056a277a048c0bd2c6202447ad8fc303aa3e5a643c78505d605325c2c64d170932160b194ee990743843c94c818eca049c8694c798f160bec20e4c77a25e579263ac70905f61c32639c1ed03e63a1a638c41d0646429417b82d898df163c99685ac98c712dc17384292689318639187e5236a5a744434c53841247922f4c5e90bfa4842628d29706ca16449c04c4f86ba4fb400280010676413c4bd4c4980964f72623c78d0c35310e14f9672988347bc8304c3ba4e2045c3564c3984b20a724bbc5071001140e0d085f52125077608f81e903ba01047b7850312ee30d461c8e271c7630ec71982971882386c0338e36988302bc41389e10e365bc261dc7cd22ca38dc2f69530987330d44bb81e903ba3dbc0fa81d3187230ec8094c39987207a40ee80f71edd30f62c7858d1de130e64bb81dd187230f40338c4098771f3428381ab0aaa30ec30d4c4180820a5c7764c3d986a07a40ee8f6f03ea074c61e4c3fa8964e2a61ec1ab0aaa448430d8f8b0f9a141c61dd6212205263e057898f28c130e60ee8f82978b2f149c549778a0607a40ee8f6f01f238e2317d053114a0034836450383d207747b789770a06039c776450392ee30d428181e903ba3dbc08f81d32d0a03946b98d7100ce18ba4bbc50303ba25dc7cd462f8c5e3e523e7d5e10f9e1784a974977986a15fc2a781dd223e30e4020806512ee3e7a61cc1dd03d23dbc07e8f82986f1ed4a2e4c3583ba07dc7ce4977815e4154836450383ee07747ce81dd008207d40e98503186a25dc7c5853917ca58ac7744c3592ee3e2cae3871b1f0125de6b18d650c5f470c31786311865140e0f481dd1ede25dc2814c33a4ba535a281c50303ba167c03d80ab0206167c0338f928a0707a40ee8f6f0082074c2818c33186a03940918eea986b02bc40f90530b1e0194a889226986714e47c945e7a20a179c41e942a9863))) (q (ReplayFast.packedGroup 6 0xcc00f802700623cac277903b1522119c23c89ff0f5a11840b647b995962aa4564842d0066007c013803104fe09e40b689ff09b61e544b890cb1e562a443d684648e672aa45608ac9085a00cc00f802700621fec399827f04f20a040b689ff1346504c2698a7922a22a44871892a8e672b3425d8ac9085a13c44619129118e25a456487330f251dde0a683110eee2aa45608ac9085a1fbc5658a6116421e544b890cb1b761ee44ff941708ce11dc5138a788f732b040a68aa906221ddc56487ef15962984590842d0f2a36ec4b789210066007c01380310f7243a40b647b982de0a3c0a587b89b7700cc00f8027006209b413f827902da27fc0a5816f0f73533451083910f712c865648acb155210b45608abf0c92529c4b78921164209e471289fe964319f45604a618c3a2aa43f78acb0a3a146c530847708da29e4548877d215929865608ac915521fbc56589a305024fbc60089ff0f732f74530477795522b0456684bb15921fec21687771642268c14087b896432b0456685710ad22c8455f8cd18c2219aa590c42d097600cc00f80270062529c590896512e205b489490cb283209e44ff84d323c11dde04285710ad236ec6df8777282629e4234913d15211dde23385710ac200cc00f8027006205b432f847508d629e4548877719a136fe2338033003e009c018910d144e05b423a8a789b771474019801f0a36009c018861d0eea311c3ad87a9152211a42358a790cb205b2188c14d0ffe0c440a6880086230c440a68aa9159259dc2b485610b6e147428d8d8122d61ddc53c91e5071751f44b890cb08d224ac809962921a90c460a68aa9158e2b2428e851907920f2c3a581b714f22a441ca846914c240e486a82b32d3105361c587f107161fd48f7838b0ac200cc00f80270ad200c42db8ac9243e05341e48401081629e4677850f084e268c1368293053227fc0b68163173105361c58acd158e2b242b98569029a36ec530870d0dee0e4c5108a4320aa32fc5628a7905d651f44b2893122521acc39c83109b770e2c8f785690ac216dc563921f1c3636fc21d8dbaa43f158400f849f093a141c785c0bf252536fe5638e1b071615a42b085b723de147400f851b004e3c2a0a6c38b159a2b1c2b485610b6e47bc28e801f0a36009c0a68e1b1b7e3c2ea1f916b00ce33c46dd80a30a16041a70dc51d0dde1bc481b8ac49b7f10ec2b9851d0a3615a46dd916b28e236fa6ddc4cb159233c428789a3052610cc3ca89ff12ca44a4a74414d87162b3456385690ac216dc3c191ef0ae6147428c851b14c21c3437b8dbf1b7645ac0338f0b029a0c0482a86d10d261dcc5eb86af065a396a0a6cac9158e146451096692c3e0b9c218840508220acc2878cef182e0a4c4d18873029a27fa1c5d1ef07161f941c587f31c36298428e9039099e0e14908c2ef0db1386e565838b15921d7c3f984cf1c3633bc4d18fb312ca22ac908850f087647fe8ff86d8a42315c4019801f004e00c4149829913fe05b40e5845312962a428ffc51d080a45d63f286bc9c370e2c56484cf0a0e386c4d191751485386e70d8acb07161fcc56385690ac216dc56085710c223afc55f865d144219241c990029c372b2c1c58ac90fe62b1c2b485610b6e147470d8ac52072298430d829b1d7e28841c982e7130201ec74491ef8766290a8f2d1fb1521386e1c587f30ad215842db8e1b1d7e186a8bac4670066007c0138031193a126c53c8c8102d93afe1db809d05363a2270dc6b107161fcc36c438b9c3628845658acd0f320e2c5628ac90fee10c4381879514c22594262956087172b2c5668799158200cc00f802700622b243fb875f07761e3c4b289672252246c7c587a514c227fc8ba82930716143c233856f138a2a44244816c9c372b2c566830123ca2b1c70d8ac90ebe48bc3cc8f8b0f4a534453089ff0dde3afa8f2c7130fed47862b78a90a3af1e7425a9130a37f1b641c186bb070d4386216875f21c146ae56b91a99592148457d519b859e1aba8bdc3c90eee1d6a4a9cb0312a62a728b3c7771b021ffa8aec71b2025456657a8aa0a2a34434a3e87930ec629ea89ec4d30ce12a9e25d84b5154d345e68b8a388cb3054c32c512fa2fe45aa896c9710f29449600f8031235143f628c801f0a3600c487e8600a23b109c08f9730a23315c401887a90f86073c533510d829643d63ba8658a1e71dd46c046598a32146c32c8600991f323c4ed50f1950e0ad457d4f37a1e23cdc58950f18dee1be458250ef899a05bcbb750eb88ce0d52874c64d0cf943863c989652252567286fc6431149437616a8dc8a1a713ec4f750bb8dc613ec2398a9ca1730ba4b6950b58eca413a859cb11150a11dc55b4c2f985e28ca84dcaff150211dc5585093a1261b8c57d90d51501424e54290d5161d421651d90d514a513ee019801f004e00c427d86e313cd372628e85191b91390628e851b079239026adcf2d1ab541d60b58daaa0e70d7c1b68f06a0ab1474179504f884e5092824c5710062074414681ce9fcb147428d878d0eb6183c3bf4fd18ae215a412886709f6710cc3c94f97886610ac55c4f918ed61d7c5434f8b8df250c27c0c2ef2b2d3dde17590aa9eeb2c54acf8afe880f101ca8b4f6d8d3a3fea7b4c42d09e2231c4b487930ebe1d8457f4f3f8fd21fea6d4ca571b52294279cc51d0a32) (q (ReplayFast.packedGroup 6 0x1c4c210884915d628bc3248391248e294c53883b91545212615981d3071e1e5461289650ba224c492387c10e721e6caf68e85127641448d68849149a285417486b4909302dc1aa929304023a7a1d6cf91071e007c0138ad714f610b43c98967112a29541d686cb0e56291405b9293277a0a5405143ad8d3a2b420a9c381029a02140e3816d0eee0eb40a98848924709e4a0b4849871e38cc3dcc4a12985117654985211539054e3c4851d0a361df40a990ad0eb637e43cb863f08ba10b45c1445d82a637e431f877d15d62a8c57d84b50ece1f044bf90cb0a7e26c422e84a114a514fe7cb8a48875b1ddc1c081c70fde15c42b08663075a2bac4f5830f154646a457d827f0c9a12d456b8767155e05444bf89b121963e5c27643ad838e1fbc3bb8381085a1d7c3c9897121960eb466680850f12147428d90ad0eb61e5c29f43ad885a15c42b08663029a05443c08b7707591e064eb852113bd1dde3c487b882a305446fc453f8a7e2a644d389db096a2d5a29fc75f085a1e544b3891b0f8219344e68991096a0a049f44381829a071c3f7816d0f122c54576842d0f2a25b44b3897111c2225486583810eee1e0455284b509da09b413f828113de26cc29f8a890f731f84720453f871e55fc61282b3023e5d74519830914ae14fc05b859f25251e0621687ef071e1e2428e851b0f5a42b4720875d0ef22a2456c8c250ee23c0c08f89ef13660a5450b8a330722295c1dc8a728eef1fbc2338777154a1354491477788d2352486e8a888703053404287ef162a2bb4216879512e2432c4b3889512ca1e2428e851b15fe148456c8381151213ae3be96ea870310b43f7838f14ae0e04abf8c25056a047c51984eb09da12dc25a8a7307722a92275c26d0502285c4d94381878224c421680270ad2119c273847508d227bc55287ad077211845398a1101aa0e4451986c516120bac64382cd13660d9414a8ef4838f02140a681c7157643cc4958d58838f2ab40a68ab90f0205b43da875f038e2ac4290943b1556259c4b78971112a246c8578381151e1ee43be87771482119c68f884908ba054c14589a1197227f47cb9433190a0c1450f438195621484555851d0a361eb485684d50efa29dc50184ea838f2ab43af87b50f12147428d878f12ce225448d83810f5a42b426a8e410ef229dc5558427172a273c0e38a0388ce117a0e3c38f2afe0acc520848f206105b604285710ac2147428d816d155a2ae40e3892b15761d7c3c78967112a246c1c090ad0ef22aac32e86490e5a400a1c0cabb0ebe2a3c1c0877721ba35223bbc79d208e2abc555863f0c9a37e40a989ce870329dc547851d0a32356c616957f15560acc95f41c782da2ab40a68ab9010a147428d8ab10a421d8455590f3157650ec4b3896f123642bc0e3877d14c242b45478a41076a280c2338d1f144e0a2c0a98381134227f450f807f1f2e50ca0e3caad010a148455590f3287625bc4908967112a2aec3c487b9038e135452083b50eed298604290f315762ae43b08aad0a3a146c3be90ad151e29041da884914072abc7f9864d0942273a424c03108ce347c5138153016e23e4b10861a838f02148798abb155a15c42b48a770f721eb426a84eb08ce11ec90a89cf038e27f433682770c2226823dcca771ab613ae34e957e87731eb48fd956917ba34620b6c14d0a3a146c0b6826d0fde21245758aed085a1d7c275871f15ca1e4c2908971159e432c7958a99215a1df453e84772c9632c45128a6507720bbcb1144eb95d61fbc576875f085a02143c487b90f262b3c4b38971112a432c7958a990f5a13547208a7d08ee5604a0d84eb1962323c4d384b914ca280c06981c72ae92126424816d04fe27ac136872d13ff1cac94980b714a521260b6828104f209fc04287ef04da1e2428e851b085a1e544b688791092264c4ff84db0fc21d6c3be87790e5a1cac0339293020e01ec019801f0c364dcc04e82e505be0c547ea89bd016e3a1a500c16f0c3527fe2b89324932758843088992909310b43ca89712196259c48d8965126205b413c87ef10921afc4ff877b0c2e58845088a01141227e423b84eb208e0fec39c86b493ff02143c489358a3a146cb754849829a1fbc0b68279075b3894713416d810a05340b68aeb085a0eb43dc8acf0ec61e4c4b890cb109124ae3b98d80909313bc2788467096a47ec54c47b995d610b428e851b21e61de457690ad0ebe2a643c990e31e550eb6575842d010a2b942908761159e43cc7b4879307f612dc4b28a6512621c0c8558ae682db1fbc0b68429085a3e5c2108a2f162a26c4543830f15461e7423684ef118a246c8238ad7291a0b2c529430f8f12147428d87ad215a39043be91aa82db1fbc0b684ef207613c423384b7096a0c3c53989f714ba11e43d68461138d0c3e0a6816d09de13c425a830f0f2a25bc49084b3010a1e241d687778cfe14e47d78e550e673a0c4548d8e861f119c6c8416d829a231c49a896910ee1e540b6814d15f6147428c8733160e1b1481c8a2f0e5a1cac538830f218614e47b64733a9da28bc1dc872b00ce43ec7bb8a7082db1fbc46389690f2a2c54464892110ee1afc583816d062232643658a2e862314e43958fc682db1b2c51782e900560c544d88539052a1a0432689ea829b2b040a68aa906221ddc564842d0e661fbc56587b91092) (ReplayFast.packedGroup 6 0x11de0a98169125606dc2b085690b6e1c6c6f844658ee6147428c8f3321a9118628c851b0c0243d43e689cf07af11bc80943d58a3a14640138e610d5d0eb60b4892b036e054c58787730a3a14643f88ab9072e28bc8cd8a52838f034c885416982d2054c0a685710ac214642b480310b6e20040e38b11162a2bb42d28765084e51f44b3889507aa119c28383d7023e295c24d848713de198c1d681cf191a024487743d5899e404c6e283d1003e00c41d98cef061e0e060aa82d10c390c3e1d98cef003e009c1c041c782a6200426785690ac216dc0b4801f004e071c575842728fa259c44a8461148e0ecc67789a707aa11ec4ed8e7f061d0f563b583d10d260f5c12083d5177a02dc7624461a8fa259c44a84270ed60f4423383d707aa126c52343d5823e0b4464741c782d21dac0a988010ad215842db83d108c22c3c213879512ce225448d81c708ce141428383d507ae0acc08f84650936279c1688de688cb158428e801f13aa4a4c3bc80bf15aa12246168aa0838f054c2308b0f02d2109c3ca896f215e20040e38a51029a14e40a984cf076633bc4d79433141a0a4c28783af23fd11860a985690ac216dc0b4814d0b4a1184232901308e23642232c5a5100215c42b08a530936198c4f5864d204911860a685a502a620042b485610b6e007c0e385050a0e118424384891e1511860b4876b02a60534a3e8967112a109c2d281c708ce0f5c08f83d50566246c400846109360b442328a9313ae19349234465884e1dc461689cc88c314744ea8779148a30b451f43ad823e0f4416889a513ae3c0c4c842d18ae216820e3c1531002133c2b485610b6e05a400f8027202611ec2388dc5076633bc0e383811399071e28e851b215a1de430e416982a605342b0856902d2071c26785b70eee2a147c88a7d150e16943c7896712de246c49082d11476007c01383b319de267416a89c907030a64187c0b7075e028c08442d58c9a09f434042d19476126c24389c914ea19343c34247880a10dcb3441c782a620020b6c75f085a33dc3c9416982a61e2428e8b11162a2a24720816915761f7c216816d08ce071c81c905514e628cc1ca8cb121c61e420b6c16d038f1dec28e89d505a21b620b6c7891c821f7c55d87ad154a2c4428e90390d7a41545398405072a4e9c1de8d491fe505a621a816908ce4e9c52b416982a62c440a68561003e15a457685b70b4a404c2828507092a125c78541538fe6071c1c0815308ee11b40b48a87061e2a8a0b4c14d0702071c0a9847708da11e41d6816d09ce138423387ef0e260b547968a3b14061eb44a58461077225940d989f914b624c442b839102d230bc3628a8305d6091c16686cb2135091e04c824685ab02143c4851d0a360b54275846485ab1e2428c8e410f5a1d4416a8a3e88cb1d7c0a68e1108ba1194324871c88cb29141dc8a630722288c1659032875b1e2428e851b139227343d690ad1c821df43c041538702071c3f7871302a63e441d684d5085a14fc4ed8a7d08ca5d9c4218571112a29541eb869d023e2b942d0c779170d1196216947d0bb6259c44a84648a7f071c0a6838102a60eb426a842d0ae215843f786631f221c4c288879512ca259c4b789311236248429f89c904fe19349f48c010d021f041fd8a5b0b421ce43cd91410d6a49fc814453f829a071c1c08153075a1354216879512ce22542b885610fde198c7c88a5507ae047c29f864d0c92275c5c387790d3a277a29fc79512ce246c7c887130a221f043cd95ed127622942d0872b204913563898aeb13d62a1c13f842109aa2ddc2768a0f096e2f7453844d58842231c887877108cb18ec52a43ad8702054c7c881c702da0e3c3c4851d0a360eb44248aeb150e108429f8aa30f5a42b426a877915f6119440888c7221e2812232c4d50f5a071c25c8464902313b413c846588ca283a29fc421096a1e744088afb13fe14fc557869d0c7e294c52a80b71126225445588c5226232cc276453f884225f44bf910f21962954276853f05660ad413689b12eba28ba4ffc421023e052c54d89b1112a231429f4811896a021428e85190a361de43ad87510566295444a8811118a25fc29f8aaf136218fc0a5860090930e040a98f91038e10b43c983ad0702054c7c88085038e1e2428e85190a36259c4b888951236432c4248779215a1d6c3cb87510f820acc31f8a550c0229f453a814b096a14fc4ce484992ce071c1d685c70702054c7c8816d13fe284450b8a810c7e25c4865896511561edc34e9085016e212453a84b522624fa429f81b304da44fc4ce48498f5a123c1dc846114b621244fc4a1792ce22542168a5507ae012c50b89032509285e4b388951409284644a8ae514fa281634e8a5493ff246c44a8f910e261f0455787970c76295453a9085091e0ee42308a5b13f229f4424c279180118ee9d8908b2bd90eb61c081531f2205340e387ef02da147428d83ad0a4221243bf8e11235232ac85686490f2a18ec22e484982da071c1c08153075a21244be910f12d2280ca0d947d13620a541c789fe940728145434849829a02140e3838102a605b41d68a030a4215842b887ef0cba3e443c4851d0a361f043cb875b10921aa47f44a038c9217445758c2514f9212635f8f910d961cac4248a7d143619241c88aaf1476296c1dc8a74909315842b887ef0cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c39680671d124ef4aa1875b0f8618040d0821102aa02fc65f86d70d621ba41eb85391e36409c628900087af395466f8e6d1ce2130470e41c78b42071c03d83d708ba052c3ba81530a3a146400f851b004e00c43ad87970f5211dc8b587c30c02047c4af90a7034a398498890a9206613145538a53287625944b79129215e1f6457784971369131655c8a8f14ee3504612447788ba052c3ba851d0a36071c3ad851908ee1f0c30041c782a615cc2b48085075a1c340db838f081a054c2b88569038e19c21ebc45d02961dd428e85190a36131487a860113be1f343e1853f0b42440423283cb010a06dc5408a9d15ee1c6c1eb45a18f161d24623453f8296117428c87750a3613143008ae502a62bec3e1863f21ea277c0a6851d06222ac43ff842d04fe02143ca875b12de4f8c33d431182a6052c2b985690fea1b6c1d683b7062113160a9814b0ae6158400f85690062131429f87f50db60eb41db843b0e1a370c90f850f19e20a640aa8cbf017e4ef229fc14d098a047c0a98afb156210b43ca896f12e242bc865853f13562bec558842d160612ec57287ff092e0a0438f872d0a7201fc2788067204e2f4478d453f83421ffc275c72d1d11131608f8afb00f611dc558842d15ca1e544b790af092e06944d544978502062223bc02712be052c00f80310fea1b6c1d6809d065a0edc6e1957d243e055416ac2990a1d052e0a9845d0ae215a4668814a82a32c5c5818a8b2d6a28d20a5c1530ff60b540a881530ff60b542b88569098a052a16ac5710ad211e20a5c1530ff61fdc1dd871f00ce3e0421d86c5010a052c22e85710ac2007c0188e892526143c03d84eb017e32740aa8b870e861d7430d88a902f2058416a853f08ee2c544d889eb150e255c13e8aea88ef1e3c4b2896f126244a4857849708ed14fe538899b14b632044e344eb80f61fdc36280850a32146c11180b7043a18043a1875d0c3622a40bc816105aa294c3c7896512de24c489490af08ee125c53987a513ed11de57789b508ee284a24bc8b116121e94504431180ce4424386428d891202fa0a8c01f004e028cb588e888297125c233815308ba15c400f80270ad21fdc3fd808507763a240a8814b014610ec1468670829710f4677814b09922d7482485ef045105460a984970fee1fec1dd8e8908ce11742b885610066007c331831109d6054404e8cef05be13241a68e8089d715c43fb87fb0776007c0138569014610ec28784c5899a19c2188c1530fee1fec1dd849708ce053400f8027162a2bfc58c8aed13de1d843c78965225215bc55284c923be143c4d9843b04fa028c1888e46892f054c2b885690ff611e6149867088bb13ac0a6815315b611e422e872d1c6e46ac00f8027092e1cac0339293020e43846ac8e11287625944b3912912361e9471384cd098a119c8ef90ed0a1d131629089c5148a02dc3c04497a356053422e8e370ebe2b4424b859f1c2219243c7961712dd125e0a9845d2356053471b875f08f22b6c24b872d0f1e019c4b29129098a1e643628af31f160e1c53444c582a611748d5814d1c6e1d7c3c7896522522b6c3cc84790dae1c0c53484c50fb1117623c84eb0e5a1172275c15309a715c42b48671051e187222ed1ab029a11e43fa8d59085a38443da815315b615c42b4861d0ce213ac13f87812826134c8a8860708b913ae11884bb085a14fc2758fae8a7f1f743ea898689d71c4c374893b20a64e8477a872b00cd13563c68616892f13ac8d5814d09aa2b443b186ef08f2054c56d87f5092e3562275d1ab09aa2b443b1922f02a6053456d8cf91c6d1356377847902a62b6c8d5814d0a42135471b87992876259449891290fae50c41fd8a63059a1c0c56944d5829a11e40a98adb235613543fa8d5889ab1d843778497885a12ecba6447982a62b6c8d5814d0ae615a40b484791ab210b425d83ad0dde1c3424b85212b3e259489487d70f42117457a8a44892f12ec568896b12ca44a44a98af5149511e60b481530ad215842db8573075a1c341d4921f19e218721d6c6db20aa1b420b4c7f702a705a40a983ad0ac215a42db847910023afc30e4477886650ca16acafb13562b94503843304ee320a0b4c789075a054c23b851d0a3611e40b486d120aa1f7c3ad875d1002133c2b485610b6e3afc0a68da9092e135457b8afb13562b947d985a512de248416a89df09360c3a26ac49702d2054c1d68da90f1211dc28e851b08f21b4482a87df0eb61df440084cf0ad215842db869d0dc6424c542846708f60c3c4f3449782d2054c1d68da90f1211dc28e851b08f21b4482a87df0eb61df43ae8801099e15a42b085b71d7e2c5457f89b315121a7482790d5024e119c18789ee88f305a40a986da88c322a436d43ad875a05a40a98789029a158428e851b0ad216dc230847721e645ac7078e110b4a404c23491fb08b911de0a981690a3a10348ba86d088c30eb43c487a308ca05a40a9814d0a3a2a04542852114f643cc0db83950da240e452d43ad8f121e8c2328461075a1fc453b44658a3a146c8bd44618fe22ae21d6c169029a0eb487987f11ab10eb60a6815302d215842b483cb0e961fc4a3e85b7155a2a3c55b8d591562259c2d28461112a047c34e94f282d3054c0b48477075a1fc455b43ad82d224ac1e5815308ee2a843c487a31c822a141d6846908c9) (q (ReplayFast.packedGroup 6 0x3f4433882930ffe02148b59313202617641e18f6303be3e8220bc571017a15a433543f18b8a15c405e8569240600b21c5c38b005a15541ebc72d27790e2e05e85710ad20c4623c87fe835f0ef4980831082d33ca47f981e71e9902f63f780bd0f121e8c232802d0ac200cc00f816901421b3417081af07160e3c03393bd020e490405f826d03fe0a541458da311363314407831122b90e2e0d7801f017a1e243d18465006600b40b486cd05c202842b0838b00ce3fcc9de8107248202fc0ff8da311360c421c5c0a10ac20edc8fd88990623350451f41af805a05a405080bd0f12147428d81af071e06dc8b541af8ac2007c03393bd020e085c05f416982d2119c05e87890f461194ad984c11d0e42120b4c1690eea1d7405e851d0fde1e243d184652b661304369903923f63a1c01685370fe231f41de83112432294c7ec85d1209e28ea0b4c0bd0a3a1fbc3c487a308ca56cc26086d3207236040db87f1243102f63f780bc82a7129ca6140bd8f121e8c0a980bd016e05349de838f076206dc8f68d6706a502f60a987f10f121e8c232802d02d21d743ba87730f92007c018815d0aaa06bc1c48e8901b60e3c1d883a317c602f44de89c72efa27aa1c4c561020e0e3c8fd8899063229dc547846f139d0c6618c89c908d629d218cc47508d227320d7c01f0062057429b8571035e184c14781cb12960c4418c8a8715be2bac55c890113d50c664b5896512e20e2486583190716272453b89f908d62de21c5c5710062072c1c589fd155a43944e7431993f6181454a431194f62b5c549838b155506be30c829c82d31e243d18465005a14dc3da85710ac2007c0188d810fa206dc32f85c70c2a05542aa8c090a4a235c3f289e10dd21c6c38b8e0c82a71fc43c487a308ca00b428e851b22d61f2c25381b7071e019c1c7840d0816100423385610a3a14642aa810324861abc19b838302a61c6c18790751431054e5878a8521aa053e6bc8af6829b1554016414b8ae215a43f0866a805b158400f8027029605a4396802d0d961cac0a690dd029e028c0a994131e15053e0a581690e5a00b40a690dd0ee61cac2b0801f277a02fca0986590c3905360b4814b0e5a00b43b9872b0d96053c019801f05b206bc0a993bd016e05320a9c16902961b2c6c7414d835e05a40a5872d005a14743b9872b010a054c0a6851b2a861d6c3e190fd09a506be0b4814b0e5a00b428e87730d96053c019801f05b21cac033871f0d7e1ed404287130d26054c2b8851b004e15a401892931d120c4405b80a3264e0e1c84c90a5035e10543ad87c30cd6184485385d90dda071c4a289e1112223d41c08319170a3e0a18cc12b06310e069189012863316b4a8d827f117240a20d7c16902961cb4365801f004e1cac74480a3010a15c42b4917f26e500b62b08569240a054c0a5802d07020f5c2b0801f004e4a4c74480a3035e0c642648cef051b121c146431982a61fea0d7c153029600b41c08e8907ae007c01380a3035e429c94980670ae2158428e851900660c641f880bf05b21abc3bc865d045241243fd43f182a6052c1c080b70ff600c487785b88703007c01887fb05360a641c04319805a052c0a98319230a4a4c05b834908a612aa18cc067005a0f5c0b480850296147428c8033003e009c16c84af09521afc38f86af2d160e1c14c84f90ef20bfcb078e88805b0f5c0a5869302a605342b0801f005a009c01883d121ba37241f88b7d2a86028c6c790a702fa4a4c9b780bf16e2074c6fe83191aa10fc60a58dc921ba1dec0b4808502a6009c3fd8b5d090a10d4677850f243a368c9de43d782d21b2c0a5416982a605a43fb4247872e29020b4c1690ae612940a58773098a56cc36c841707ae054c01385690a7e1c3412383f12c76125a29fc5610ad2481403382fb20160e0a262c4a50a32587a260c51d0a325052252c4a50296054c28e8519282a1fda252c41702d2054c19684978ffe15842b485b700ce4ef46d18106882f0e3c0db81690296054c28e851b094a130424b877b1b9250fc36c82b30eb61e5c20b83bd206e1bbc5298431225a21ec52c84312da60feca0644178296130424b838f0a3a054c2528dc905661b640a68573003e009c2b4803107521c3435e841705ca008405190d9161a2c5c53889b10dee01fc73844c182a6052c25281691429129628e8519076e1fe43b983270d5d125e0b481530a3200cc00f830105b2587c3fb416982a605a43ff430f87260e5c52f4169829614740b487730a321abc167943f21ba0f5c0a985730ac215a41d985b700ce0c3cb34870d1b8646fa187c3b30a3a146c206840508221d6c677850f061e1f0c87e861c87af054c1eb87f688a7126c28e85190d5e1d743bc8453003e00c40ae85710ac2199458a89eb150e2b5c097864f1ebd114e243849b08a629ec5448a75139225ac327898a88a7126c00f803102ba15c42b08665090e073c2338519184a51f4213896512ce22ac44a891b08ee1dc44d2809115262b6487784531ba111de4e689d713de174455743d782a60f5c3ff445d8a3a146c207841b22d50c4603385612526041c9218349065a0c421ebc5610ad214142db921e86231294ad941c79ede3cec0ef8fb88297052c3958569029615842db414b88ba054c0a685610a3a146400f851b0062052c3da8775038e0c443ff8713010a) (ReplayFast.packedGroup 6 0x25a40a586111592268c1eac4330f290c4614383d7158e0b540b4845c85ab15842b485b685a300b428c84170e2a408a143c441005a14642b08569240a40646eb83d70b8e15c428e851b23da0b447df87e10ce21fdc3ff82310f6a45ac3e184df201a406c0f9867712220a1a168c02d0a32375c1eb82d1053606841f8880085a300b428c8dd70ad215c4168847321e60c42168c02d0a32375c1eb80271b1e03dc90e833505aa0f541f882d088ef2c3c2d28aea88e70f5c2b085690b6e0eb422ed1ed0fc21fda1d6c02d0a325cb46ee42d5805a15842b485b707ae15c428c83ad0da2468416a91b50fca19c4266829320b2411216ac01f0062103c209845d21e60fc498882d50ffd11063ba877923420eb21eac5f707a9105e3ef919c85a30b4414c880087e3146428d87750c021f0c8f643d78a3200b46ed414f85be053c7f0427d958e00b42b985190ad21e2c3c49471158a2b343788dec82d300b428c8ddd20b21c6c333402d805a105a05ec39114dd027e13e8281139d024e01f8092805b02f404f802d08821fec04f872d0b6a019c38f86cf07e215541eb80b703fe085c4a58169070e48647f9444188821cb401683f1017a00b404f87fb08e60a3c30c44738ae215a433686130539110604f80bd005a1fec3c485b50d86183c39683f10c2a019c38f86cf010a00cc013838705fe11cc22085f71269110604f80bd0ff60a7426d85710ac2198c3c48df908823a0c20e44738ae215a4145866c882f02f404f8800878728b485c8b0482d3027c05e8d49147d059656b86491629027e04f8165005a1fcc2b885692405059605e816502d20ad46d44169813e00b40b29549053205a41d980b7036b15842b492051ac905a63bc851d0066007c4ea86cd05b1059604f802d0c2a02f40b487f70ac2147400f851b0ad200c40b2877905a242b40aa9125036a4e9c74080bf240a155444c838f277906d628e83e513a9059604f802d0c2a183c05e81690fee15c401884a509f60f0c13682930a0e072c4a584170dc62b745508a0d02ca1e7423981b4882f13ec5728af715f62a7485d8244878702f46d483b309890ad61d9849b298505a605e8b15013e00b4307857102d215a43f9866a82d300b404f80bd0ae2158428e87f70f12133c30a89b308661e540b4866305320ad424d838b0fc244020b4c0bd013e00b430a89b30c1e2b84576896f215e05a454495491bf227bc08f827d1dd505a605e802d013e183c5708615136605943fb84cf0f122bb40b489ef05320ad4254849b0bee0e2c49a42b5817a295a0b4c43304fa2e62094c2b52169027e20b80bd078611bc24b809f15b22b5c4eb875f0f1e259c48d8787152612148fd409f882e11e404f80bd0ae2158432e84ab099e05a41e1846f092e3d7c28e851b0baa04a44f789eb13ce25ac4b386e31236277c3bd90ad21ae119c23b4129825226c44d7896b1366259c48d851d0a361da437189ab0f0e1dec856899e892f0f0c20b809f095602f423c84eb098a119c26781690ae2158432e8569006209b4149880f0396252c24b853f1e9a481438d8f628a7f26944c8812d139113ae1e18417099e027c2558169017a15c42b0865d09be13ac2838f53134a211464744eb813e13161f8802c8787027c016829907e105a600f803102d20f0a255c02d013e0a6c1f844a989362762252c9af0dc626aa24bcad913ae11cc54943f18ac215a490283f0813f11e420b85610ad20edc1d483b3013e1414902838f005a158424b85551131125e8fd80bd071e351c24b8dc90566294c5228d171429125e05e8a5723f63a0430c801f00660b746a1873b15421b8c54e409f876600cc1db838f005a105c05e8561003e10f404f850523f6309c44c8d47004206541f6936f05b911e63f9841688df11bc56c89ef0c962bb2237d7671afa275a1e1c01f0062056c1e188fa882f00b42b8856908f202f420b87f707760fc2146c561003e0a3220bc0bd0b6a1fda1e1c01f006246020b4c29902ad02f605e854f00590536559846b153d02f605e83c30ffe05a405e85710ad20534275828b0ce10f0e20b87f50785105e0b48299005a02841db8e88878705a414c83c3071e11ba1e1c169053200b41f8850909fa0ecc1d480bd036e05a414c802d0786105c07696310ae600cc2b4870d0a6e15c400f80270ce219ac30695ab0c26183c13582ff1ed63b1c36082dd092e3bfc7a18fed1f52498c72644979fd61c5452844178a1213f42b480bd07520ecc0b4849f053200b42b88033003e009c018917f0ce219acad581790c260bfc30786c105ba26e4abe810102b629fc11243c385661304abe8e8682d302f42b88569006205a41e187ff082e125c6d383b30a0a4c9c4e1911914ce1f248bf91ec892f05a4237c3f10059105e05e83c30ffe05a420581b707160e3c90f43f18aaa3a221e1c169029a13aa13dc9db134e09ec556438b880206dc1c7850e82d302f42b885690ce20f0c05e801f071603c41f88417005a184c307803102ae1e3406c826d0a6e1ed428e851b04620a4c3ff8fd10e26021436786c90d8638f48b593130bb205a42378049109a174461e944288df5704229c5ab23d223c20b4d5c508a605a47728d5719ae3d9a229c5ab11e223440249481113e1db409489b10e3a269a1e1c0bd003e0fc420b802d0c26183c01881570f1a15c428e851b0ad2))) (q (ReplayFast.packedGroup 6 0xb44122828f04f6027c13f8990848b28bc5198a1d137a2894122899685a32aec55c8a8f139e26841228aac851f10a41478afb15d62c544f58aa30d36193425a88cb0f0d0a3e21482b304fa25c486584ed09de0ff425a8309154a267c79c8c8284fb3dd479c879284a71ac40da82b3012204a4377827c82a300a435881b50566024436785b50e2600b428c83bb0fe61c7c0a88253050e3fec37c827d837210e4478425389be00b428c827d204206e447888f5244a44dc9c5839f07420c24129427d89be1be424c839e82a3119c52c849502a1094e01685191da239ac06b8cfc837300a429b802d0a3243dc80e40919b5202442438800812336a412986d3076200a405085730ae215842b4803110020ad41d28507039e1c2c331920508ce00b428c81072ec22c3c4f38a85223a02420dac467036a36a40dc8253892a20020dcd093162a435454441b58e5a09f4019802700521b3c35882d105fe00b428c801f0ad20b7416f83dd069212541f3848d0e3e0a3c0dc86f919fa03540da87891b5a28d41c88abc836b0214014825303690b4601486cf0066007c1ab827d05ba0b7c24a83e7091a0b540dcc0290e2614dc145858d03725392145c0290b6a021401685730ae214646f091ed0fc21eca0dcc71311ea25340dc870084fb00b428c8fe0831f00b428e85190a36364c7ee8d9522d5059644e868529721a7a0a5c51d0a32007c3a594870d5d04be2448800805300a41884129805a1464395901880530594097826d0252167c014872d021100a60a5812900520b520a5c1290e5a04b2014c1290b1a04bc0428713005a147428c85110a360f5c0148d772a3619dc9698ead11e24034472916b15da191c4ed820b1f2500a609480850ae615c428e85692376052c0c7827d0c220fc4880822305161ecc014867082cb04bc168802d02ca146480d802d0a3204a43958ac10cee40620b2c5710ad245fc094808502ca052c0c786710c220a2a1dbc67716d50cae1c88ab885a315c42b4802d0a3204a4395871f0e5a01ec3898dd520323fe480e853d11ba238c48d896f0656035c7898365075a50ec1688a7128125d221d6cbcf0dcd0b46349943b05a2596a195c02d0a3204a438f901d0e5640642c6872d1ff215c42b4917f025e1c4c2b080271d960cac7f0921d1cc23d5c8de96fb22d2406c3da935b0c22052a195c58d0a220acc9c58043103e45a44c794631e7219dc3cd878f0f8243ac52942d18e0629c2145c1290fe61fbc334861d13ea264c4d382791341063e2b0818f26b504be0948085025e0a2c2b8856922fe54f4399428b86220b442b88569005a04bc0948519004e0a2c396871f02064a0c12c83570656399480e91890b1a4894757432b805a1464765428b825e0c44094828b05ab1c7c147c02d0a324072145c0f102521bbc06c85710ad245fc042871305aa0a6c14587f30fde19a4147858d005a15c428c85691d5e450c6bb91a7201a085c14e861108dd0a3e016851919f90a2e16a802d0dde036407885710ad245fc09480850e26158428c801f006219c4269828f05260a2cb1080bf0f6a0fc40aa86e9197e437449d86d712161ac467e891686230b44187c02d0a32406216ac5710ad2534a168c72b02510a6e00f80311c86086413e428d805a146438f8f98850f00b428c871f1ffd09f62b885610cc60fc42e24165825202142b88561029619a40b2865d031f1f0c3e491ec82cb473c09480850ae615c428e801f004e440430883f10f66028cb1084c90655052e09480850a3a185c0a59100825f00b428c8fbe825b00b428c8ff8817b0c3c05e8ab6825300b414385710ac213542b485b7025e04b432e8519004e185c30e88010fee05c421e829b00421fa433487e1083a04a46bb81b108de059406a8101040a087405b94211a8e40320b2c51d20724842094c287025215842b485b709aa04bc09685710cba05943fb86170fc247b43ae87e90c3a05c4400843d083a0b943f286690042147404e8759031d0596016851908ee2bac0b2901e831f15a401380d5013a0a6c21e802d0a321e3c4b3891b031e14144ee828d19fa298c5328a5d14e630b452d418f80f6143c1c783b321b62852097c129050e00b428c83ad17fa4162096c287025a47b43b986170c3a05c484085710ad21ffc338843d099a27c2096c51b0a3a45ac3a287a3050e146400f80270c2e18743ff81710b7210f414d802119e2133428783b7076631c4b1a4129850e15842b48abf158e09f40948ac90ec616dc0b491ed025a36043d48acd0d1e2a42096cac1025209f456382d502d247b41438abf005a15c42b085191596197432482d1203d04a6564875d0f1e259c47e896d12521d7413e8287157e00b4096811f0bba1cfc094818f159504a608f8ac90e8a1d743a5802d0a3a007c28d80310ee645ac2328ac302ba29e434f8129056628848198a42825b0b54563827d050e2afc0168519025e1dcc0968f590e361b6c52183b11e8d04be4b388fd050e2afc0168acb025e063e0c78ac0825b1d143a5851d0a361f248b58465025904be1438abf0ae2158432e831108ce105c096ca79025e04b44e989a3206a290a20bcacb158e1dec20b4311805a0a1c56589670eba2afc2eb864915810a1e1438ac706221dd43bc8acb082f1b8c5614311850e0f5c56382d502d247b418887a9152243cc566856f130e) (q (ReplayFast.packedGroup 6 0xa42b885610a3a14640138b0f14a24374542842728fa259c44a809109821abc588877915aa027c1208c250ee226bc08f89e72c8a0a542548800813f2c445428467216611ec1d9903113cd02463588031004e2c3c52890dd012228b41748a8528fa25b443c8965225224c434982b30d5243541e1809f0f6a1bb44a2889101422adc05e846922b1028635884df0fe20e7c5898f371f161ce4359409f950a147428d8b1108e22a8485687f681231b340144027806200a436680310d6200b42b985610a3215a40488027013e15842b482531255027e384827a804f00c4048802707520e8c0a5892b0ffd009e1c780310122130415987730d6200b42b985190ad21c2c01390dd07660d0c1a280a1013e286c50f8a1928fa435437a82eb12ca11a423a8ed112624cfc15486b2814315cc35885690e1600b428c8ab9150e29c437a81b5202237ac8f684690f522a8a04fc2e92da621cc43d893112e251f41d58a5b0e6a1bd435940278066009c35882ff0062024426082b314a628540a58a39077a10c4174892b0dea305c27e850914b206d4439841d02c21cf2048c091071e027c2cf880107520ecc5298a15147210c41748950813f02443c286b1005a15cc28c8033004e15a40b487f710021e2428283a907661c2c17f8a5314ae285451c908d2b0610c417486f523f605844b28de9147e12f486240918d6200b42b985190ad2309c9d2976080631ac4048809f01421c4c36987131b520ec41a687131b520ec4014802d0ae61464013856900620b2c09481692ec251c438490f90fbe1b848f68fe50efe200430a83af052605ea094cda9076200b42b88519003e00c43fb8801099e0ad467783af02aa03cc14981cb1bca434a050c02d025a2c3c57b87610d0a028434f890d2e25028609686b10da604b404f8da901220acc094838f06aa02dc4f38b11005214dc01685710ac2146418080a110022ba433184df0c9a403c734886b074104a604f812d162236a404886b1005a15c42b0851902521b4c7f990330f7e198c7fe412d813e0244014802d0a3216d436781290e3e0544096816502da09f40dc8ff884fb1efc13e41b9805a146451983091cd60a34733416d82ca04b428c802902a200b438f81290d9e021404f8091051606e4478922527160a1c14d816d01b20a3c8118de319ae3c5a14dc2b3005a14641aa8e1306122852143c02d0a3236b47fe829b1d71059601485b502a204b4136871f02521b3c04f809102ca09f43df87bd051606e416888f1059a0a1a145c02d005216d404285710ac2147428c8de1203e578432e82990bde44043fd87ad05150b4604880290b6a027c3678165025200b438f8151025a09f43de87bf0a3209b40dc88f1244a0a3c1668e6b23123b42166d143005a53c4342869f125e243449089670f1e19f4575428f805a1c7c0dc88f5129a44dc4778091005216d40948151025a09f43df85190d9e027c0b680d92046378c4698f1684fb00a429b802d0a3237047f99013202239740dc96ef11ea23bc7619137129a03644698f0c825b146401485b502a200b438f81290d9e027c0488109025a05b413e828f056605943df900c82cb00b458a8aff14661d840b2428f825600b428c828f1fba3f8c9698fa4851f04240168519201a00b428c87bf14ae28cc05b830913de07cc722427d805214dc01685192046403c80f8fc309ce0a3c9ec416d805a15c42b08033003e19742f886630bde02dc5298a4b142a0b743b083ab0d0a0fd44b696c7228d05462aa8028813f054404f81298d621cb40b68a50813f0244358802d0ae614642b48129013e4044092c71f2749027e613812902a21ed404886b1005214dc092809f050e04ac229409f805200b45878af714a21a143b0878f12ca25b44988929128e0b3434f8a2d05d60acc0508cbf14de40cc1d28af5013d049601685730a3215a46f090210e3e1c243ef87f123f611940928ab6825305443da827d02520a36014853705e109f60a880910d622c3c57b8a510d0a1b4c3b0802d197e2a14a3e896d12522d9c34f427ba40a5d820b6c3b10da505463588713005a14643698c2702a25d841d883a714a6292c51c943b2cca26a20a8c7130d6215cc2b493a4813f0c646b140918ac2147428d85690122027c0a8816d036a45ac129d20502d106d601685730a3215a4a388dec82db027c2b0851d0a32146c2b4871702da1414b3b916b240a35d20b6c02d0a3a146428d8dad1b5645aa0a8c02d0f9a119c2b88031161e294425184a709222a144f381cf1ba6309204fc5710a3a146c2b48085225d02463588029036a0acc04886cf02a2027c396828702da09ec129872d00521b3c159842d04fa25944989129051a28a45198a19059a0b941fd8705283a28d2146c713128e5804373427b8d6206d41598091013e1cb4143815100521b3c233857100622bec5178ab9162a294c34d8947060e43c449989390942123448d90cb13d6073c551828d096a333a0b6c16d065628ba0b6c16d04a72ac469f8a1e82db0bac1c8842d1452567cb3282cc813f054401486b1036a0acc04886cf08ce094c1ab809f14a6290452b921902d9027e37780290d9e0acc01685710ac214641da827b016e33f4aac828f016e00a43fd846f0c2a027c6b59042851f00b428c835f1ff909ee1da834e848b00b428c858d2031027e15984671996) (ReplayFast.packedGroup 6 0x5067e595cf0b3e053472389f31f7e01bc053817b1d523ebc6188e9500823e9c0a08f3a8067166c041859f06020cd4190839d26ca0d5c01943b5a566221a1d8c54d06661c8c36d43af8e3e1f949d983ab8e1a034c1ba43a3ac164dccaa693691151007e00f8d1a8713007c5ef4177803e05da17cc01f05f10bb600f82ec869b007c7934339803e455a195c01f0f4d0c6600f92b88623007ca1a430f803e4d72185c01f27710c1e00f93428607007c83442c5803e0b12155c01f0af504f600f813c806b007c01a4141803e1534029832d01461aaca7a814105560ab49e342ffac3e4682178c35718c10b9638d93d685ab0d5cb5242d18c724dd2166c8f10597489443f8b9c85370a6c08242b5865a566214dc06f1cc10a5694591d32b790a36b128fbc84835cac87b417b829a05ec0768e46838f5694291971882f73ebc0bd82410b3e041c0e3953522423efc77a8fa70e3616a20e3c17b0482167c083912102f609042cf81071f7e0a341208ef50b1e36141ae871b2a764a747d3926d065a3a3c29b8fb9009a3dbc224924b2552220483f8063000200248dd883b1276028c79d81c70dce05f4a58428d9f7e05ec1208ef51f961c642c785131f72360c6bf8587051a3dbc10686330cc61ed466a428d86ca4d34405907f10fe20cc453888912924e8483686292a6e1c0411f8814850f1ac4b2d417b9f5e0a1c052808302f60a346c2973e851b119c1468fbf0e360d7494e95b71f4d0a2e903839e82f7573c38d828b051a3f2c9e6893b11de16ac29b817a851f22ec49d816685173f2438d8241051a35fc7e58fbf06ca0a2c105838716d64a745e795bd1f4e19341a48b8885173f2c7df851306ca3dbc312892d106a22149e542879f5e0a1c145828d0e3618e44ad91b50462137c96a428d84823bd2145c71b04823f2477a8d7f1f9609f47dc42879f923dbc1208ef50b1e09147dc427d979e469a13dc883067d094e932883c848f1ec42314245aa065892120c0d7029a391a0dcd5a717f506d63c59686835f15e42b292e0831f4d9447f417b82ce40f20a8c37d18c1053e0fd9236829b05ec0a6814f02a23aa47d38d8501064e2c413880b2c8231820bdc17b1f7e05340528d8501065cfa0bdc14f02a23e9c01e8d831afe144c29c869d20ee235c467880b20a6036c77a858f00ca2f5c04580c701920c0c18581630986201445682a3067e2424067956d165d05360a78fcb029a3bd4032815102d23e9a0b6c0651a7505a61b685c12515054e903952c829f054c0a741618462098c9658f6e82a7054c29c8fbf0a6e05447d38faf061200f481e869317a5054e0a88fa71f5e0c2401e807b0b3e3a4c7df81091f5e1c6c7d392ef067105460a981511f7e14e40b081231d51059630e81350c3505860a88fbf007e14e40a9838f0566360c6bf81611f9643dc0a6815d1de905860a98345014a36140418723112e0c9c6c280830b3246d43f291a118c21414284967106f21f443068a3082bb01942c788ef11e6414c40c80c9018e51bc991836b06ce058c924415382a23efc29c859f1f5e019ca9d8ef482a35be499b814f80f6282a0a6c0db1d5200e48c4882713c2053c0a68fc90e2a56f4396940b0f6a56c47dc414fa312209c4f09724829b2f94a6b8fbe82970d7c184884082771df486b41358ef24802096c62522f9033e151907711ae233c40588a5019e200a094c03f0a5102f62e394f4816f0764a13409f8e2e3142048c13b000604d2019d091020900b600f82f705fa00d2014c04103ba02ca013cbd528c5007e01480910d8600b428c8091004e29341da8ff9004e2c1c04f8b09012200b428c85710ac202f4573801f13c6198c326901a803f1fcc5858b090ebe29341da80290d9e28ac2188033003e02dc24d83550f26259489487a5141259343648c28817b009c583809f16121d7c0488a4d076a00a43678a2b15660e4453587fb07722b9c54f846d0f3a1b241d58af312ce592c48d8a830f8219343dc89e2813f02440138a4d076a2c1c01486cf145610c436487ef0fea2bcc5858ae7113a25c4865809f02a6278a04fcab3097609fca0c84f1029a0e4457a8a6a8123009c014809f01221b1c5264091813e009c01480910d822932048c09f1b52027c00f803305ba02f4abe8090817b027cad486d3017a007c01982dd005a14647438a3b031e364c09491ed0f2e1ea45298a59147e51f422295888253027c00f803305ba3a1c0c7846714761d743ba8129035e0e3c04f83a914a62854bbe8a38825300b428c8fd314a6294450a8a4528fa0e4c1238967147233c444a83d9133102f600f803305ba00b428e85190f461fc481c846524320ef47438fd2813f309c187809f004e04b40a580bd0e3604a20a5c0290a6e1c54122828d1d2a2c3c5428eb7192102f601685730a323fe405e901c825b14640148151061e027c013802d0ae615a476580b702521c6c38a8ff9203a0e8c1d980f1068e036c1c4870c825300a401685190066007c58286c70d82053a05ec3a3110d02860708ff8813f0c3c04f80290aaa028408480910a0e0d42050d0dd004e00a429b802d0a3202dc04f8ff90e362c3c57b8b0513ce1d843638a2d287615544b68e6512520c247f0869f06921a1c806812b0b5623c48a1887f2da21ba204fc3b301230f248b388008063057430a8154804f00a401886c90062)))) (q (q (ReplayFast.packedGroup 6 0x1f360d2914a8f731a4c15a44cf9002133c3fb47b38bda160c2ee87b28b4f40f429a85c70a6e169a003c98f11e2001c47247b389aa30ca0cfd255033d1ec60208e2a8f5b01e401a47a99fda0f4c7b1414f83f641f40a747a798ba0e4463d47a5801e04ca179c6d105e61b6a3d0c3091ac11c2e38584d721791e7e3f187fe8f331c6c8b1479780ca170a174c8f505d223ba1e2c69d00961e4c9bb83c1078a21c220bc4172d891e4e38d879e8f130d9448b47878d265cf2164c69300760b22174ccd7226e25343a4406b8e2e0d942c88bef186a41b48cf93a12a6e1bfc17494ed00d6131c451478196d24ec23bfc13926da19523bcc71702951dde41389e129bd1dc69d0883512591db627391a7128a22448e54615833a18523b2c35f059647023b1c59126f51d8601f8539113d1d76a998eb08b9b012c1e9810d0b9a04e23acc3092a491d461c38ba68c0f1874b8386068e73182486347098e121ce40ee8f5e8a3b18dc28e4499ad7a12620b0c25902c11bb62c68c308c631e2437645d98c6e17622eec6310bb9066e0cd9368826b1e3409a416b82d6199a3a4c71711a51d162c68eae8243011c090473f8722318a39ec58d1d591cee0fd930a805710bc0154197865a0144a32819702091ce638481e503ba3cba39ac73503f6079c74d47359d8a3e340f290148e67014484790b702091c760198fc68e1b13fc28581ab28c91a968008f050d4a3eba384ced51d16078474d470593d23d22381cdbd0de11be62df92c08287050c00d95cc87270e4c5e48b8107222e9a1c9c6f9072a0e4c5bd46f996ea0e5c5d046f5976e2ebc5da846d176105662fb81588d9f00bca75445b89ae51c4aaf845b0d9d1bc663a83830e191996332901289af136c26b870c8ddb1dd485f4665ad2e199476c46e193da032236fc1851ead1b3e8fd956708bd1b3612d87ed0cdd1b1e773881e8d87042c01a46c1a242400a35fd1211da91ace00492e88d4b163c8018d3d1f051a6e02192db057a171c907468fa0065d047c146858ba2343a2e0d0970b811a060ab91db06020eea0c8c05b07ca084c0c8946a80e30954038467b840618cc4ba466b808601047a1466780ba35d2332c1e71d390e2e205838a8cbf0104b3e45d5809e029c03783392c3201bcb1d95cb115117362e685d5124d1966037832d00a23ad4aa6464f9152553227dc4fb12f50f8e0d083e2876b0d5c11883b48bcf02a408a838f00ba017c1a183e50bce415c352942e8c9b0d5c18f464b85f223fa30cc555239d115ea97875b083a115c25740bda31e4894478882520f619dc9f28537017918561f2821328d9072619681ab07ba0eec0e446078356186a302c02d0d7913de0d583dd043613dc14e45f98e3632422f7d64f1cc10b0ea16943d058621ca2edc3430bb514060f785008bd71aac19691390931179ea0785eb2b7d14060f48f5487bb0cb4028855503564874a3280730a020f7469045dd8f8619722edd4ff04420f94b3f45d98fd64b7a1f1c5f507c5175e2a496c90a61171600d94ae8b83112451e45b99dba433c774457b8e4615ea2dac0e5006502f60f887bf278202f48af45ab851205f4a3245a18e460c7a2bdc37d063f0f0c630418f8b360c7c198818e8af3137c40045738cee07c4ada456d8ada4b722b8c0530a9a160c2ce80a70a5e14c42fc86a10bcd15a686f86e88ac31f344bb453f8e3e1462291c1ab2ea102f634980bc8a3b158c31a925d1175146e38f83570a33256c2ba91f88a234b7430e44fba97620ca277d67b09d7083431985870cbe17842f7830689a71f8492e44c58d6e1b7434844c189ce20a225ec7b5232512ee224833e8957085c67144a98cee00ca252c347043a26da251c9051fe5067e125819e8913166424444a198da3c0224dc59b2b7512661a88ea2838f08740e3449780ae0294102811526be068e0d192550886493419f829f0069125631c92ce891318dc36f82aa890f3e1c4c493c088f707b45c44479a4aa10720e3c327038d11de04d82dd055a1af4b2d44758b0617b42a494d70a5e1a9c00d801908e74cc48cc44718b0611be2f6854929ae007c29786a11866006c67f44659152587a231c5c701211176427887f2d4d114e38f92e08883202c83f88f5127643dca78853727750ec62c380a50c5a166c155437b8762014cb1387230a9a0c0c295844106f60ddcb0744418b321c2c38886bb0fda583a1d7d6270b3a029c1d744398d26596a00ac87f002910a61db803280e3183403842878d260a1a213c4fd2821105e007880887f71efc02c8585299e14c42e386931ee24f021f8cc19020d0f9ea7388f122864bbca7843d98f7e465a1ebc205061f045492a830e87871664a39917e8777006c9e443b98fa60dd20a6c39318ad00ce0a680331b0a0cd6041817b98c20ea48da414d82f63aa40a68e470066038477a8bf31f9500ce0198ef50b1e05ec7548c4f1f5d0506a2f80b0806705040a68e470b3e27cc7df854d00a63ebc38d806f02f63aa46c280832c4e0cd40578827226e1c7c4b0960b0066553219ac04300823e9c7308f3a82830534723859f13e63efc2a6817b1d523ebc7e581411f9248ec8168fa70d2631020a0c1411f96573c2cf814d1c8e27cc7d7817b1d523efc38d814d1c8e360c6bf853d11b60cd47788f3a866b010494494f722d2207c3db87bb0c86518c28b85151025) (q (ReplayFast.packedGroup 6 0xf1c022835b00e21c7c2de93190d26065a2decd4f1a963d84212c55d015d0f1e300807106b6163c38980452642209c40f882313c244dc4a6883b0e3e16f40fb85d122c60f1c9828425026e516cab845bd9e825ce47b0435b8b7a3b541ad82550b7a084c0ce84151fd106be0d78f1c8b7b0d6c12a85bd0c02180c03846079a0e39e476b87931d6116f61ad86010ac2084c0ce82550b7a141c1099103046209542c78003219e10922dec4151df906be81481af1fd10d6e1ad80710e2604ac76a8c4f1e390d6e1a885550c02144c03887130256433c2de862506b60cb4399869327690d6e3038f0f06b62daa303c71322c6180e6838eb11cf21e4c38f8ed68c0303ac300455d904e157440f460180e21c4c2b086012042037c7668f1506ca16445f78c350d260c04b2d86b10dfe25244a79225106a2fb2300ced313e601c42b08b3d0b8e1c4c3018bb9032f01c42aa81ab28f21e340428051065a1c3490e8073167a16fcb2d93470d7a1df4300825507c2458479f81968c0718ec7f345618e3e01c2291c66b271602b47f681f71e8513fe478887f0eb906be71f8537035d133e2c78e7888fb27cc7824415a642208c844882720de013c4b193b10a6e171c34042b58d3a06ea12ac1ab243a008c30a407181d601c2116d55120d906be1b287192716421c40f830120a6028c031906c80e308b403881af1d76037c03d81ab1e923c14020858f04aa44848019289103e414415a90050e2a502c7f981c10a0e10547c142b5a242400c944881f20a2010406f8f05250e3e0c96582312d1e146212acdb51b623fe42aa8b3d0a46171c8028bbd2e721a4c15a8fd4845b06bc12a822d0e36037c35f8d071cf2163c23e8ed706ca0e1c5b58a6d19ae190c31e447d81be39e49438e9b0c4a0d74956800b253508b60d7825500e208b2035cdfb00d508b638d80df00f606ac89084cf1a523c74770879925123c3c116881f0382141c78f90511dda1056b2a92cb135a430455a43fd8b8e1924922886e878f405c6e3874928b908b694481ab0a96311c89085990fca08b428392810f6a1f2c3bb857506ea31d44204255835e037c12a8d0d1d96341c6848e790aaa066c2918ed70f26335c75887b500a20ff212ac1af01be0954149cf1304b7163c23e425580e2096c2b0825484b701140d7871b04b609b4095898f0cfa247c4b48b3d0b8e2ef4349943b2b32324c196835484b718fc0388254826f094409b42558356155462386070e960952116d287045a3a5c8fb42558356155459e819b0fb101c6281825500e21864801425580e206bc86780df1d763c147fc8f830b1e4c12038cef100e106262678f1c8007079488d80030d6501c60c4807083c7163c9744189833a084c283829d04b60954b3b867902b20f7445485552c6901c628180710312186480a418981be06bc8678071078e067408f826d00f61c6c09584152226078c413881f244a44dc4a6905311e2518433e891f108e062459382151bee37ec78e829300d701ac81444158c323b521e3c6191f3901c6038819d078e0a4e06f85990fca20a414943c78aaa197a1adcec5078e3e32038c63f035e433c02780df00e21cd41ad8555167a10542fb83fd2c6a425445484ff0f3d16f67768e9b099f163c62744259dda35a47c98f790f263e7a0d7c0eb035d012e02587f487fb155440084cf11521c3211fc5911e3508f62c1932b296907ee301810d0c4a01042c89289103e208c412905324fa22942de883b20f608fc11e8517001a04e40998655019210943b587b706de418a0e0c251035604da0d7c1c1035e3af4803856122423fec8098b3d0c32171c7a581f525b65d2c34982b51fad06be0e081af07fa07ec2b0902487fb3b648908ecd1db61c5c0d58555167a171c31d865f1d6507ee06f901303f606ac136871702560ff479091211e2a2cf42e385550c763bfc32fd21d065a593a1fec71707fa074c0588827103e44dc4a690532bea37bc03543fd86ca1c5c1fe81f50ea10ff638b807b1022078c7ae8f9b266a40920fdd02b22424084990882321122cf42e393b1177a1ee47f741c1a002037c0d781ab04da01ec0e084670a0e0e1c81390730e2e329464f8b4f0cfe10ac492943921960ff20e0c1af01be0e1c1a881c1120e3b6a0e0d01303f61bc432f81c1204d1bc63788f650f7e433c0588fa3104a189483d8b690ca920465ed8811164d1bc605881c1904e278497b41af81be16641e188151be21f9481281c1035e1bc240ac905102915d62ba8252902b4a1c40a811f0c7e08b406f85990fca0a4e421857512b60a4c8f948438de21c0c26b9102908309541e1915b23e520567ae863f06b20f0c2cc81ab01be1f9440a85070426440c33c815904b620f43784815a19e06ac136807b0cca0d4440a8829853247ca40acb93163e2046425867e82b30fa40ac47dd86ca164416590c9105a1f72331d3d50cc5203e38a95b48b9b55dc80441bb83764c822bbcfe11e262fa480e455da26e2534829806a88fb313c789444d807e15da223ce1d0aba3bf220ac415188e33bcb3b42a5808a0a5a150c10d03aa1a741e988092d8a11f415082a5030e05fc22684470b9a20123fcc555065a1a8c36d47f58d3a240c9d847f1881e103403c83388fc7170c49d800b2ca11f76000906c8fb3186c2df8d99099e4b0423047d796d63c4a3eac82d0195) (ReplayFast.packedGroup 6 0x253440588f12bea562c2d685690026145c28a833b067e23ac4748369130e24dc2b786b50df5080610080db0b3e080a14bc5c70cad080610087150b1a0a5c019951b11e2450c8dc84a90b3e0f1c73c84871e1e0fc4776970f224d0f1e38a858d052e00cc5e0951a852f0a5c0788e78852f0f1cb7c80f11d61080638a858d007215cc1618032831f0a5c100818f01b63b5a0c7c297043608040728033095207c4a00872d104a219c413880b1c0a167c33396f90a923facb20859b084e063cb7e96690d2610148af88ff0f6a08c4a878800852f08042cf837d0cce1682100c21b052e0fec1fe847d1dae5be42cf866700ca18fc7028feb2716209483d850d0e5a559428187ff0f6a3d843d181f7084e12442e390950caa08043128f9e8923152430b861d0c1206b4306925d13e10806ab88cd30402042c24889c125e111f61fd859f0cce1056393850d2cee15243ff87e70fbe1054350816503324fdc81786bb2c6d1056393850d0ffe1f7c3f385492cee500c36881990d6e14421fec21b07f64ac478f43fb8b3e0a5c080424f849e0f6214bc0f1052e0fec58d803287f73c7c2cf866707bb34b4bac43d791e246e48a18486852f167c33382971f3e35bcbac42f18c720f5a14bc297006612a42a483fa852f167c3338c1900b2161480b8dcd2c4e0c0a10dce65043603c414b425b8b1a096a14bc21b052e036c17842d58b1a0b521e3c06502d10bc6789806506da1c542c6949f20a623bc16ad51b00650a5e80e859f0cce376c0bd424f8892246211fc7b52e05086e7658e65052e086c01c82c3049e163416a8fb68437167c333821b203a08fc95880328437167c333821a852f0a5c73242d58cee07c440742c380720b0a11fc23f28010ad66e780c706ae08c428c4297856a0a5a161c7152bad0ad601c87152dce45a214bd4a9203909f63db956d0a2e1454459425b8e2a4aba12ac24d1d4d093e38a91628497462411fc81f20a6376c78982f11b9d086e6ed81512039080e12685b483f753fc349829f0dce0cec38982d483c742c4a4f41c98692013410e83e523460b6c017809d02a905ce1f28c732b924954a7d81730839070638b92f706ca2514448920a817302e45c741ab8f7e067e34e8b232761067648a93b081d7132426695ae80e3065c890800381d6000c75d8197033a000c0758ed5032e067c07581ab0006037c03887130e3e070443085031cf23ac43848ed71d163a6c086862506ca011c68382e9179e0eb42d683fd0c5e222441b92fb073906ae00180eb1da5067635588bb0abe01c4042854d065a51ec28e81e3033d000e0e490030392037c0cf80eb0ac207040018f051b6636bc7a490051f061c140d58b3d28f2171c0fd4003833e070428381c901be080ca3a819d04260a741188f0500063e0a101d0010393065c2a6819f00e202140e4832d0d5651ec45d851d0abe078ea9e83dc839307240cb819f01d6037c2b081c10a061c240588827078e202c0f1406b80d63c720f1c0df03c654cc78f41e380860a5a0e4c0df00e23c6c3ee871f204d067e06f8197224203ac0cf8071032e1c4c7f9850320063aecbb18f48835f209c4f091a6833f01c40cb80eb0e26067c2b08ed30d7e3b146838ed704fa39e20cfc19700e21c4c0958085033e158428181af1e1e372c80b8dc71ea206ee2ae93d0835f152c0d58c4728f24484029851f04da01ec0d7832d243a1aac38680732cb61af48b087fb0cd20a740e980b11922489429e88f111be16b448f87990cf906be0298799035d067e0cb80ab0bd6065c890901300e21c4c2b085030a46458c7908e091c0e1574815419781be067c7fc80eb033e3aec1018197037615540d58c4700e2067c04280450436487443184f70392018c7a4823103ba078c23e421b843601c438982b51fa9065e0cf8ebb0376067c038823f04aa400c7a493190d261c7c0cb423f8376067c7ea823f2006519c7a4423f8356084c20a41bb8376067c5b68eba8377067c75d8203033e14dc11f8351037508fe03893211046422429b81ab0e3e18742e393b11df62fcc7ed4203833e3af40cf8f07033e01c438f85cc833f037c0cf80eb04060a4c7654203a032067e06f819f0b7a080c0758e7901d615840388ed706ca03ac6838d0d065a0144042871305d2335c87b87b50a6e1c340d587fb243a1f4c03194f8840703ac769819f81be01142de82b300e21c4c03d819f0ac2080c78f858d05962634057835f111625243808827073a54dc40582c28407067c2de80710e260cb4028835d008a58ac0578537103e414ca4f8063216d06ee19681ab0e661a4c9108bbc833f16f412d85610c0201c402283871e4641cc389819f04360cb411f804503760a1c4c6419f9a6a01440758071010a0d448098a3725da3bbc319820304962e240fa8ee3033a093c0cf86cf022a01cc01a46018ac255dc81345bd81d616f476585bd01be0a4c80c45bd80ce16f407580710e2639e42d48eb08b7b019c038871f008a02bc1e3882321121e021e3cd9b1b2e3bf42ae8fea86b716a47f4425b81d6037c1ad8ecb06b63c4c1ad825b0c010d6e1ad83c71da901ae057881f20a6209c4a691371bee01aa1e3c0450c020d6c14b8f1c86b70f1c1ad86010ac2181c0d58555167a186c37c8196878f0f1c038871306b63b848b181f726321744787974b0d2624140cb8efc878f))) (q (ReplayFast.packedGroup 6 0x34b41da8efd24da0d640af88d5211241ec47993e50ab246841ec916b1e1d057e9368327068a34b439180550a4a149c0e385c70d263c3c16d930702be086c1f58eed107a116c9a08ec6876b14e4159847505bb3bf44848f0e819f053c00a8203019e0b741da82b3007e14e4019865115f2352c6a7815c876b14e4019865101163d0216ec0f10405033e07880cf056600fc29c816d00665d0457c8d6d1ad20572067c0f10a7205b4019974101163de200ac28d0406053c78e801501e200fc29c80330b1e3d7c0c28d5f076a4b2200ac16d01e20154067834500660c9c7ce80650b1e00fc29c851326f620b446885270d260b7414f8014819f05b40788539019e0d1c10e83d701163fa21ebd0791f5505b62c7803f0a72501c11894bd24de05f441696631d8d033e067816d0117163c29c869d20ee022c467908920a623cc4bc40cf80ca163c01f85390a263eac0678f6e851b11cc101814f051a0f5c78f4475868e087483c43d78b1a11d438a803f0a720f5a23ac475064e0d1402a803f0b1a14e428982410e2a510c3b085c70d2659acaee815f1dda18e4a03935f04be099484e44758a7231b477e43d7a8861744770428d829e080c23980f1090e1244127853908ea4bcc7b0803f0a72144c29281c70b8e0a347cf940707ae3b1a146c58f16360a32248c24f0a723eb43288b1b20e23d149d68f7e890f14e483b8475a11223cc57c8032849f163c01f85390a26093a239c473029d0c5e18b815e88e711cc159847488e714e423984a11e4911ce01f8539090e3fc46d28da108e5121e29c8c6d205111d601f853920523c746fb8dfb08e7057487b4203829e571c2cf82030cce15ec239814f1daa00fc29c8e790066342c6838af911e2234483b815c88e74ac4101446f85464b9499043d7846205f4a5e4203829e0f5cae3859f04063b5a1ebd5c71daa218401f85390a263b5c127c71521ee510c478905f22865c5a0a8ced718da3ac20a7c1511caa05447fc84730b3e0f5c0a8824f029e36d42c1866708dd0f5e0a781511d760f5c802424f849e11ce9bc814e849f05440a7824f1e0a3aec2c79189103e414c8c5414f82a2053c8014295841a44ca125c4bd052905460a88e6502a2053c7379379029e0544737859f0cce092c2398e151c3a1c8c2c793a31c56010432690c884970544264824b07e339c4019859f0499092e0a880e5099105a62488e1482a3053c2cf866702a205a423a901b0496036c789424b87e2376c12584eb1f25092e2c7824a88eb167c3339379058737f4bac4255a58603220b6cf011f563df47ef858f00ca076411a8d7127cd05a60a880db02a2053c0b68f13203a01942c7901b0b0e03c4019824b1f26083489981691fc1092e8dd8f57030a08d49bd937f03aa043441688310b8e0224427886722e63a640de828308d240320b6d3791e3a40a438a80f1006605b47af803b118206147ce8bad183214dc80a903d299e07ac34985c7232a092c7f4416d896214dc0b6424b87a653c4950809082a309540a8824b0b3e376c1be866718c105462cf8667029e0954161824b02a217b42c1837d0e46535c0da86930d421a9c8829353231111ce2c1859d014e18b420ac48922fe0cc62f6858326b25ba461941519bfa0542125c2c30b3e0954333824b0586167c12a814f0cce0cc420a8d2d08e910562f685830e46535c2a486a70a5e462400d8019103e414c6e78357036a17b42394331882a3c746fe8033066249cc8c7938b04ae1b5480a8fe90bce3d7a198c58f103e414c6e783b524dd0b0e0a78ecb1c623b5212ac331090e09542cf82c30a1a4072161c2c3203909562cf8ed101ca0952243c331203a3b2c5f98f128663053c2cf8667049e121c07293a30a9217b439687b30c2e187430581b1080a0cc4b3444878b3e40a412680e51f91093e0a7824f0a2a121c73c85158b06145401c80af104e27841dfc5ed077d14560328ed70e2a0db40b493992e123ac2251c7e909b9121e78f83d7adc208fa127ced520522fcc78e423fa46646220a7c14f1caa053c11f824f1ff20f5c75d8039090e00cc25493ff104a41ec6608f830fb6576a243cebb00724a1c7c1862503ca45bc412907b04b21f944ac85d906ea18d424384a2893f017ca4786ad0c1e14c2243cdb50b3e199c3df86550b8e0da62a4925d0a59093e0a78ff9029e08fc12790050b1a0da47c186250e2a036401984a903b61e1c2d34459848a3fca1b4cdb500b216142cf866701b200cc254871529ce23c431c82632372450c2438ff30416073422c9358849f40141b48eba847f053c11f8ff9049e0f5e2cf8db50cce5d62127c23f029e3c148028065266e05a47ea423f829e167c081421b83b61894127418f893e26da0a7c21b031e0f5c06d83d71c2a14541be80e5006612a40a78e5f198238e4a9c882520f608fcaed427d8f7609f20a7c14f0c4a38e4131853e8a2b0f5c2cf8e710a1a03941eb450d849a00ca27bd0cf1c550f5e2cf866709ee0f5c672975887af0f5c27b8e711c3a38e438a8c6f07e303c401943d789ee03c425480330b3e0fc47388e5f0e2a0f5ca7344f78b3e132433384150201132670a8e7109232fcc70e447da44a213cb2193fe87fb0e3417c4201846a04b20c7c21b0402063a1fdc93d0dc90f1ea7391d127810da638a858d007202bc8b48827103e48943dd87b713c2) (q (ReplayFast.packedGroup 6 0x405c27685032ae2230c7b08f9f10ae060412492ca82a700540a79189104e25344f0807d0e360e3c2cf858d2dde08fca2e85370d261ed40888357021209647fa9283002e009429885330aca0dd42f185f30fa61bec35886910da242b4042856c82231c6c60282a480fb00540a78ecb052600540a78ecb02a60acc1c7859f00fa40740848eb51bb6375c12c91b5246a4b9a03ed189104e253489b89e1104600e46ea8dd90e361634b77823f054a51741b083630f6a1d9c12086fb0fa655ac53f8985130e3e4c48687fb0d3e137c28b868707420c3403e88a10222201a152c23f2312209c4f0945d0ece253489b871b122e0e7418282418ca642aa0a9c015029e09047658fe1203a1c6c8c48827226e054a120c015029e1c6c0b441b982963fa20b4c14b1fc1033e0a58efc8127052c75840158372090406780930e3605a400a8ce119ca16a41ae8e4b2a6a13ac0af8e5f1c7257ec0194241812609040b441b9802a39bc04981690852005473781690b1e00540678905250e397c1228e38824b16640924093819e024ca5481b8848300541528e14819f00540678e7082d300542cf82cd002a024c0678e710b3e199c15a8e1c802b00540b485392a7505a600a859f071e3a2400a8169007e14e4120871b0b3e0e3c0338e7905ca51dc8b4812b0b8e4b12120c62d0e36161c10c96812d9505a600a859f071e019c0b48f1d019e167c00a838f00ce1c6c01f85390482111c16e8ee10ba2510c095821724864a1c3f283752ca63bb216ec03f0a72433c108859f071e019c776871b120a1f948da91a10e3e3c3c095848b03ce510c5df8beb0ad62f9a120c59f071e019c78f41698b3e00541c780671e3a39e438d803f0a724624912916928ee23c432485ae82bb4f3449d40cf8b3e05741c78e8902ba05a406782dd0b0e08648c987b50482337c66b42dd8b3e05741c7806702d2033c377851f04820d9416e8639219e09440ff81cb003600bc08d8e6f19be38ac3c985d11c960c7c72f834918460e1c62c42dd82ba09040b480cf0b1a144c66f8e6f1c721e4c31293a91c961dc46dc89490462397c8cf82170772490a120c59f02ba0e3c033837082bb06e4067951d02d239bc16e80cf03720904105871502ba163428980330cee546caec88f111de187c43f905306da2f0ca4f8231001658f40e643778046018c99e8bf685bb0b741b8c1691c3909060b48e6f02d2144c120815d00650b7606780db0125090639e8e3882d3033c2cf8015071e3a2429c803f0b1a1c64a2185c70b3e0e3c03381692852187c289905e82d314e401f858d0e32510c63381691e3a17448678ee082d3319c29c85131e3a090477640cf86e238542cf82dd06e2033c2cf8093006609340b443718b1a167c00a8c67071e1c6403389bb1cf10b361c780671c39033e06782cd1c2a033c2cf82dd871e0b3403382dc863f1efc66b42cd8b3e0e3c033853918ce5bbc73c428d859a49da12dc2ef11fd06e612d8093002a053c18f828d0b0e08348998e5f1c964ca4715869d06de06e483787b511ae2554b03436f8d3a2fea187c63304120c3a18fc015012605741468e5f1c72036c01981d91c3a163c0bcc449046a1174416817927cd0a362cf815d051a040216ed5771c3905b6224823502d90a3604980150b3e199c14682b586fa3394630428d82ba024c00a83f084b7005473780150126096c2cf866704f733940bd425b802a39c400a815d0066096c72f424f8cee0f1a0dec24d1ce105e6005800904f505b61b68bc3105a213c43f96d90379057604980f1019f053c00a809322ca3852049ce55002b033c00a859f029e019c049824f0b0e0294333862d02ba05b42cc88cd27be1f9418c917f02f216fc36e8e230ff63a94266921682bb033c316859f049e161c05286670cba1f240ae816c812700540a780cf049e167c333815f0125093e0a7859f002a4ef20b6c14f002a024e2cf80671e0a024c80240cf849e033c00a814f200614e4129859f00ce00cc0b6859f00ce14e43478f0482db05b47824253806619447a4424f849e0054801424f802a053c01f85390b3e019c12794751e0a01941298f4925e61744467944320a61c4c15a4253a19e3e0c4828458849f167c0338f05049e4012067c015029e14e42cf806720063aec7828db31b5e4bf42ff408b8f161d0c3a786af0da5005600a80db002a053c2cf86670116571c2cf824d1dae0df46868c60811716d400ac08b029e033c29c8015068e0d1416e40158116167c333814f002a033c3168253051a45fc14ac17b1e3d0a362cc8f1e84a74c7c07885870a7216340198ee10e2a43dc63681850ec223c44798efd064e1a4c044881922660b6ca5081d307a2002474c408b8b3e199c0a78015019e18b404991bb01161664101d17f02f5022e07885870a7200cc7b0808b26fa3fac14a8f9e838f0c9caf3415f8b0e08648c996cb0eea18b4052815d8b320c648bf8252819f053c2cf80cf2b8e00543338ed70e46343418f91b5119a4f7c1bb81792119024e38a858d0a7243dc47a894d2bea23bc8298c6d00ca1134049880d273249bc0b1842f06e20dbc82e40cf829e1c542c695c7007e14e463690f711ea2534afa8e791a0e057200ac20301b6033c00a828d029e057c29c92b100661944770415f819e00542cf828d0406053c33380f1007e14e42cc80330952) (ReplayFast.packedGroup 6 0x1c425480332a7e16b205ec003017a001c06b858d0b3e001c070807109523aec38c927711e223d48a1887f129a147c10d40bd80060acc00380e101ae167c003807109523aec27f9276806f51fc5fd400380063c748148003006e400c05e81891da902f62c28df7000e2f3c10f94f0806f001c0768bf31da9009e34992088007009c019859f000e03dc0014027804e19dc01b900516d63c7a01bc67707ce1c542c680372a9639e201bc0270cee539c38a858d2a963aec68382e8804f00dc6ff80071e3e009c0768ed6804f001c2c780bd202e381413680830cee04ac38983330a3a5be47f59539104a219c2a681f111ce009c03180c326ae45b2013c1f105464cfc22180432a72207c828905323e23e7c70180c70462074408588030ab65a7c013412b83e2163c33b85ad18de53dc1428f9f05a23d8201bc715006d01f626f84fd0a1216aa01bc03701da001a01bc03700fa005473c407d800e153435583330b1a19dc2d688f5129a0db4b0840378b1a19dc2d688f110fe552c73c928b1d61009e9c588271016278440f82a311ce0cfc45286eb06d609f200ad539244a23c433b85ad0ab2001c029953903e2517a003c01500fa399403e8015029e1c6c09b8007004e163c0958e1d006e39bc0a08e4b008652620a0c583003e33946708c3b0f62526201bc015029e009c38d812b000e00dc48284a8806f01f409b80270b1e387401b816901620504413801700be202c94196411c9505060138559002a053c09b871b0281009e00a814f026e01f438d80271cde00dc2f68583015617ec0c0935b1c561ed48f19154806f00540a78137015646da013c015029e04dc055838f0b3e040c00a814f026e01f438d954b0066009c0c080b1103e209c4f080070fca339467080ab071e09642ec895925ce0dd431a849f069e15a438f8a4e804f00540a7871b026e552c019807d187e53dc8b18e4b1c560f8c72f4007800e16340a94007800e04dc03e8153006e009c0c0c1d302d2494c737416983ca07dc27b8e38804f04dc00a814f0e3602c441389e11016207c2fc853700fa3e3c7379395004d00de0038015029e04dc03e871b095239bc2c1862d0bda52648e1803703a614bc29b85f882a701f4738400780fa575400a814f026e01f438d9461000e23c430f922522861ba4058864703a6470c7374007802a053c09b800728c104de03e8e1500fa04dc6728ce12eb104de03e81371cde39c4580925b0a6e1a4cb60413780fa39c466f8015029e04dc25480d91c3a0c7c72f84ab1c961104a99413780fa39c4aea8015029e518447888f5228621fc4a68015029e1c6ca99821a82231a4c067c35d0fc61b9a049d2d303e646ca03ec015029e0e3c2cf807d020601f40a98015029e024c789901d0aee00540a7929710662534416887f2286163c38d82b30435024e03e8153266e024c2a4903d0d26163400a814f0e361e5c0674093a66e00540a7871b1e3e3fac032818080fb054c0888015029e1c6c0b48ed7012605a403e8111026e5bdc76a41378222054c00a814f02d23b5c38d8093002a053c088816902a63b5c03e805f0d5606e412c858d0b361c6c1af854917b2175c29886110ac61d1494a89cb1d8a189409b8e9a83730acc2c68015029e1c6c75484a9047e546a0b4c153002a053c38d81b9048240740b4858d002a053c2cf80d90e3a1c6c1599535201a59b44458889228621fc485821a84834de40dc421b8dce1ba43b39065043657a20dcc153002a053c38d81b9203640740b482b301b200540a7871b09520b5411fc8f111ea450c43f894d0b1a00540a7871b29ba0d7c374833b2bd21eec10dc2a7048106e62a49337207a1a4c06c8153002a053c38d821b095206e4814421b802a053c38d82d72e7a3faa0a9c111002a053c38d8153047e086c03e8e7900ca163cb7085c28437086c11fc153022208fc03e8d0d1a1211c211fc153002a053c38d859f0b0e03641d8801f0e3a020c36e93791bb613ac8808f9322e64d6c80687b50dd222fc26041538222054c11f8e7900ca163c00a814f0e36481c27d423f82a6086e00a814f0e36086c789858f130645148fa421b814a00540a7838f00b2152499b87f12eb2102420c83370e3e50fa0c0c58f0eb1054e0888015029e1c6c0a9807d1a1a34240c082590bb2086c75883090a36307210dcbd924da4b720c0c015236e053a0a9c0d9002a053c38d859f0e3a020c0a9901b095206047f0920706120e84b2f888a830306047ab81ed030a47d44a08867240e0a220c0c2b3251a3e4c0ed821b254a40320a9c5852eb2152499b934b207a36741648d50822300540a780ab0b3e0e3c0818015029e00e40578827129a2784055807d0e360e3c2cf854902a60acc02f86ab0a62158c08492df0fa60604830945d0222163437d876706c209020c0c0ab00fa054c35585490ce6017c2988563002a053c1c7859f2476060408490c70c2209642cd8ae325be3eec2f985e30e3638048149163202e54f43f0850705c61d6c14e82ad28d10606055807d02a6017c2a486ab0a62158c00a814f071e167c4ac810882a702ac03e8015029e0e3c2cf81530212060412c851b2312209c89b871b051506062a480c12312208c40c8827226e1c6c7f58309180a54b41ab84b72506008c00b8063057e06048148583265d0606215826d2312207c828871b22c6))))) (q (q (q (ReplayFast.packedGroup 6 0x6e4787863b2bda4a8c2e3893f1dc221b40d2821d0d0106e633b81f323664aba0c4c59f000e01c421441118b3e054c0338f1d0312001c1968f1d0b1e1c6c2aa81b920520444a4d41b98b3e001c0388033065a37dc78e871b000e0eb414381b883131c6c1ad4153800e15542cf806700e2020c6da8189065a054c3898715200a16648da87e52936080e35485750e05054e003947520063c1419682031b5e36cc6da859f00e200cc33b808300f61a94a8d863911e223bc47b91b92286414c434823904363fcc1a4820b02e60ddc7a4921d03da05f45b982890e7e054a10dd3c10a423e1a101c59f000e01c40198677295a094c34788ef2c76081482983768313001c2cf80671b6a1554038808300063f5434e81890e261c54802819b234246d4b0f81e391521334265853e8313167c00380710066400ca3a935082db167c00380c700e205b20a8c59f000e01c40018033025619dc0a88ecb01ae000c3eb415180063fe2063c00701da031a095c0032035031e003838f0d1a038406180030b3e1624063812b03120c940198ed51cf2343433b820303c63a2cb1d8359034a008c031925913ca3a6cadc83071d8a3b5c3df81510e2a539c29083fa83c7001c2aa80330cee17440a88ec503c623c446896d52509054600380331a1a0e3c346824f02a1080e0038d0d01c239e42678033071e1a3432893e52e823a2c4788e9b06b2069408a91432b72496476283070f7e56f476b41898256031c0618ed51d621a740c441e3a9ce52a476b4189800e00cc33b8d0d071e1a34b9e815182f63b5a063c0f7000d030e0618083018e16640a88189014a161c18c86dd03c6088c316917f0f9d078e2cf81e300ce020c101821b00661c6c052858706321b742448f0f1a5a139c88084eb26b63bb43da91c88437167c0338f048407020c101871b014a161c18c86dd0c5a1664244917f22024d6c3da835d0dd2054c49d420381063fcc019858f1b6a46ec2758f491f0607ac0bc41e3814a161c18c86dd03c6088c04180031bb61f3a0f1c007000600cc8068ff903c61c6c11f41898b3e030c0a8816da52604aa0b4c0c30065054606385990186020c3168202818f030c0a88169018e167c0b6806704361c6c0c495350066405c78f823f86ba482c0a988888437031c80241898b3e031c0b68067200a1c6c0b68feb0b523c7a0b6c0032039031e0b680c70312167c03395350e2a161c3168033047e3c3cb36967911163bb48a1821a847f00cc38a858d000e06e4358832d0872033a0b6c0c72a6a3fcc0c4859f00ce161c31680331e0a46ec7a481eb06da05b40a98f831276086e10686628313031c003800300663fe40c481e381ae3c4a0c4c0031baa1c5400381b9075a1ac4b2e40c78b0e001c063822301ae062400385870446035c0f1871522e6464c2e387b50c7656f46cb8bcf1df9078e7ea8f0506da054c34e96cc8313000c7f0824b1e25031e2cf818900ce1c5431680332376031c0f18f0f1dfa349c6958ee109ce57b431d893f1282171c41d886d238e3dac1508eec83c70f141b287150b1a161c7ef8d9709ce2f3c9e795bd046a1ed4b3a8f78818f1c542c68ff31faa3c147a4869d2bda5cf449d893f20a620ec4368809082e002c13b80c683731c542c683650f12253c4a68891106a23d41cf93a104f251820c4c7150b1a161c0038003006640347fc8dd509ce035c7898365179e4f3cade82350f6a3e4c0c0c20d232505a606181510006167c9498eca82a35bcc00380ed02a2001c0708e791dae0c942aa836d02a624ecb904153a0a641fc0f14151818600cc00380ed1d8a04ac7588ed702a21a7429b94f1127e20ec4369089276218642e38e8b0c3a05f420b412b80063b2a061c0070006167c07b8196802b104caab4003800e014c0a9859f025601c4041800302d200cc00a80c30e3606046fe83ae830315342b8881b205a354434996b882a705a42cf8007025601c401980150186054c8908f1c802b04ac0b4859f000e01c401981530106000c02991351e0a36d403781812c4e0054a9c8713104e207c4b0880b20a219643f28fd5257a0d5c81f849b0e1e08c47c182b10d8651620c0c12b0d82001a0b4c00702d2035c2cf8007025601c40b4815301060f740014169800e054c73c8d0d00061754660859f000e04ac038803302d2448476a8e8b03da054c73c806f000619dc2a580a70e36014c74d862529b6414483f92cb0462205c1ab833b053e00d40ba92e682d304ac75d41538b3e001c09580710182054c055810482a7054c0c081690cee2dac003812b1b6a167c03880832eb2000a0c0c153000e04ac75d83b70d7d05a6003812b0b3e01c4041800322420b0a0a9c59f000e04ac0a7c071006504de09b86e682830a8c6b0833f057a108c91f9246826f163c4a289e10e6223d4a2380b104e616b2095c0070a960f340018333017b1c8ca1f817a8007001c8908002806f00dc9454003817a40a4001812b01ae001a095c0070006038405e95c500de400c76a859f000e01c401987150256405427387648257001c2a680530a3e01ec233828d1de23d7c12b81e900823a14413881f104617e48b48693226e20ec29e876729ea453c46e85c7123604cc3e080110f36518a05ec0bd0b3e001c00180e100e200cc80280c301ae3b5a061c71b002902f60018007017a038438a858d0b3e) (q (ReplayFast.packedGroup 6 0xa8c9ee947f273908ee11d830e81d7015408a80eb040a477226bcc7711990e263f685650ac6159c2ca838909ae0dd2187c57f0b2a0c3a11dc5950c6649e48bf823a8a5b31d48854525889211d2291c20b06922e42290d11f092f159410fc7250fca2574b0a8372832715fc10f40078442176c1f28343214617f463994fb0326001a11dc57f0b2a02a411d42f18cd21fda147c59905e108ee2448633015217a4a22421f8aa6447a0e4c30d0e2e093caf79533078e41fc2c2828e819f10646c485910e2e033c1e385130b52093c10f8f6f0c4a09149da84750d26072210fc21f2d4211d210fd2f71b7224ec30f907f092d033e2c287170b22087c067406d8e2e0d942c884e724164f3c44588890476450c829890b0dd241848369595233e1a54036956b23621ad2214d3af1059076e0ed81f10851147626793a08a37019427e44f5836e336a249c49303a1095605581f109e900062c8836d2cc2001400082548a3307a425544a1894202ca275c36d09d50fd698683f50efa14d228bc2451edd14561b68baa8a234ea441693e68a1b01c41ed44fb89f60104714450186ca1c5c8cf86e92a6e0e7ca0c912b2b3906d60da870a875716741d544ff8c6a1ce224fc5490a2105966238164853701c414d41bb9bb237540dd8f5688c3469c0fc893b127e41fc41d9384884b1cac1b987e908c10a161438285093e109227ec59120d513ee7298cd919ba109201ec03d00ca0c2498443418682032a0bcc17905d513de0bc82d089d71b84b5744cf846a0b320ecc1b71a0505e60ec8178806f1a4c01b44cb9c8a2fa47d244c98e2e18ea260d28b04e5028605082ea8007000c3d444bd8006199225bc0030cd512c600190728703000c1c044ab80062742254c00310710fce00183f282d7000c0b544a180063cd224fc00319cd12460018ce88917000c6764487800635ca23dc0031c1511d6001901288e7000c76d4471800637ca237c0031be111960018fce88bb000c6a9445b8006383222cc0031a65115e0018dee889b000c6c344478006362a220c0031c2d10e60018eaa8853000c74e44198006363220bc0031a690ffe001867e87f7000c29d43f1800615021f5c0031ff50f9e001900887c7000c80343dd80063b621edc0031ccd0f660018dde87af000c80c43cd8006407a1e3c0031f810f160018f148773000c7ac43b7800637721dac0031bc10ec60018f64875f000c7b143ad800638b21bbc0031d190dc60018d5486d7000c79e436780063d2a1adc00320410cd60018e74863f000c815430d80063ec2183c0031f990bae0018f9485d3000c79842e580063bba16ec0031f450b5e0018f7a85ab000c7d042d1800638ea166c0031f350b260018f848587000c81342b580063d72158c0031cd90a960018fe68543000c769429580064092149c00320010a360018df48517000c739428980063922143c0031cad0a160018cea84fb000c7f1427380063f5a129c0031c99093e0018fa88497000c7f6424180063d0a11fc0031d6508e60018fee8437000c6cf41b980063af20cbc0031a2106260018ee28303000c791417380063bda0b6c0031dfd05a60018f2082a7000c698414f800634ba0a0c0031e3504de0018e1e8257000c73d411780063c1a050c59106da11247b980c88127000c0388fb08107139c8064033843a0134a0381150c72495412f94492ea9001e1f281170442115a001c007012602842cf800301560e3c9494007812605a405080070b3e27cc0198083000e0cb40018f0502563c7c696833482570114003858d0e2a15cc78e812b03a607a49998ee08257048c29b97228107024c05080030106001c2cf89f300663bf47828d2d2e720a52001c003000e167c8b28196814300cc04980a10282053c09580070b3e02ac1c7807105360cb40018ddb00de020c7ab8137203a586432c413784ae209c4f0800729e20a1c09b412b829e000c04980a1006605046ed800700de167c1c7807101063f84095901d2c32001c2aa800303361c7c23291a082571c6c001800700f6163474a95a32a9614f434b812b11b618644988f57026e1ad4a768361210d053e2cf800701420e3c0a7414180063c4a09bc58d0e36001c03d804104ae1bb48b48827129a14f448b86fb11b60d8c1ed40a18066000c00380a11e2500ce049858f189e00ca05ec365274209e41cf407d91c60ffa019c0930066001c06080ab0b3e054a019c00702821a34049816d024614dc0198007064a02f2019c1232642209c4f09165006620944338537000e0c94028872d2d625aec3fc943f2cd21a4c81b807329e21bac09b91d91cc21ed42d2850100fa20020b6c0930006376c5f9817b203905060038093018202ac2cf814102a701c40824141800e0ccc34680930006054c09185372d162fcc0b69321104642249d8869d104e202c83789e10e6201142c7800700f623b4375846f0c8a0d9c0a0416d82f63faa0a9c0930b1e000c7f0804317e6432480e83570b4105462c381808223081c0b940c78ba206aa061c2eb1141024e003859f0186031c03881510a26019c2aa803302da054c38d811103720cb40c480931e1e086c78f87cd1dc24644951421b8b3e001c038803301263c3c1a486ef0e7a3bb410596a1070e3b841af847a812719dc38d80928373167c003807100661c6c026855500ce062477e869d2c52) (ReplayFast.packedGroup 6 0x4d6c11287c7066106d689080ed07b90676019838f00ba06740d5c3dd08f65d620cec6390152166401985830829064e89080fe82d71294083407d80fa0fea019c71f0065022e1c4808a824b03e4038408b8b2a1f948a4895c809718340b54033806602ac04580eb011652fc1c485650ac60f0c2a780330156012c06091b512b62574092835104be0ea45f09771022a06d4677804f0a1e05544af81d300c61502045c0330156022c0c980c1020701c40814193811600cc055815f81820412045c03303260f5c0af803301160c04152869d1ac1022e01981230096057c29b838f0cce022c0d5827b033906ae2f8861d032a069c1bc85a0833b0a9438e8295059a1a740f887db046a189489186ea82bf00cc0af8193a2ca0f5a0afc3d7064e0e3c333803300960304091853702be11d49908827103e202c828871d016e09ec166415f864e02ac1a194ff004a398408040eba97e15942b180f912ba46d45f0895a817708542f88ec8806700cc05d80c101fa067205dc03301760a84482804b219e01c410891bb03420ac423a829505261efc03282cd03ce112429d853d046222d423f829c817700cc07882a080e70a2c0d58252806700cc0c9807281730a3c07580bb017100ce019807301ea057a1c1c5f11d4101ce1eb8033818213bc039803300f605d4019807b1d1100ce060803301de05d2019c04b00660ac42aa81a5237603041c195f704750e0e02a80c1043a46848da849d09f202fc2b18350847746848da87d118ee18dc4ad403380960ac410292ff034a155411d828d006508ee07591b480e713bc060807300f605d4150407389de08ec03982a086a34b3c89d895a80e7012c0608175297e0e242b1838300e60d421c1c40f04d6256a1a8c1a5297e0e2439083c30a9e0be430691cc80e7012c0608175297e0e242b28e6100e60e0c4ae423b8182012c11d863909de166415081750e4252fc2a783c303c215941c48351036a0d5417c83c907961d2c3a98d010716151217cc1a5009e22a4a3295fd2c6906d60278639022a02a42cc8af1040e5724a2483cb05f206d21a8d4bf0712159402580c102ea166431c81e10e425a84730802500e60cb4027859907060d44b8a94872c0606d2238d6ab0489115e146817a8637091416b423ba66a08ec22040c58ac64c9a025c04b018a3d5a025c04b08ae03141eb803b00ca1c842a7831a88af11c42ae845688e303147654457818a0f5a0afcd031a0a05ea062c15f018a012c01f80650a9e115c29080ae88af52fc2c08e8a82bf0ad4062c0c50e42012c0af854f007e019418dc0af103e414c24b41e184be2b8a062c04b02be0784136803f08ae11c4057882520f6031414a85d1263207dc3ed821f8d321a5410f40c5807e459414980af00ca207c829835d01890786025815f007e078438e8293030a07a412b8827103e208c405905310760c6c14a85d1273e04ca18dc35d00ca03168b880c483c300fc032838f024606dc29b871d030a095c40f882320a6414440c933901020b34180827a82bf057c2778192833b52fc2b185650a5905d6a5f858101fd057e277804b09ea00fc032807b0542057c2e8829302ea4bcc74988cf11aa0a9482890a120f64a1c166810d0c4a07842ab927b0caa04e423a84430f6a0f4410b8349095d05d62e880a50a26030429b87db250e0b34086862503c21954342819d0efe243c4898693054a0f44401883b00ae0a7c09982df02fa186c18d860d02ea1eb20afc46f02be0a5227ac07b054213d431f85d10e3a498c9bf8537059a547c24a91a1236a18346cc88b70c3913d60528295051a11bc73144ef871e06dc39183c302f509ee31c8723092a256c8da85a10c1a09942848c790db1087e32b865507fe188c310938c8097012c732804b018213bc055804504f60e3c057881f20a60ac4715854d1cde4bf429b911f0ac6159410f80fe84f7012c27a827b1ca913be277855b0abb1604a5f455b809638522a6c595238913be02582b082d71f94393859918ea2162025c04b02d613ba2a0c0b10a43207c829852089df0f5c0c9c7210b2a03046db91b50fca15020b5c04b01f60f5a025c16b009616546a88d4d0aa2064c277404b82d6012c2a6855101f2064c7e481f70ba24c64ba586931f4e1c84a49454d809605ac0f482570326154441288670e4236dc2b1951f234246d44ad8d9909be08c488b416b809605ac0558071252505ae02581230a6e1c8c199943f0ab5012e0b5804a89df1c846db85630aca1f94a8f91a1236a13bc4ae416b81f605aa277d60b0cea135e6cc91a482d7154488f87210aa203042b2838912ba582c1c1404b8a9a05ac15a84d705260a5402582a489af135c2cc80711b121064060832d0fca1c7c27744d7852a135c23a828d08de0a4c2cc80c10eda1c4c3f2832d09df5664101c2032369135e146846f2cdd075608681d52965088e31282352dad05ae15084ef09ae03041118587014a1664316831922e612248bf91930dba44043da816b25a2086a277c2a12a6a135e03880c10b3218b48bf84ef09ae46d22adc38f0cce05ea2a6c38f0cce03b40cb817a8097174402545418aca1c0a29fc6a322d5091e3d7824705550c660528587063114f61ae90408a5b166438f87e512b614b48fc453b88924f1229cc071050d125e24b973a843f4a1c4ad821f1c7208c4004911a861f))) (q (ReplayFast.packedGroup 6 0x6460cb82b082b709441ba4157806603cc1eb403380023b2a00cc0b1209a5172000c0010052064406080ab0066079c00c826d03260e3c0df828502b6164c2a7872f1c0a45dc8838db70ac640748149451104642240ab81f5042206541144211a05e500c13596690db21a4c08a8129005a171c02d86172c3e0bc20face0506b22b8c338866d205e500c3f096690db21a2c09a81650eb60bf417b81d3827a1dcc40083b31745055e0ab81e6837f06dc6f5419395fa01aa0c8c01904da00cc05580c101fd056e0198e7082af1cac21340198066006473840bb8322084c2c985070e565cec2b1953d05c60e1c1c9401980323d8405d81e7032640a40ab90cf2312171c7cf88250c4a079483d86550f6a1efc13d901682af079ca5581928177079c05d8192806707d407d8001042a147c019807b02ae03e410841578326085428f8033051a055c990881f20a640147f58e6100c6056c7cf823523cd056e1468157042a147c0198feb1cc2018c80280ab02b64c8440f905323fa06942c995b92e29056e14d823882af085434e828d034a013c10a851f0066055c0e99321177a412c413881f0b8e06fc83782b907a2056c08a91a505b9074e0ab82150a3e00cc022830f1f69055e180828d034a013c10a9321177a209c41185c720de422476785370776055c0e9828f85461a6a146c2152aee147c019828580323d8210ac00100520b0c014901d00520064a268f608377188431188e882bf01040fb92f88033057c00c8001032700a47e541678e5e36da035c57d0a865cea00cc1f500d615f400c8543298101ae019801900d607d480e80fb042a399200cc0190082598200cc02900d607d40af80410156030400c93ff104e278480e857d0a865cec07f871302ce151a00cc029205200a400c828502be02ac060819300d6047c0dd428580d6057c05580c10326407200cc06b03ea3fe46da8543003101ae0358ff703e9080643e872b01fe1b441908097013a1af439b91a480d701ac0fa815f0156030410090030ba24c6488a8693048e3f52100c06b036e095c398851f006607d414285d126320804146828f0d26164c289892d222a187c6ce8f790e5e21f40f08427205d0a3e88a8fea851b0a1498c86932e090a1628f8033000240a2035d57704ae209c40581f50b2601aa123d54f10f901ae0af851f00660e3c0fa80410156030498d8feb0a9e1cac0e280ff00d60cb4b4f931883bb077494b83ea842b0db42c89371249d07d600081e682bf00040af81e780520b0a0eec03306b5057e0af821525d6079a0afc15f0a9e15f4b9d80fd042a164c0ee81f5048e094431c86710fde0a120afc0fd042a057c01480c119fa0a3210ac15f0052223c80e415f8052000407e900500023fdc014902903ee174498c869302be156410a835d0dc60e6c841415f82be079a146cff703ce1644927882d244a4a241238ffc8033558c042857f0b2617b4914935b00320cac198424783ce0194410906c842b07dc68941e7848e085414680410dde079c07b83db051e0a2c2c185ed091609b41c78cf52dc50a3e123828d00821bbc0f380f7051e542c129428f848e085414680410dde079c07b96f907b50a3612380410052079c07b8334848f0a3407c8246851b03e407e811f042a223c27d42859fe609ee3958976848f00a473842298c1a186a10ad577042a08a407b80f90a7108a610a851f00660cd407e8e5a842b147c019838f042203e4738421180e20cd20f3c071050a0cd20dec0e1037906d607082b0835702c4413819d86be1c5c4f09137101641841ce90650d26310a0b5c0a70c9502de007906480bb206441d938e80971c5c97b95ff2cd900a60198bcb009600cc281805d016e012c0cb819d08ea00a440f9051104e202c0b580ab097a06ac238816b052906ae02e82cc833b2414025419781ee01c20b5c0332242012c2fd80b700ba00a441389e10b060efa014c02923120eb20afc6c725110176943804b80ba05ac055804b02bd05ae0198bcb016f00cc23782a1051a5d6202ecbcb0065012e025803302d61c72025c04b015600cc0b5819d00ba11d4254803302d602c4413881f1016414405b82cc80bb012c0ce803302d606ac2678197006605ac1c7805d036a11f441687e50e4e14141e187fd0f9615d4443835729160ac20dac03302d60b320d5c04b033a065c019816b01820b3411a812d056a4b5c2b1856519f60d420cbc1e7006605ac0da8197059a06ac14a862d2386088415a41aba2fa15640d541e7806605ac1188235119a0b520dac1d303ae494c16a4197832e00ca0cec04b0066067405580c102d604020cec03302d60e3c02e819c83574444158419d851a0dea0cbd1210529012e019816b009610e40b5838f00ba1064bac416b8afa150c394973a809700cc2cc819d0c7e012c15080a50b0a12240b5847507024d2c2c280a5045226dc89983b307ea091c37a90952e1905ae01980ed071e0174060816b056a00cc15888c1090e5d62025c04b032e1e3424a419780660e3c02e97588097065c0548033071e0174025830309121b7496e970106d1012e019838f00ba15940cb804b09290676019838f00ba06740da81e7035646ec15041e78066079c1ee82d5051623041d741e78b3200cc2c1862d0bda4d6c8bf81e7014a0c6429a84890dba1dcca8f875a83cf18b48e185830bda) (q (ReplayFast.packedGroup 6 0x24c07681e7046200c401085c70ba200441d6817d000a00fc29b96ac8043003404980ed004202f60f38055800a14dc97988d1040d00c60498c19071e079c2c883b9042600ec0c280050a6e4b22008c25f04ca003404980ed068e0e3c33381e7002217441b883ad000a019401f82070a6e13f446882410a4e015c3499693062e1072008c00d0416024c076802103da0044592402183ce0eb4002803f040e14dc9e14011812603b40c282b0801b003423a8011017a029402a809301da08741a380bf0ac615940629405022a073c22180c924aa0e3c33381e70052030400280cf00620d6401083e90195033e02a821d068e02fc2b19255022a073c2b280a502b23b1c0aa85e5090a032e8c1940f022a1d6c09283fd05da00b415783bd0d921a42064c23103ce16440bb829f06da0d02062c1e700120b5c28d82d0817b00440068475017a024c25281e700120bac0f38093001208741a380ed05a20f94b8c94c70b8e1a4c10388d1025102f6006847500aa08741f28031822a079c01880048023003423a821d01260d1c07684a503ce16441e3828900ca00fc008836d019220b446881bf1c6a14dc0024011812603b4144806503ce13f4127400d801a07cc38e400d8126079c2c8800d0f7e145c102811508ce03b4144806509fa0314127400d8022015404981e70b221efc0068065017a0db427e80c9063620b41a2914310fe2e24375833b074e498205ec01100aa04543df80bc818b0d1489980c5173502f62338093071e199c05281e7005203045fb863904ca097cbb7932708be1d3405e400d83ce1efc233805501260e3c33380a500520304006811501da122c5fb863904ca097c99380bd87fa1452006c1e7001a024a008c1e706da081404985910f7e003403280c9105a450c43f86eb06761a4c14f8011276e05e2008c1e70b221efc1028093014a551418d8345064e423c185400d8b2203b427b4009801200342c880110011024e0f380cb0126164405e803d03ce032c1b28591019e07d416640cf83ce032c04980c1019e041a065c1e7018212c404980cb022a081431c815b039e081c221887f0679032e0f380c10962164416481f50429002631285910a2224b400488552d45024e01e809308ea046c0e480cb127625048e3890b20a6079c3df81c1233e1134223836b03f20f4c241848109ca13842b7822d130d072608d803d012611d40608367008e031c1f581070a964ad481e85c70d26065208dc03d012611d40f3859103920d9c186821102360b22108c15b012611d401e81c903ce0d9c0fc8273061a0304143803b030a12c410393870ba24cdc1f541c983ce070438e40cba5ee079a049c211019600f415981e70392024c06582170422079c1b2859103ea056c28e826f05d5085e0f385910992596495385d10a6e189400282e8842300f40608106819700f415a871d0182041c10881e7042e032c16b421783da0304014809303ce0d941c383491712082c16642118126079c1b2859104220dac0fac1f5001a004600892c68423079c2c8871d0237088c0068ca88127079c2c883670126084410582170592046c18642118422085601e830c842309cc67183eb0a26079c2c880c104da088c08382c902b7079c065c5550009024e1b381e701960a1c049928b11024224ac880050a960faa049c36701960a1c04981e70b220b2408dc625021a5a8c42a892d001a056a065c06509fa079a05ec35d0c72501c9af8231088610a406540138e5a109a002c157005203041b68005105a222c009811b03da084410a8475041603b41c382930e2e02f45d24215838203b41494211800a081e416836d0b22493c158411b82ae16441b68005105a0ad49c19406819b235c46a89e120f6087c375401382421c72002c36d02ae048443f8013000a1c72009c639235e4d7a002c15706da21fc95e80050482015c1b8845d2286084431c863f06760cf414f8443002611d41058349039e073408c811b04ca0b8c61193070a7e2e8a009c7bf0382469c37583670e261a4c928400582ae450c1b6887f257a0844044859103da033423a87bf03821bac19d833d2b161a4c002800f00260a7c15382a9089611144728621042a015c12883d105c208a41a282070ba20faa128c1ed027204c42e885d302fe061c1ec90628453015c17082df068a0cb4143421583da21fc1b6827d09821744b5882070666094a109c3db01da0faa066c1570182082c0f6914306da21fc95e82110b2218e4014863f06760cf40058013053e110c47281cf039a006c08d8231019a20c443382a50692308c5c48523070e174432080ed20b60f6a108c585207a1a4c83086eb0f7e11d460c922304e5081e01d8185270d07d611a93a90fa906fe1e38f6f0a264ea20adc2c919520d9a0abc0010541049608a820707be11e2090c001037e0a8401ec03d037e03c4149403d871e04940df815700520ac4289803d0586164494b882d056a433c9d482cc807b0b0c03285130b220d9494b882d106620bc4a6815b054a00f4184812082b7450c28987170e02469c9d487d308ea0b3410b815b248506fe0798001037e03f40fa8ebb252e20cc4a69137105a450c13692f70a0107d600080291dad06fe07c8191800238520abc157111e055c0008191054203c499b81e7054a2fa4149419588ea1efc0fc83d30dd624fc41d886d2d6d) (ReplayFast.packedGroup 6 0x3b40958043004e0f141c7807b20de278434e82a318920cec19f86eb057a108c173879d0ed600b418a40278002009c8908168804f000405f847501da04ac021809503e202cc41389e1004e419a05fc00101da04ac021809503e202cc41389e10666141439696fd0d261342050c00101da04ac29b8123014102f615193f08143152c1e2409f80021a4c34e903d0789026689083c4812b000407b8172812700a418f408d849a0b0a039c001036a04da036d11b04661142032c85310a2202c41289bf067d003601d800c80af00040c485d1078900a6014805700ca000478480e307c50196000805701c203ec0b4405780020a2c0148e5901d23882014c02900ca015c03689f3079a4cdc1ee835f071e01b402b89f3079a152c038830700de019402887170596222c1ce8301214e32541d7851902fa3a149e881ab0d26208c1e885331076118a036c0e300af00041af86ef071e0e1c0b4806500a21c5c2a990d11e2e03bc07c8e7d1df201140578765104e208c02b89e11016067441d8f1120c241941e883e50e56003c7728ca303d22f1a032c00100da05a4077806480db038c125835f257a202c413938b01ae0f72032c0010e2e05a47808e7d2716209c4f090612bda1a4c2a38f1680af00040b484e701f23be2014c0011c420a2c06e8e190e2e00a45e28e4e805300a441389e128ba41843b3880b226e0acc1af876520ca50b41ce9537054e1e742368313005b3e2443a402985164f449908e2f289a39a2000c0bd012a3fdc0ab800100da00a402b808d296e03bc0798093011a01b40008073013e1ac494b882f10320194a5b8057005246eca8e8f4f030a00ec01696ae80e701cc046405780ae02360148089a6f20f5a02bc05700e700a4a5b80ef1cc9015e2c3972f000201b438b8365252e20cc89b920b005201cc000806d0e2e00a4032859123765d0c1db83b900ae0282014c09900da161c014821923261ed4000871702ba1ba2014c06d00021c7401484752a6a45cc2e384c9054901b67fb81e6805301b400040058a9e0082000c0050c5a00048dd8587005202fc9bc80f507ae0ad42dd847501821c7407682b101120232060c0bf01e20002044c1df021a06143b180c1105a02244278e9908d20752046c2cd041a023489982a4818308d49068762817f02f414940998b26161c9024001813200040dc80bd8b265154002409980020a8405e800480530014014800101323b04000802908e602f62bf8166813300a4802802901ea0b0a002c00500023b54ba98095800a0a52049cfb72a6a132a046cf6b02a2171c3da819e80e74de41e3405781e207fc0cb836500ae161c3198f6b02a243343e187c92ab2171c2f0850d03ba0ed43ad847500ca00ec5f4882d106609f4044913701321a8c1cf83010cf61714954810b07a211ac09c4057800a0a2c1e68be9266e092a01ec4052cd100de39587fe8067106c20481b1188d00c60818104805b020429b830100431cac36c400d830a04ca004c6370f560aaa002c0092ea60012004c005111e00cc002800d01f200040048ea880231744024851f01f2154431f872b04021a4c01b928502fa025404e88d5002259a48509349005900260048021001a013c0d2851f000a03e42a8802901821cac8d28c47220e17dc2c9819b1b6e158c01896350642023419c864f0fd2536433887ff04ca31da018c32d0bdd00860008e8b001a0014004851f01f21544014863f018201242e881ed00424a1446a90a10e560804883803702fa025404e81332d7659a4085802c80430034004800501f21544014863f01821a4c100400980120032008c72b2d75003602b800d000200a40108ed1002200142a7838f03b21cbcb9d91830026164c2b1805528061a4c31f80c100623a4494288d713c200f2010c19100020034008838f03b200a4002863f0182164402b81b3007a008449d405780220014397854f2e76460c000800d071e076400985930ac6015481786d928061a2c88380fd0052030413583730cda59a43f08609026a101417e82f702ca1d6c0e981b080ab18345008ae2807b004c397854f2e76460c2b1859301fa0784a018693006200dc0d8843d09a100de8e686f9234900c6397854f2e76460c00985930ac6078481786d928061a2c88380fd022a181402d961f2c6a1fdc40095f70a0a051c8fd977724350086009872f0a9e5cec8c18563220e164c07e800120a649bc118837315c61f8481794030db259a4345840505fa0bdc0b281b11d3604f493a40118182048407f400d800a03040908192801303ec002c157007a1c740f38009059a056c00884750f7e079c018800d012600841dc83ad06da0014aa2803f040e14dc120887f165e015c1a28036804300c4010801108ea079c002853700aa01cc032926309fa09f2039c63f07b61744039405583ce0db40498057068a081c3df914310fe1bac01bc33b0d26071a018c1e70a920012010c021078e00341b5801108ea079c2a49337207a00dc1274021801a0dac0088475089a111c3df85d103f2079c00280cd0a6e4bca008c00d0126079c0768c1900220dac02a83c680230034105809301da30641a3838f03ce164431c80110396073400d8455017e157c00291870a6e00841dc821300ca13aa010c1e7000a14dc08c838f0cce02f41d6820720f200fc46882410a4e0c8cb444011801a)))) (q (q (ReplayFast.packedGroup 6 0x1c01380e1020e27cc1eb85f51aba000c1d780d703d608bc1aa8b8a820f0ac40838125800e009c2fa811882430d5c08b410783e60ac4013800701c20acc233826d01ae08bc0909483104e27846ae804907ae26542a585e306aa2e2c1e983670f7e4bdc0d7873b29be0ec438991610c62041a090c46704da08bc00380e103e6009c15981b906ee139c1e98121171604ec5c74121800e0384875411b800e448408cc9f307ad045e13480d4822b168c1224111a34212748da41078aca0eaa00cc8010f6a0062000c0010b71040e000845881ef000412140f580020922078c0011a4903b600083c481bb000469140cf80023c7a066c0011dd9032e0008e788193000477040c780023872062c0011e3903060008d2a817f000477940b980023b7a054c0011e4902960008f0e81430004786409f800205ca04ec0011e31026e0008f0481330004789409580023bd2048c0011df901c60008d3880cb000468e4057800234da027c001028101360008136804f009c025c3d7009327cc00340318652026c91e82da805b07dc2554027adca44840298027005a4ad4437854b0a5e157c2b2800701c201c41a7869300f600c40498049009a093c948804a809b001c070807b008602bc41389e1101620fc1f38d610dce4af437582e70dee260464b40498372012411f404b84e6418411c404983fa11ca01ac51903da0dda018c0d30e2100b6013854b0cd2185a013c007132a014c437854b0a5e157c2b1918706ea19b430484d2800f00040038117082e054c013812b009a00b4018803502d2012499b87cd06920f140c4966f03021c5c951869308ed0126000802d004e04ac2aa841702a605b402481810e3e5d6417f404980021554013812b013e001c0fe8116806b00040188027025602940038117082e054c2c391212a6a114c1e2816d2bde0602018c001000e045c0188169082e054c013812b014a161c22981810e2e11d40388173096200d43da81512bf60b9201ac001000e045c38b807102e6139c8f540318002001c038817308ea00b4013812b0aaa105c0a981f3006a0624018804b256a18741e2817d018e05b402780490301013e2aa949b0e3e1f942cc820280970004013812b006a00c40c4800700e205cc23a81f30c7e00b42aa841702a6012c0be80490302547c02740498002045c38b92f7127e20ec04883d302da4cdc1e284b100921182025c001006a001c038817308ea18fc08b802d004e04ac2aa841702a651e42df804f00960602027d49b2eb24b0201ac001000e01c40b9847503e618fc08b84e7004e04ac2aa81a52bee012c0c080b9047500c62e392b500ad00b6000802d0302105c0a9819b03c646d2016c001005a0f140038117065a05b426485c70aaa027430e402d80021554013812b065a05b404f841702a64edc89092b5207a06240b485c70d96011c0cd88a929b20652013c007015600c2003c001004e05b40038827005a03b4058812a800f0004013816d064a03b40958007006a5be41e240358d265bfc09140078002001c0c480ed0256009c0b6802d1d0a27843758035009e11d40b4809504ae2094433880b04da0194017829f004a12ec19f82e5088611b49fd88f904620a0c000802702da03b4095809504da05f404c933a80cb0004003818901da04ac013816d005a3a144f086eb006a013c3da871300ca0ecc05040998a6e048c04c40a18e26586a032c051064a55cc16c877b21ae2002027c00102d20254076812b000e062412b882310761ed438980411016009c0b6802d00a20c9422c814f08ce0d0c8ec850506ae0cec19e800f053e0a9c221879d05b212b41e8820f026204e4172817f030e1da422788a12c5900d6000802702da2784076812b0dd6001c0c4802d1d0a4c643df83c508ea0004389802702da0c948ec83570686202c19d829f0d5655ca003c00110162784013816d064a001c23a834303f65692003c00113c2001c0b487bf234e1bac0008713004e05b4192969e800f0004405804f05ca009c0b6802d064a03b4095841702a600d420984110c5a001c93484750892019419e96a706ae08c484687e909ba0dd484c9212806b18b4000880b009e0b94013816d000e0004050822108ea202c02782e513c2009c0b6802d064a03b40958095082e11640a781530152425c2248065067e5a9c00782a7055208cc11b81c30c4e18a405f8035249a107c1f0882b268e1d0434987bd0dd500d6000802702da0144076812b012a09b409e80352676051429b823d02460f1205fca9704f20ecc54640a9800211d41728051082e054c0a19603249a170401a40a18002202c02782e5004e05b4016832501da04ac04a800724d211d484b844900ca2e34b538bbb04f20ecc91c400780020c9420b8153053e0ab419f80070a49013e000802702da014420b8153015218cc1049361022a068a016c00101da04ac04a841702a607a40eb81ef03e20624172847502d218cc1a18110804f00b44058026805b0004076812b104e4e2a013c00120de2784076812b004e0f1434e8043005a013c05e8474809f0004076812b004e0f1434e9319031202540f8974b034a010c059881f20a2013c2e380a12c1a0b94282828f00020254076812b03e2105c0a9810b02260eec0d49459063a0e9c2218231094500b600080ed0256010c01383c520de278434e80bd0002) (q (ReplayFast.packedGroup 6 0x184406c860d0c1e0394073801d002e09b41ff891f11be01d48ad806080eb101420888ff10ca019c1a78c7f1696308403f83f080c309b41ff891d10ae00ac072801700c203d425984b9070a3282030c0250012184413683ff124a432c06c80e5003a058c03a8b5a805709647fa80250012184406c860d0c1e039400e80df04da0d5c941807722b600ac1fc816300c21e545b08b5b07fe249486580759246119c1aa8b4a80c325bc4b8892121960ffc02fcb59282e119c1aa8b468057130c02f885b10be21744b48877124a23241ff807500c21e441738b611976330c1c8802a80eb25a492084f3066e107c3ca8caf19760f0403a84f1198e0e543628cc880eb1e140614061989a0f5459f405f898603d2004c00901ca01d2004c4ff04b23fd42cd80a70a92187402f83690c6e002496f405f835a152427f82591fea166c2b183752a7a1f849fb88ff24ba0bbc17d86d6804b017c07380e50c361524012405f802e096433787e90b3619b431a863701ca513c00e8ff501be029c0cc93f7034206b403b811d11fe31e443280d9062201842a4925d0dad00760738097013617b402f809b003a005c053860f0d5602741e78757010a1814368409d84b2024c1ba87e10b36158ca9e85650d564cdc04d801d0c2218347fa849f05c65a0cb7a86b90e261fcc20e862b08ea0a848b1829481372f6404bc0e5004901d6073802580ce0f5a00ec25901ca039c06f80d90b3619b42b193bd01260f5a00bc02301ce00943f582591fea01d400e84ff002d009612c8ff500ea007496f86370c6a039c00bc017004901d648280e701ca019c19783cd07d6256431c82eb022a11d200ec0e501ce019c1eb825909fe17640118ff52c324a0c1bf93f7003a4d642b18958803b3fd400e925d098a127a011c03108dd005e03a8017004609647fa859b035a025c237816a812f1fb436683750c2602d2012c025002e4974b13926b093d01e6a1d869d12da23841fd4007820a001c080406b8b162002031c565012d00c60428db7010a01ac0508db10a9e16042b38031081a100420783cf0136027401086d1066e0b14167807901a2018c4838d1480c7021403585810afe028404d8031081a10042a7809d00420cdc36882d3081e159c1e782c500f2039c14880ad00c61a4c1808045010a01ac0508db100624c845de88271046171c4f08819234a41840be808119e502b66d883c91af637ac6818255035502861c780e9036e037204ec757081a1af404dc0850b02159401880eb02ea025e3f283aa806302142c9840d01f6154407185b7012e00c4b344097812e0b1a04cc0fd0135024e355805f25c5022e2c9859b009d02261b3824102960ec2039c0291ced001e070800680a316046db404daea6013a025c0ef000d01263aa8746806b0b8c43e40318b661594045402781d6009c04e850725ee0282013d1f3004d00be2be8098804f200461b809c80070ac400380d700960ac4003806f004e000c1318639093600bc08c80e10b3601bc64a86712b362192017c61127b5000e02580030126046c158400385420ac400381190562076c00180270bea12dc0568823104a20ec83d82cd0562009c2fa85c7224e013415a40038562001c07082930562001c02582a1004e09b44f983d70bea44840498003006a0ad402582b1000e01bcb5f804880070ac4003800304c63fd2001c04b0562001c4f983d70a96000c23a802f0d56499c2b18051069a01bc070826309364e5c1c2886500620bd4a3482df091a0732017c2b1000e27cc1eb854b253e0ac40038261000611d422a89f307ae009c02885630a5607440e6802f065a51a2025c2b1000e012c06b82a0809b04b413b914c8097012c158826d000e27cc1eb80270bea448428c85c7075e02c4412907b19822fc4174404b8562001c037826d13e60f5c89083f3004e17d428c804b104620ec02696190082171c03982d5229a05f464a912108f6066c4544073856209b400389f307ae44842a58053004e17d428c804b104620ec412907b009a01042e380730e2602248a693f504ee04b2044c00700de58641f98487074501ce158826d000e27cc1eb9121004e17d428c8943009501361588cc1000d012602080270b8e02cc4138823101620ec8a68133016e0b72001c2b1000e009c00189f30bda0f5a001c1250005011e99b83d68007119c0038003008e01bc070804909320f5a025c0b32a7201041d74047800e0384233826d048209cc12581ed09ce035c117823f2512209c89b804b00a6152c0238355171d011e2cd806f01c2011c0518cf1022e477a023c59b060210ec1cc81210a1d000e00180470be2009c026844103de010c0598827101641bc4f093a307ae1a7405e404d8006011c2f88027009a036c2f88027009a019c9d183d6808f041c039804700060134033808880e7041c0394047820e013415984670252011cb6783ed086a200439381bc808f04c40018107075a0f4c220804708ce09b409582250942209c45e81eb09061ed4837863302520134053848b092206f42ce868306de0f5a098c129020e0134098837d037904c608384df04da04a41d683d3009a04c463281bd050209e43938b4317f20ef40b794cc8257041c1d683d303d6000c159812b171604c6159846706a504ae23396cf1aba1982094c10704da0422083c11b00070acc233826d0562) (ReplayFast.packedGroup 6 0x1a025c263000d00ce12e8006805f034c003402980223aea010c597000d00660088406802b209c15d88228023000400840138062199a008c013002a006405580110e3900661c780150cce115a00ac0e9000d004e00380e90542036c0034011811a001a007c00701c60022006c0a7000f001c007804f001a532c2e381a50a9e311c39580fb01f20134065944d00622ef434982470336109417c84cd2639001e008804d009e00c400385950e42004c2b29471000205ec07f40138022001ca5f804e80230054062400d801a0054008807100ae013c03d801317960082008c04f111e013c395804f001a154c0178029019200642c9801501f616dc2b3918300620084008402f80ca013a014c04b001b013c00680010062153c0ba803302f500862c992050e56153c1c491a12a3e582c9b984d68033013c0fb80ef019500567fb804e802700a4054400d809e164c003800d0e5e45dc062400daea60062003c0c100c2000404a804d000203fc0268001000e02443958009009a032c01c93ff104e27841938013024614dc006939320cd003600680a480271cac017400d809a032c00681b7024614dc19391d9002600841c6801518f10186026800f009e033c39580cb00321a74289938b177a209c40f87310b9e17244f0906f0dce1bacac987b50f6e192432288a50de61a24493896712d620041d98c8a805f153c017400f809a003c1368061000e0196395802e80c3153c2a480ec801f000404f888f017d0036067804d0196002401c91890e2e458c8b4882710461eec3db89e1226e41bc40c883b0dce01fc007937722a654b41848697073a0d8c032800d056e002c5e6808108560184035807c80c3462441391370e2e54b41848823103200e4040842b179a0e741b189e126ee458c27688c711be0fea006c039084201840f8806b218a01b444989271536172c087800c80cb040c44780f080c3108427688c71186443c54d806100020192030c8a129924ada007c0cf0e2e013406580092312209c4f086e710162534030800f0d0e4192030c7830f0a0d7c37e400f819e013406587170eca01341c7800f04da03fa007c00f019e1c5c02680cb0012462441389e10dce202c89b803922d21eec8b1942d096a0184456890d00e501fe1b08305073901ce310835f285a54dc8eb869f09da07942e488c90bbe24841ff4061819e1c5c02680cb0012462441389e10dce253489b803922d22614499835f00c1003e067804d0196002438b91632312209c405958b226e00e48b487b70f76204c47588c3115e003a036c4e9100a01ae0c1952680c31c5c1cf909f0739003e1af942d20ca1d94a9b84b523ae003c153806d09d9006600080fe8013002400c8e14803b099c57140198002391c001854f003a39540008e470006223c7329321104a219c41389e10b260714004801d01fe1cac2db806300e607c400c8bbd0b8e017e8d2817d2ba21baa00cc0011c8e000c2c9872b0b6e158c02a8009003a03fc0228031038a018c03981f12306223c73286930d3a21f44f882e3004e006472840258e4a0092022c59304d21fa43384027880a10ecb34402580c6447a00ec0c70002391c074800280135d4c15840018012000404c80248003002401580cb003a017c8678061001202ac00080b92512209c4f08026800300040049287019d00060228025003a002438b940b0e5600040fb91550f6a25dc052400183660024000850700d5017e02f80090199017e02f8074805f00bcb9d405f8012009407980cb2312209c4f080270012009403f80f301964624412907b003a0794312805f006206842a78c472956171cba5865501221efc05280eb017501fe00e8625001209b403a807f021a00ac065918918d625cc4138823097e278441d8085004f0184012801d00121cac0134085a8ae057c00b881d07fd01fe00480c880eb009407c8009018d0186447802480bf03f4012402b8012013200ec01d1fee0096004804e803b0024062401782c603d2004c01704da002467a838f003a03641a7401780121004206801d01be09b467a838f066e102c00b838501ce116c248808f0435002601280e7003a09647fa801701be166c136860d01ca0024308860f01b200ac02f80610f2a25b44b7897111c2248486583ff181e2cc403383f100fe2fd49208085187230345ff835508ce123c03a409784b61072042c50b074a23fa03ac4ed096a302a030c259003a039401580d9069e300a02fc0d904da107c02f83ff123e25a446f8061166e01d4217842b22b60cdc6224061886251f4a1d878f086610b4599875f16522cac59683ef1671017e5988433182500ae12c8ff50b360094004861101b2183430780e501ce007400b826d0056107c1fb83f901ea216c42f896911be24941ff805f0a0e456c9878075069651f4632405f80be32ec2198b5880bf10ac2168b6080570094004861101b2039400e826d00561e544b2896f12e2215c857892121960ffc030805f02c603d407b84b3098e12fc25c81b3197a439c65a406181b209b4285850705324c3c1a58c65168e2e4c0938163031500ae01582591fea166c01280090c22036430780e501ce007400b826d00c2329c0428cbb0a0e0d2c645408596c2058c25c80f510b6217442388df1192062c03a9417023e119c6ae8caf08d2588c65b406184b23fd42cd80250012))) (q (q (ReplayFast.packedGroup 6 0x20043ff87a3001a069c00e800f0026139c08f8015007a10dc1408b55184a2d8a003c4df006e137c006802b000e15e400e800f0026139c028811f0f46008426d802700660e540188ca718b6309465f8c9a8063003408f801d050200c462f8b41184a052462a4033801a047c013801d09ce014401e82810062047c6498b49184a05246344031806a00c413684a7245608ac019854f13e100f600e84e7199230946568cbf1911009e00e8027197e00f45cb827f191100f600e8395171209fc62d4027803a139c01e8395004e3094653827f1751009e013801c807b007401e8c25195a09fc5d9403d807a0072010c4df001a00ac0039677006200843f480a6807b2f9c13f8cc8804f326c13f8b9e800f59dc007802105de00dc2a78027012a00bc003402b8af2003c00984df2cee1ffc3d1801509b200a4017801d04fe09e401e800d006200ac04a808f05ea4d0201ec02f16de0e5c5b2403b806a00ea00ac035003a003c00984df002a09fc1c9804f0077129c915887c805700741408279166a0e5c5944029805200ac1cb8039805e3042015c02f17e900a60068031003a137c13a827100564d0403b82f5011e2dfc1cb8bda802b00541cb83951855005665283911895003600e84df001e00443958015006e200401a87a32e5e158c2a7872b04da00943f48055003e1a4c3b987d1001a171c8d294cd007a01c2006c03f0a52235446c90a10e6200348c48e8a801b06148c682571d36011c025800d03da4d2200fc0350a9e00c4447802900920bca00ac88f1eae00d400a8059003a003c01c80af10462064412907b00b6223c1368011027e13a4271883b003e00ec1cb830124ae21f201dc06b00760174040405b8e56137cb0d805a80bb01a46ec807c80b700d4447801d04da004409f800f02fa061414091a5052e3d6a02cc88f00223b2a00fd58f1a890076000871d001e0074008801e803b003c02c84df003a223c8c4882713c21cac40087b528ba46d47e2401d803a003a02cc013001e01ba027c04f0f4e0e5c0a6404f983e30541ca8c1a808f3b5401ac035008e223c2f685830bba152426a80011b120cc2023c05f008e15fc1eb4047ae5e0f5a01acff7006a09b4021c01100c900ee36f8086806b01d4008800f000601cc0268041015e0044007807300060134020806707ae014c2c1806f104e01b4298923b0d2620fc127402b96b22d7c1cb8b3e803f223c753801d00023aa200ec0132642209c4f0972f0ac616c48c1801d000200c401280451f9641849bb8693006a3e9a008d753002200ac38e4011aea6019c1eb80110b0a007c2a49379236a4684a6790950222063a008d75300ce0f5c2c2800300de00ec0c2804f0e2e024c008403b808e5d4c001806707ae016401d806f0ef20b0a01dc00300de08e4021871706be00ec1ce888b111a21fc40c90ff20c90166001806f061208e4021807f00b6161402c800300de07b42a48531299e1a4c2e3906100ba24fa03fc003008600ec11c858500b201bc29b93790a62533c12586930b8e07b4830893b127e41fc41d87a520c9016e9bc824a808f5d4c0338046801b124c0e5400780b6003426c8007022602a404e87070da101ee032807280f32d245a28397167501ce001843880e301ec0d8406580f6026a013c07b00c90026013800880db152c00440618aaa0022029c0530011015e02b800880bf3fdc03340118112004202ac08b00a900b631f802c803b022c00e404f81120ec2026c08906d5010e04482408053187436d843f0da2185c0b89044804f015c0514019811648142b180450a9e1cac00087e10fee00dc3e280270119004e00a803f00de013402180290032021403f9401104e208c41289e12112219c00985290b8e01bc026807f03e21cac02f4013802a1a74027869300da01bc0108013013e481443e8563008a0b8a00cc01900e500a603797530051006600c808500873fdc0374019800200542e8863f023e00fc037802100fe06140f680192ea618e402580292802208c41d8133021602c40e8872b240a08bc32d812e8033000403f806f002a5d4c04880292c3a4c5ca20401580e2223c037400b80160024030808880170224447800b016a01347df400b816a002c0448c530612010c44780211f26075c0598827104644dc40c80870a6e535438983a10706020a005c30900f6010c1598089111e047c0188097016e50040f888271046209400a91d520de206483d86930a6e561415f800b056e1dbc05c8dd90d2e01e41fd887d0e56237447080a5003227c444a81bb083e069c21d952b09ce2d6a05cc309012e022405b940100861a7400a40b7911e406c05ac69d2a81025e044888f2a821a740008fbe8113025c000871d000601bc04482a12e3a5c7c34987a10549025e03383d68113019c9db83d6802300440444007812e001a00ec01d000d018e0318006808b01140034025804a001a058d6df000d02b60b0800681530044432401f803e001a053c8ff000d02960089240814333040034067800e0044033409fab96001a006c00d0671027600682c481370044084409981aa001a04ac0d1000d01de03b8006812300447c1408f801a04f2046c0110a1d0216008900280ff00447d7407380223d22038c0111ff101be008829280db00446da406580220cda030c0e3000d015e0378006809f00447ea404d81ce) (ReplayFast.packedGroup 4 0x20ec056809906ae0e7c3898017001200547b7810d02be04cc1eb85c700a601b4297871700c6119200ac007006a00040068003060e0224016804d008202cc413913700ae207c82880ad00de022c04c8357002a0e7a00bc007006a00040068003060e0224016804d008202ac0598827226e015c40f9051015a01bc045809906ae0e7c113801581421c5c2324009800e00d40be8001001a000c02b8307009a022401680410166207c82880ad104e44dc037808b01320d5c1cc8301002a3dbc058801b00c2002200ac007006a0004006800300ae0c1c0268089005a0104059881f20a202b4413913700de022c04c8357073210bc3128c6b22f254a425f8017031a216a006c0ab00020192003c01d04da001c0218002800f1cac006800f023e007426f801309ce001c0d387ff10021e8c0108395004e005421b80290502329c6128c9a80532d446128b4c804f0034007801300420e5c26f800710021ffc3d181a7003a139cb3b811f004e00a413f8279005e00ac58e803b00f100ae21b8c25005500be0178b36805700bc5954029804e00340d38403003a139c08f802916c210dc6128b52804f100c00e84e7001a047c1408275005210dc0178c13184a301a010c00d000e069c00e8021004e0a0413a8038804f00745af8279005e2cd2010c4df000e)) (q (ReplayFast.packedGroup 3 0x1401396690d16008c202802b06b201c2008c00d002200940098ed70ef23ac200bd189104e44dc00b4007800e004a00dc5c702fa00a2003c011008e46244139137000e006c00fc00d0049005e38b82c1002e1a4c18080268007007c0014007800e22e2007c00f0005006600c80028047008cb09402d808a000a012c0250005001600280028057008c0b24029a34a000a013c87d0005008601182e2803b5cbc00140098012407200dc0352051005e00383a0802b1cac001400d8a9e000a004c88f00070004001801100f5000e01a80070002022c0378089001a015c0018307009a00b402080b3104e207c411913720a2) (ReplayFast.packedGroup 2 0xf0002000c0098017001a0094004400380260004002800d004a005c0018feb0016006c88a4005803e00040098003013e0d6400e8017003238142b18023005a00840134003802600040038015003a005c7b08563263200b43498002800300040068015003a00942b191830032015401680110042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42701 : (runProg 6 (evenMask 217) (s42701,get4 s42701 0) p42701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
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
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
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
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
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
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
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
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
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
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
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
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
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
  have good : Claims4 f s42701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R (R Z7652 u35 35) u99 99),(R u1 Z3 1)⟩,⟨Z700,Z4220,Z700,Z700⟩,⟨(R u91 Z1378 91),(R Z5216 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2168,(R (R Z6594 u35 35) u99 99),Z2168,Z2168⟩⟩,⟨⟨(R Z162 u8 8),Z3521,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z796,Z4448,Z796,Z796⟩,⟨(R Z1525 u22 22),(R Z5471 u22 22),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6901,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z401 72),Z3715,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z989,Z4690,Z989,Z989⟩,⟨Z1644,Z6058,Z1644,Z1644⟩,⟨(R Z2830 u53 53),Z7089,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨Z567,Z3880,Z567,Z567⟩,⟨Z1194,Z5084,Z1194,Z1194⟩,⟨(R u101 Z1935 101),(R (R Z6314 u35 35) u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7332,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3373,Z7746,(R u65 Z24 65)⟩,⟨Z716,Z4276,Z716,Z716⟩,⟨(R u27 Z1395 27),(R (R Z5324 u22 22) u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2281 37),Z6742,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R u72 Z186 72),Z3574,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u1 Z833 1),Z4500,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1543,(R Z5539 u124 124),Z1543,Z1543⟩,⟨(R u116 Z2570 116),Z6930,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z462,Z3762,Z462,Z462⟩,⟨(R u116 Z1025 116),Z4910,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1726,Z6126,Z1726,Z1726⟩,⟨(R u116 Z2891 116),Z7146,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u108 Z604 108),Z4080,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5104,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2016,Z6377,Z2016,Z2016⟩,⟨(R u57 Z3118 57),Z7371,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z745,(R Z4328 u22 22),Z745,Z745⟩,⟨(R Z1446 u124 124),Z5361,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2330,Z6779,Z2330,Z2330⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z910,(R Z4564 u112 112),Z910,Z910⟩,⟨(R u27 Z1566 27),(R Z5770 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2676 116),Z6980,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z489,Z3814,Z489,Z489⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R Z4952 u22 22),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6186,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2929 57),(R (R Z7206 u35 35) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4131 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5135 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2100 121),Z6493,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3181 u64 64),Z7445,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3469,Z87,Z87⟩,⟨Z764,Z4384,Z764,Z764⟩,⟨Z1496,(R Z5431 u22 22),Z1496,Z1496⟩,⟨(R Z2378 u112 112),Z6833,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨(R u72 Z385 72),Z3656,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z934,Z4644,Z934,Z934⟩,⟨Z1608,(R (R Z5994 u35 35) u99 99),Z1608,Z1608⟩,⟨(R (R Z2748 u85 85) u118 118),(R (R Z7044 u35 35) u99 99),(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,⟨Z1155,(R (R Z5039 u112 112) u124 124),Z1155,Z1155⟩,⟨(R u101 Z1890 101),Z6248,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2948 57),(R (R Z7263 u35 35) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z678,Z4170,Z678,Z678⟩,⟨Z1347,(R Z5177 u112 112),Z1347,Z1347⟩,⟨(R u108 Z2144 108),Z6540,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u128 (R u111 Z3240 111) 128),(R (R Z7522 u35 35) u99 99),(R u128 (R u111 Z3240 111) 128),(R u128 (R u111 Z3240 111) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3322,Z7665,(R u1 Z9 1)⟩,⟨Z704,Z4236,Z704,Z704⟩,⟨(R u91 Z1382 91),Z5247,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6607,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩⟩,⟨⟨(R Z167 u8 8),Z3545,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z803 u8 8),Z4464,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1529,(R (R Z5490 u22 22) u112 112),Z1529,Z1529⟩,⟨(R Z2511 u53 53),Z6907,(R Z2511 u53 53),(R Z2511 u53 53)⟩⟩,⟨⟨(R u72 Z405 72),Z3722,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1001,Z4704,Z1001,Z1001⟩,⟨(R u128 Z1650 128),(R (R Z6066 u35 35) u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2853,Z7112,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u44 44),Z3884,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1198 u85 85),(R Z5088 u22 22),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1957 u118 118),Z6318,(R Z1957 u118 118),(R Z1957 u118 118)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7341,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R (R Z7785 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z720,Z4292,Z720,Z720⟩,⟨(R u27 Z1399 27),Z5329,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),Z6754,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3579,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4516,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1548,(R Z5591 u112 112),Z1548,Z1548⟩,⟨(R u116 Z2582 116),(R (R Z6937 u35 35) u99 99),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z472,Z3776,Z472,Z472⟩,⟨Z1029,Z4921,Z1029,Z1029⟩,⟨(R Z1737 u38 38),(R (R Z6134 u35 35) u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2895,Z7176,Z2895,Z2895⟩⟩,⟨⟨Z608,Z4098,Z608,Z608⟩,⟨(R u72 Z1235 72),(R Z5112 u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6394,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z3138 121),Z7403,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z749 u47 47),(R Z4346 u22 22),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u21 Z1455 21),Z5372,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2341,Z6785,Z2341,Z2341⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3618,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z918,(R Z4580 u124 124),Z918,Z918⟩,⟨(R u91 Z1580 91),(R (R Z5847 u112 112) u124 124),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2685 116),Z6990,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z497,Z3820,Z497,Z497⟩,⟨Z1138,(R Z4962 u22 22),Z1138,Z1138⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6196,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2933 121),(R (R Z7229 u35 35) u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z665,Z4140,Z665,Z665⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5144,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2122,(R (R Z6498 u35 35) u99 99),Z2122,Z2122⟩,⟨(R u128 Z3196 128),(R (R Z7455 u35 35) u99 99),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3475,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u111 Z770 111),Z4400,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1501,(R Z5439 u22 22),Z1501,Z1501⟩,⟨(R u111 Z2427 111),Z6842,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨(R u72 Z389 72),Z3666,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u27 Z945 27),(R Z4660 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1623,Z5998,Z1623,Z1623⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z7057,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z529 27),Z3860,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u21 Z1161 21),Z5059,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1894 101),(R (R Z6257 u35 35) u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2952 57),Z7295,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z682,(R Z4178 u124 124),Z682,Z682⟩,⟨Z1352,Z5188,Z1352,Z1352⟩,⟨Z2150,Z6561,Z2150,Z2150⟩,⟨(R u128 (R u111 Z3247 111) 128),(R (R Z7533 u35 35) u99 99),(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,Z7695,(R u1 Z16 1)⟩,⟨Z708,Z4248,Z708,Z708⟩,⟨(R u91 Z1387 91),(R Z5294 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z6667,(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨Z175,Z3551,Z175,Z175⟩,⟨Z809,Z4476,Z809,Z809⟩,⟨Z1535,(R Z5497 u22 22),Z1535,Z1535⟩,⟨Z2537,Z6915,Z2537,Z2537⟩⟩,⟨⟨(R u1 Z417 1),Z3743,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1012 u52 52),Z4716,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1659,Z6072,Z1659,Z1659⟩,⟨Z2858,Z7122,Z2858,Z2858⟩⟩,⟨⟨Z592,Z4052,Z592,Z592⟩,⟨Z1206,(R Z5093 u22 22),Z1206,Z1206⟩,⟨(R u37 Z1974 37),Z6358,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7351,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z724,Z4307,Z724,Z724⟩,⟨(R u27 Z1403 27),Z5341,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6762,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3595,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z878 u85 85),Z4532,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1552,(R Z5644 u124 124),Z1552,Z1552⟩,⟨Z2594,(R (R Z6950 u35 35) u99 99),Z2594,Z2594⟩⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,⟨(R u116 Z1033 116),(R Z4930 u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨(R u57 Z2914 57),Z7180,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z612,(R Z4112 u124 124),Z612,Z612⟩,⟨(R u72 Z1239 72),Z5116,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u72 Z2050 72),(R (R Z6458 u35 35) u99 99),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u121 Z3150 121),Z7426,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u111 Z754 111),(R Z4356 u22 22),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u21 Z1467 21),(R Z5416 u124 124),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2351 u38 38),Z6804,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u72 Z332 72),Z3633,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z924,Z4600,Z924,Z924⟩,⟨(R u91 Z1590 91),Z5966,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6999,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z501,Z3828,Z501,Z501⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z4976 u124 124),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u108 Z1862 108),(R (R Z6200 u35 35) u99 99),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2939 121),(R (R Z7239 u35 35) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z670,Z4150,Z670,Z670⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨Z2135,Z6512,Z2135,Z2135⟩,⟨(R Z3209 u118 118),Z7477,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z780,(R Z4412 u124 124),Z780,Z780⟩,⟨Z1507,(R Z5448 u22 22),Z1507,Z1507⟩,⟨(R (R u111 Z2432 111) u112 112),(R (R Z6854 u35 35) u99 99),(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨(R u72 Z393 72),Z3690,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u91 Z970 91),Z4674,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1631 u64 64),Z6008,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2811,Z7066,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z548 91),Z3864,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1168,(R Z5070 u124 124),Z1168,Z1168⟩,⟨(R u101 Z1898 101),Z6262,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2956 57),Z7299,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z686,Z4188,Z686,Z686⟩,⟨Z1356,(R Z5193 u22 22),Z1356,Z1356⟩,⟨(R u108 Z2156 108),(R (R Z6570 u35 35) u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u128 Z3294 128),Z7555,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R (R Z7733 u35 35) u99 99),(R u65 Z20 65)⟩,⟨Z712,Z4260,Z712,Z712⟩,⟨(R u91 Z1391 91),(R Z5315 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6725,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩⟩,⟨⟨(R u72 Z180 72),Z3568,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u72 Z817 72),(R Z4488 u112 112),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1539,(R Z5508 u22 22),Z1539,Z1539⟩,⟨(R u54 Z2558 54),Z6922,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6102,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2869,Z7135,Z2869,Z2869⟩⟩,⟨⟨(R u108 Z598 108),(R Z4064 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5099 u22 22) u124 124),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z6366 u35 35) u99 99),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u57 Z3106 57),Z7360,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z729,(R Z4316 u22 22),Z729,Z729⟩,⟨(R u91 Z1423 91),Z5351,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z6770 u35 35) u99 99),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨(R u72 Z288 72),Z3601,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z905 u22 22),(R Z4544 u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u27 Z1559 27),Z5703,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2624 116),Z6972,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z484,Z3792,Z484,Z484⟩,⟨(R u21 Z1053 21),Z4935,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1831,Z6148,Z1831,Z1831⟩,⟨(R u57 Z2923 57),Z7192,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z634,Z4124,Z634,Z634⟩,⟨(R u72 Z1246 72),Z5129,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u57 Z2067 57),Z6471,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u54 Z3167 54),(R (R Z7435 u35 35) u99 99),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u111 Z759 111),(R Z4368 u22 22),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1483,(R Z5422 u22 22),Z1483,Z1483⟩,⟨Z2374,Z6823,Z2374,Z2374⟩⟩,⟨⟨(R u72 Z381 72),Z3641,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z930,Z4616,Z930,Z930⟩,⟨(R u91 Z1597 91),Z5989,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7010,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z508,Z3835,Z508,Z508⟩,⟨(R u21 Z1149 21),(R Z5005 u112 112),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1879 37),Z6210,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2944 121),Z7249,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,(R Z4162 u112 112),Z674,Z674⟩,⟨Z1331,(R Z5169 u124 124),Z1331,Z1331⟩,⟨(R Z2139 u44 44),(R (R Z6535 u35 35) u99 99),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7506,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3512,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z787,Z4432,Z787,Z787⟩,⟨Z1516,(R (R Z5457 u22 22) u112 112),Z1516,Z1516⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6892 u35 35) u99 99),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z397 72),Z3697,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u91 Z979 91),(R Z4682 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1636 128),Z6038,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2824,Z7076,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3874,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1182,Z5076,Z1182,Z1182⟩,⟨(R u101 Z1903 101),Z6294,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2980 121),(R (R Z7311 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z690,Z4204,Z690,Z690⟩,⟨(R u27 Z1365 27),(R Z5209 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2160,(R (R Z6578 u35 35) u99 99),Z2160,Z2160⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7643 u35 35) u99 99),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R (R Z7654 u35 35) u99 99),(R u1 Z5 1)⟩,⟨Z701,(R Z4228 u112 112),Z701,Z701⟩,⟨(R u91 Z1379 91),(R (R Z5219 u22 22) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,(R (R Z6595 u35 35) u99 99),Z2170,Z2170⟩⟩,⟨⟨(R Z163 u8 8),Z3524,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z798 u8 8),Z4452,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1526 u22 22),(R (R Z5474 u22 22) u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2488,Z6902,Z2488,Z2488⟩⟩,⟨⟨(R u72 Z402 72),Z3716,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z992,Z4692,Z992,Z992⟩,⟨Z1646,Z6062,Z1646,Z1646⟩,⟨Z2839,Z7108,Z2839,Z2839⟩⟩,⟨⟨Z570,Z3881,Z570,Z570⟩,⟨(R Z1195 u85 85),(R Z5085 u124 124),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1936 101),(R (R Z6315 u35 35) u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7334 u35 35) u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,Z7757,(R u65 Z25 65)⟩,⟨Z717,Z4280,Z717,Z717⟩,⟨(R u27 Z1396 27),(R Z5326 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2284 37),Z6748,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨Z191,Z3575,Z191,Z191⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4504 u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1544,Z5547,Z1544,Z1544⟩,⟨(R u116 Z2571 116),Z6934,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z463,Z3763,Z463,Z463⟩,⟨Z1026,Z4911,Z1026,Z1026⟩,⟨(R Z1733 u38 38),Z6130,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2892 116),Z7150,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,⟨(R u72 Z1230 72),Z5106,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2019,Z6378,Z2019,Z2019⟩,⟨(R u121 Z3132 121),Z7375,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z746 u47 47),(R Z4332 u22 22),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨Z2332,Z6781,Z2332,Z2332⟩⟩,⟨⟨Z317,Z3614,Z317,Z317⟩,⟨Z911,Z4568,Z911,Z911⟩,⟨(R u27 Z1570 27),(R (R Z5771 u112 112) u124 124),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2679 116),Z6982,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z491,Z3816,Z491,Z491⟩,⟨Z1132,(R Z4953 u22 22),Z1132,Z1132⟩,⟨(R u108 Z1855 108),Z6190,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2930 121),Z7207,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4132 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5136,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),Z6494,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u128 Z3187 128),Z7447,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨(R u111 Z765 111),Z4388,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R Z1498 u85 85),(R Z5432 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2379 u112 112),Z6837,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨(R u72 Z386 72),Z3658,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z935,(R Z4650 u112 112),Z935,Z935⟩,⟨Z1614,(R (R Z5995 u35 35) u99 99),Z1614,Z1614⟩,⟨(R u54 Z2764 54),Z7045,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u27 Z518 27),Z3854,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1157,(R Z5051 u124 124),Z1157,Z1157⟩,⟨(R u101 Z1891 101),Z6250,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2949 57),Z7266,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z679,Z4172,Z679,Z679⟩,⟨Z1348,(R Z5180 u124 124),Z1348,Z1348⟩,⟨(R u108 Z2145 108),Z6545,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u128 Z3241 128),Z7523,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3326,Z7676,(R u1 Z10 1)⟩,⟨Z705,Z4238,Z705,Z705⟩,⟨(R u91 Z1383 91),(R Z5251 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2200 108),Z6608,(R u108 Z2200 108),(R u108 Z2200 108)⟩⟩,⟨⟨(R u72 Z172 72),Z3546,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u72 Z805 72),Z4468,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1530,(R (R (R Z5491 u22 22) u112 112) u124 124),Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R (R Z6908 u35 35) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z406,Z3737,Z406,Z406⟩,⟨Z1003,Z4708,Z1003,Z1003⟩,⟨(R u128 Z1651 128),(R (R Z6067 u35 35) u99 99),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2855,Z7116,Z2855,Z2855⟩⟩,⟨⟨(R Z588 u44 44),Z3885,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1199,(R Z5089 u22 22),Z1199,Z1199⟩,⟨Z1958,Z6319,Z1958,Z1958⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7343,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z7806,(R u65 Z29 65)⟩,⟨Z721,Z4296,Z721,Z721⟩,⟨(R u27 Z1400 27),(R Z5333 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2299 u47 47),(R (R Z6755 u35 35) u99 99),(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨(R u65 Z859 65),Z4520,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z5602,Z1549,Z1549⟩,⟨(R u116 Z2583 116),Z6938,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z473,Z3778,Z473,Z473⟩,⟨(R u116 Z1030 116),Z4924,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1755,(R (R Z6135 u35 35) u99 99),Z1755,Z1755⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7177,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u108 Z609 108),Z4100,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1236,Z5113,Z1236,Z1236⟩,⟨(R (R Z2034 u8 8) u38 38),Z6454,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z3142 121),Z7405,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z751,(R Z4348 u22 22),Z751,Z751⟩,⟨(R u21 Z1456 21),(R Z5399 u112 112),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2342,(R (R Z6797 u35 35) u99 99),Z2342,Z2342⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3619,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z920,Z4584,Z920,Z920⟩,⟨(R u91 Z1584 91),Z5954,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2686 116),(R (R Z6992 u35 35) u99 99),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z498,Z3823,Z498,Z498⟩,⟨(R Z1142 u85 85),(R (R Z4963 u22 22) u124 124),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1859 108),(R (R Z6197 u35 35) u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2934 121),Z7230,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z666,Z4142,Z666,Z666⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5146,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2124,(R (R Z6499 u35 35) u99 99),Z2124,Z2124⟩,⟨(R u128 Z3197 128),(R (R Z7459 u35 35) u99 99),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z771,Z4404,Z771,Z771⟩,⟨Z1503,(R Z5441 u22 22),Z1503,Z1503⟩,⟨(R (R u111 Z2429 111) u112 112),Z6846,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨(R u72 Z390 72),Z3668,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u27 Z954 27),(R (R Z4664 u112 112) u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1628 u64 64),Z5999,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7058,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z531 27),Z3861,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1162 21),Z5061,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1895 101),(R (R Z6258 u35 35) u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2953 57),Z7296,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z683,(R Z4180 u124 124),Z683,Z683⟩,⟨Z1353,Z5189,Z1353,Z1353⟩,⟨Z2152,Z6562,Z2152,Z2152⟩,⟨(R u111 Z3251 111),(R (R Z7537 u35 35) u99 99),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R (R Z7697 u35 35) u99 99),(R u1 Z17 1)⟩,⟨Z709,Z4252,Z709,Z709⟩,⟨(R u91 Z1388 91),(R (R Z5295 u112 112) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),Z6721,(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩,⟨⟨Z176,Z3563,Z176,Z176⟩,⟨(R u72 Z811 72),Z4480,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1536,(R (R Z5503 u22 22) u124 124),Z1536,Z1536⟩,⟨Z2541,Z6917,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z434 65),Z3745,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1013 u52 52),Z4720,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6078,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2859,(R (R Z7128 u35 35) u99 99),Z2859,Z2859⟩⟩,⟨⟨Z593,Z4056,Z593,Z593⟩,⟨Z1208,(R (R Z5095 u22 22) u112 112),Z1208,Z1208⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6362,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7353 u35 35) u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z725,Z4308,Z725,Z725⟩,⟨(R u27 Z1404 27),(R Z5345 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6767,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3596,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z883,Z4536,Z883,Z883⟩,⟨Z1553,Z5648,Z1553,Z1553⟩,⟨(R Z2616 u52 52),Z6951,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,⟨(R u116 Z1034 116),Z4931,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1762,Z6139,Z1762,Z1762⟩,⟨(R u57 Z2915 57),Z7182,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,⟨(R u72 Z1241 72),Z5123,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u72 Z2053 72),(R (R Z6459 u35 35) u99 99),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z3155,Z7428,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3447,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z755,(R (R Z4360 u22 22) u124 124),Z755,Z755⟩,⟨Z1470,Z5417,Z1470,Z1470⟩,⟨(R Z2353 u38 38),Z6819,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u72 Z334 72),Z3635,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z925,Z4604,Z925,Z925⟩,⟨(R u91 Z1591 91),Z5974,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7001 u35 35) u99 99),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,⟨(R (R Z1146 u85 85) u118 118),(R Z4984 u112 112),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u116 Z1863 116),Z6202,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2941 121),Z7242,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨Z1324,Z5161,Z1324,Z1324⟩,⟨Z2136,Z6526,Z2136,Z2136⟩,⟨Z3211,Z7502,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3508,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z781,Z4416,Z781,Z781⟩,⟨Z1510,(R (R Z5451 u22 22) u124 124),Z1510,Z1510⟩,⟨(R (R u111 Z2433 111) u112 112),Z6857,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨(R u72 Z394 72),Z3691,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u91 Z971 91),Z4676,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1632 u64 64),Z6022,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2812,Z7072,Z2812,Z2812⟩⟩,⟨⟨(R u91 Z550 91),Z3866,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1173,(R Z5073 u22 22),Z1173,Z1173⟩,⟨(R u101 Z1899 101),Z6264,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2977 121),Z7301,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z687,(R Z4194 u22 22),Z687,Z687⟩,⟨Z1357,Z5195,Z1357,Z1357⟩,⟨(R u108 Z2157 108),(R (R Z6571 u35 35) u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u128 Z3299 128),(R (R Z7634 u35 35) u99 99),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R (R Z7735 u35 35) u99 99),(R u65 Z21 65)⟩,⟨Z713,Z4264,Z713,Z713⟩,⟨(R u91 Z1392 91),(R Z5316 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6732,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩⟩,⟨⟨Z182,Z3569,Z182,Z182⟩,⟨(R u72 Z820 72),Z4490,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1540,(R Z5514 u112 112),Z1540,Z1540⟩,⟨(R u54 Z2559 54),(R (R Z6923 u35 35) u99 99),(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u116 Z1019 116),Z4904,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6106,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u54 Z2875 54),(R (R Z7137 u35 35) u99 99),(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R u108 Z600 108),Z4068,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1223 u22 22),(R Z5100 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z6367 u35 35) u99 99),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u57 Z3111 57),(R (R Z7362 u35 35) u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z732,(R Z4320 u22 22),Z732,Z732⟩,⟨(R u91 Z1425 91),Z5352,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z6771,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u72 Z289 72),Z3602,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z906 u22 22),Z4548,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u27 Z1560 27),(R (R Z5735 u112 112) u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2627 116),(R (R Z6973 u35 35) u99 99),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z485,Z3810,Z485,Z485⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z4937 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z6162,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨(R u57 Z2924 57),(R (R Z7193 u35 35) u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z637,Z4126,Z637,Z637⟩,⟨(R u72 Z1247 72),(R Z5131 u112 112),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u57 Z2070 57),Z6485,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u54 Z3175 54),Z7438,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u111 Z760 111),Z4372,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1489,(R (R Z5424 u22 22) u112 112),Z1489,Z1489⟩,⟨Z2375,Z6827,Z2375,Z2375⟩⟩,⟨⟨(R u72 Z382 72),Z3652,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z931,Z4620,Z931,Z931⟩,⟨(R u91 Z1598 91),Z5990,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7014,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z509,Z3837,Z509,Z509⟩,⟨(R u21 Z1150 21),(R Z5009 u124 124),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1882 37),Z6226,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2945 121),Z7251,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z675,(R Z4164 u112 112),Z675,Z675⟩,⟨Z1332,(R Z5174 u112 112),Z1332,Z1332⟩,⟨(R Z2140 u44 44),(R (R Z6536 u35 35) u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7510,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3515,Z141,Z141⟩,⟨Z789,Z4436,Z789,Z789⟩,⟨Z1519,(R Z5460 u22 22),Z1519,Z1519⟩,⟨(R (R Z2457 u44 44) u47 47),Z6893,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩⟩,⟨⟨(R u72 Z398 72),Z3706,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u91 Z980 91),(R Z4684 u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z6044,Z1640,Z1640⟩,⟨(R Z2827 u53 53),Z7083,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨Z1183,Z5077,Z1183,Z1183⟩,⟨(R u101 Z1904 101),Z6310,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2981 121),Z7312,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z691,Z4208,Z691,Z691⟩,⟨(R u27 Z1371 27),(R Z5210 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2161,(R (R Z6579 u35 35) u99 99),Z2161,Z2161⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7644,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R (R Z7658 u35 35) u99 99),(R u1 Z6 1)⟩,⟨Z702,Z4230,Z702,Z702⟩,⟨(R u91 Z1380 91),Z5236,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z6596 u35 35) u99 99),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩⟩,⟨⟨(R Z164 u8 8),Z3525,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z799 u8 8),Z4456,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1527,(R Z5475 u22 22),Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z6905,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z403 72),Z3718,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z995,Z4696,Z995,Z995⟩,⟨(R u128 Z1647 128),Z6064,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2841,(R (R Z7109 u35 35) u99 99),Z2841,Z2841⟩⟩,⟨⟨Z576,Z3882,Z576,Z576⟩,⟨(R Z1196 u85 85),Z5086,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z6316 u35 35) u99 99),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7335,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R (R Z7770 u35 35) u99 99),(R u65 Z26 65)⟩,⟨Z718,(R Z4288 u112 112),Z718,Z718⟩,⟨(R u27 Z1397 27),Z5327,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),Z6752,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3577,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u1 Z840 1),Z4508,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1545,(R Z5568 u112 112),Z1545,Z1545⟩,⟨Z2577,Z6935,Z2577,Z2577⟩⟩,⟨⟨Z465,Z3764,Z465,Z465⟩,⟨Z1027,Z4912,Z1027,Z1027⟩,⟨(R Z1734 u38 38),Z6131,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u128 Z2893 128),Z7161,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u108 Z606 108),Z4088,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1232,(R Z5108 u112 112),Z1232,Z1232⟩,⟨Z2028,Z6379,Z2028,Z2028⟩,⟨(R u121 Z3136 121),Z7401,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z747 u47 47),(R Z4336 u22 22),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u21 Z1449 21),(R Z5370 u124 124),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2335,Z6783,Z2335,Z2335⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3615,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z913,Z4572,Z913,Z913⟩,⟨(R u27 Z1571 27),(R Z5798 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2680 116),(R (R Z6983 u35 35) u99 99),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z492,Z3817,Z492,Z492⟩,⟨Z1133,(R Z4955 u22 22),Z1133,Z1133⟩,⟨(R u116 Z1856 116),Z6193,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2931 121),Z7213,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4134,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5137,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2112,Z6496,Z2112,Z2112⟩,⟨(R u128 Z3188 128),Z7451,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3471,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u111 Z766 111),(R Z4396 u112 112),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1499 u85 85),(R (R Z5436 u22 22) u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2380,(R (R Z6839 u35 35) u99 99),Z2380,Z2380⟩⟩,⟨⟨(R u72 Z387 72),Z3661,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z936,(R Z4652 u112 112),Z936,Z936⟩,⟨Z1617,(R (R Z5996 u35 35) u99 99),Z1617,Z1617⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7047,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z522 27),Z3858,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1158,Z5057,Z1158,Z1158⟩,⟨(R u101 Z1892 101),Z6252,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2950 57),Z7270,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z680,Z4175,Z680,Z680⟩,⟨Z1350,(R Z5184 u124 124),Z1350,Z1350⟩,⟨(R u108 Z2147 108),Z6546,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7525,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3327,(R (R Z7688 u35 35) u99 99),(R u1 Z11 1)⟩,⟨Z706,Z4240,Z706,Z706⟩,⟨(R u91 Z1384 91),(R Z5261 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6622,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩⟩,⟨⟨(R u72 Z173 72),Z3547,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z806,Z4470,Z806,Z806⟩,⟨Z1531,(R (R Z5492 u22 22) u112 112),Z1531,Z1531⟩,⟨(R u121 Z2523 121),Z6909,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3739,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1006,(R Z4710 u124 124),Z1006,Z1006⟩,⟨(R u128 Z1652 128),(R (R Z6068 u35 35) u99 99),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2856,Z7118,Z2856,Z2856⟩⟩,⟨⟨(R Z590 u44 44),Z3886,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1200 u85 85),(R Z5090 u22 22),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1961 37),Z6320,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7344 u35 35) u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z722,Z4300,Z722,Z722⟩,⟨(R u27 Z1401 27),Z5338,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6756,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3591,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u65 Z866 65),(R Z4528 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,(R Z5634 u112 112),Z1550,Z1550⟩,⟨Z2587,Z6940,Z2587,Z2587⟩⟩,⟨⟨Z475,Z3780,Z475,Z475⟩,⟨(R u116 Z1031 116),Z4926,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1759,(R (R Z6136 u35 35) u99 99),Z1759,Z1759⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7178,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u108 Z610 108),Z4107,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u72 Z1237 72),Z5114,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6456,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z3144 121),Z7409,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z752,(R Z4352 u22 22),Z752,Z752⟩,⟨Z1457,(R (R Z5400 u112 112) u124 124),Z1457,Z1457⟩,⟨Z2345,Z6798,Z2345,Z2345⟩⟩,⟨⟨(R Z326 u5 5),Z3620,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z921,Z4588,Z921,Z921⟩,⟨(R u91 Z1585 91),Z5958,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2689 116),Z6993,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z499,Z3824,Z499,Z499⟩,⟨(R (R Z1143 u85 85) u118 118),Z4966,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u116 Z1860 116),(R (R Z6198 u35 35) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2935 121),Z7232,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z668,Z4144,Z668,Z668⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5148,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2126,(R (R Z6500 u35 35) u99 99),Z2126,Z2126⟩,⟨(R u128 Z3200 128),Z7462,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z777,Z4407,Z777,Z777⟩,⟨Z1504,(R Z5443 u22 22),Z1504,Z1504⟩,⟨(R (R u111 Z2430 111) u112 112),(R (R Z6848 u35 35) u99 99),(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨(R u72 Z391 72),Z3670,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z964 91),(R Z4668 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1629 u64 64),Z6000,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),(R (R Z7059 u35 35) u99 99),(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3862,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1164 21),Z5062,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1896 101),(R (R Z6259 u35 35) u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2954 57),Z7297,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z684,Z4182,Z684,Z684⟩,⟨Z1354,(R Z5190 u124 124),Z1354,Z1354⟩,⟨(R u108 Z2154 108),Z6564,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u111 Z3257 111),Z7540,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R Z7699 u35 35) u99 99),(R (R u1 Z18 1) u5 5)⟩,⟨Z710,(R Z4256 u22 22),Z710,Z710⟩,⟨(R u91 Z1389 91),(R Z5313 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2264 108),(R (R Z6722 u35 35) u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3564,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u72 Z814 72),Z4484,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1537,(R (R Z5506 u22 22) u124 124),Z1537,Z1537⟩,⟨(R u54 Z2547 54),Z6920,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3746,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1014 u52 52),(R Z4724 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6094,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u54 Z2862 54),Z7129,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u108 Z595 108),Z4059,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1210,(R Z5096 u22 22),Z1210,Z1210⟩,⟨(R u101 Z1987 101),Z6364,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7354,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z726,Z4312,Z726,Z726⟩,⟨(R u91 Z1421 91),(R Z5349 u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6768,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨(R u72 Z285 72),Z3598,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z898,Z4539,Z898,Z898⟩,⟨(R u27 Z1554 27),(R Z5656 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2618 u35 35) u52 52),Z6953,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨Z482,Z3787,Z482,Z482⟩,⟨(R u116 Z1035 116),Z4933,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1763,Z6140,Z1763,Z1763⟩,⟨(R u57 Z2916 57),Z7190,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z621,Z4120,Z621,Z621⟩,⟨(R u72 Z1243 72),Z5125,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u72 Z2056 72),(R (R Z6460 u35 35) u99 99),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3449,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u111 Z757 111),(R Z4363 u22 22),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1476,(R Z5418 u22 22),Z1476,Z1476⟩,⟨(R Z2354 u38 38),(R (R Z6820 u35 35) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z352,Z3637,Z352,Z352⟩,⟨Z927,Z4608,Z927,Z927⟩,⟨(R u91 Z1592 91),Z5982,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2696 116),(R (R Z7003 u35 35) u99 99),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,⟨(R Z1147 u118 118),Z4987,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6204,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2942 121),Z7246,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,Z4154,Z672,Z672⟩,⟨Z1329,(R Z5162 u124 124),Z1329,Z1329⟩,⟨Z2137,(R (R Z6533 u35 35) u99 99),Z2137,Z2137⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7503 u35 35) u99 99),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3509,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z783,Z4424,Z783,Z783⟩,⟨Z1512,(R Z5452 u22 22),Z1512,Z1512⟩,⟨(R u111 Z2434 111),Z6861,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R u72 Z395 72),Z3694,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z973 91),Z4678,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1634,Z6030,Z1634,Z1634⟩,⟨Z2813,(R (R Z7073 u35 35) u99 99),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z554 91),Z3868,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1180,Z5074,Z1180,Z1180⟩,⟨(R u101 Z1901 101),Z6270,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2978 121),Z7305,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z688,(R Z4196 u22 22),Z688,Z688⟩,⟨Z1358,(R Z5201 u112 112),Z1358,Z1358⟩,⟨(R u108 Z2158 108),(R (R Z6572 u35 35) u99 99),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u128 Z3305 128),Z7637,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R (R Z7739 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z714,Z4268,Z714,Z714⟩,⟨(R u91 Z1393 91),(R Z5321 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R Z6739 u35 35) u99 99),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨(R u72 Z184 72),Z3570,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z826 u112 112),Z4492,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1541,Z5521,Z1541,Z1541⟩,⟨(R u54 Z2560 54),Z6924,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z455,Z3758,Z455,Z455⟩,⟨Z1021,Z4905,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6111,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7139 u35 35) u99 99),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5101 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z2000 101),(R (R Z6368 u35 35) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z3112 57),(R (R Z7364 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z735,(R Z4322 u22 22),Z735,Z735⟩,⟨(R u91 Z1426 91),(R Z5356 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z6773,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z293,Z3603,Z293,Z293⟩,⟨(R Z908 u22 22),Z4552,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u27 Z1564 27),(R Z5737 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2646 u99 99),Z6974,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z486,Z3811,Z486,Z486⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z4939,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6170,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨(R u57 Z2925 57),Z7194,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4128,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1249,Z5132,Z1249,Z1249⟩,⟨Z2086,Z6486,Z2086,Z2086⟩,⟨(R u54 Z3176 54),Z7442,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z761,Z4376,Z761,Z761⟩,⟨(R Z1494 u85 85),(R Z5427 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2376 u112 112),Z6829,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨(R u72 Z383 72),Z3653,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z932,Z4636,Z932,Z932⟩,⟨Z1603,Z5991,Z1603,Z1603⟩,⟨(R u101 Z2738 101),Z7042,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z510,Z3839,Z510,Z510⟩,⟨(R u21 Z1151 21),(R Z5014 u112 112),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6238,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨Z2946,(R (R Z7257 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z676,Z4166,Z676,Z676⟩,⟨Z1344,(R (R Z5175 u112 112) u124 124),Z1344,Z1344⟩,⟨(R Z2141 u44 44),Z6538,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z3236 u47 47) u64 64),Z7512,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z151,Z3517,Z151,Z151⟩,⟨Z790,(R Z4444 u112 112),Z790,Z790⟩,⟨(R Z1521 u22 22),(R Z5462 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6895,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z399 72),Z3708,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u91 Z982 91),Z4686,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1641 128),Z6046,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R Z2828 u53 53),(R (R Z7086 u35 35) u99 99),(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨Z1184,Z5079,Z1184,Z1184⟩,⟨(R u101 Z1932 101),Z6312,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2982 121),Z7314,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z698,Z4212,Z698,Z698⟩,⟨(R u27 Z1372 27),(R Z5211 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2162,(R (R Z6580 u35 35) u99 99),Z2162,Z2162⟩,⟨(R u128 (R Z3314 u112 112) 128),Z7646,(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,Z7661,(R u1 Z7 1)⟩,⟨Z703,Z4232,Z703,Z703⟩,⟨(R u91 Z1381 91),(R Z5240 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6605,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩⟩,⟨⟨(R Z166 u8 8),Z3540,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z801 u8 8),(R Z4460 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1528,(R Z5479 u22 22),Z1528,Z1528⟩,⟨(R u57 Z2497 57),Z6906,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u72 Z404 72),Z3719,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1000,(R Z4700 u124 124),Z1000,Z1000⟩,⟨(R u128 Z1648 128),(R (R Z6065 u35 35) u99 99),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2850,Z7110,Z2850,Z2850⟩⟩,⟨⟨Z577,Z3883,Z577,Z577⟩,⟨(R Z1197 u85 85),Z5087,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1940 101),Z6317,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7337,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,(R (R Z7774 u35 35) u99 99),(R u65 Z27 65)⟩,⟨Z719,Z4290,Z719,Z719⟩,⟨(R u27 Z1398 27),Z5328,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z6753,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3578,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4512,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1546,(R (R Z5569 u112 112) u124 124),Z1546,Z1546⟩,⟨(R u116 Z2581 116),Z6936,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z471,Z3774,Z471,Z471⟩,⟨(R u116 Z1028 116),Z4917,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1735 u38 38),(R (R Z6133 u35 35) u99 99),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u128 Z2894 128),Z7173,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4096 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u72 Z1233 72),Z5111,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2032 u38 38),Z6380,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7402 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z748 u47 47),(R (R Z4344 u22 22) u112 112),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1450,Z5371,Z1450,Z1450⟩,⟨Z2339,(R (R Z6784 u35 35) u99 99),Z2339,Z2339⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3616,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z914,Z4576,Z914,Z914⟩,⟨(R u27 Z1572 27),(R (R Z5844 u112 112) u124 124),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2683 116),Z6986,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z496,Z3818,Z496,Z496⟩,⟨Z1135,(R (R Z4959 u22 22) u112 112),Z1135,Z1135⟩,⟨Z1857,Z6194,Z1857,Z1857⟩,⟨(R u121 Z2932 121),Z7228,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,Z4136,Z647,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5141 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,(R (R Z6497 u35 35) u99 99),Z2117,Z2117⟩,⟨Z3194,(R (R Z7453 u35 35) u99 99),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3472,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u111 Z768 111),Z4398,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1500,(R Z5437 u22 22),Z1500,Z1500⟩,⟨(R Z2381 u112 112),Z6840,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨(R u72 Z388 72),Z3663,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u27 Z941 27),(R Z4656 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,Z5997,Z1620,Z1620⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z7056,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z524 27),Z3859,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u21 Z1160 21),(R Z5058 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1893 101),Z6254,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2951 57),Z7281,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z681,Z4176,Z681,Z681⟩,⟨Z1351,(R Z5187 u124 124),Z1351,Z1351⟩,⟨Z2148,Z6548,Z2148,Z2148⟩,⟨(R u128 Z3246 128),(R (R Z7531 u35 35) u99 99),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z7691,(R u1 Z15 1)⟩,⟨Z707,(R Z4244 u124 124),Z707,Z707⟩,⟨(R u91 Z1385 91),(R Z5270 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),Z6666,(R u108 Z2251 108),(R u108 Z2251 108)⟩⟩,⟨⟨(R u72 Z174 72),Z3550,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z808 72),Z4472,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1534,(R (R Z5496 u22 22) u124 124),Z1534,Z1534⟩,⟨(R u121 Z2529 121),Z6911,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u1 Z415 1),Z3742,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1011 u52 52),(R Z4712 u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1653,Z6070,Z1653,Z1653⟩,⟨Z2857,(R (R Z7119 u35 35) u99 99),Z2857,Z2857⟩⟩,⟨⟨(R Z591 u44 44),Z4050,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1201,(R Z5091 u22 22),Z1201,Z1201⟩,⟨(R u37 Z1962 37),Z6354,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7347,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z723,(R Z4304 u124 124),Z723,Z723⟩,⟨(R u27 Z1402 27),Z5340,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6758,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3593,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u65 Z872 65),Z4530,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1551,(R (R Z5635 u112 112) u124 124),Z1551,Z1551⟩,⟨(R Z2592 u118 118),Z6944,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z478,Z3782,Z478,Z478⟩,⟨Z1032,Z4927,Z1032,Z1032⟩,⟨Z1760,Z6137,Z1760,Z1760⟩,⟨(R u116 Z2904 116),(R (R Z7179 u35 35) u99 99),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u108 Z611 108),Z4108,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1238,Z5115,Z1238,Z1238⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6457 u35 35) u99 99),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z3149 121),(R (R Z7425 u35 35) u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z753,(R Z4355 u22 22),Z753,Z753⟩,⟨(R u21 Z1461 21),(R Z5415 u124 124),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2348,Z6800,Z2348,Z2348⟩⟩,⟨⟨(R u72 Z331 72),Z3632,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z922,(R Z4596 u112 112),Z922,Z922⟩,⟨(R u91 Z1586 91),Z5962,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2692 116),Z6995,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,⟨(R (R Z1144 u85 85) u118 118),Z4975,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6199 u35 35) u99 99),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2936 121),Z7238,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,Z4148,Z669,Z669⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5158 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2134,Z6510,Z2134,Z2134⟩,⟨Z3203,Z7466,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z778,Z4408,Z778,Z778⟩,⟨Z1506,(R Z5445 u22 22),Z1506,Z1506⟩,⟨(R (R u111 Z2431 111) u112 112),(R (R Z6850 u35 35) u99 99),(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨(R u72 Z392 72),Z3689,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z967 91),(R Z4672 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1630 u64 64),Z6006,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2806,Z7060,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z544 91),Z3863,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨(R u101 Z1897 101),(R (R Z6260 u35 35) u99 99),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2955 57),(R (R Z7298 u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z685,Z4184,Z685,Z685⟩,⟨Z1355,(R Z5191 u124 124),Z1355,Z1355⟩,⟨(R u108 Z2155 108),(R (R Z6569 u35 35) u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u128 Z3292 128),Z7544,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R (R Z7703 u35 35) u99 99),(R u65 Z19 65)⟩,⟨Z711,Z4258,Z711,Z711⟩,⟨(R u91 Z1390 91),(R Z5314 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6723,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩⟩,⟨⟨(R u72 Z179 72),Z3566,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z815,(R Z4486 u112 112),Z815,Z815⟩,⟨Z1538,(R (R Z5507 u22 22) u124 124),Z1538,Z1538⟩,⟨(R u54 Z2548 54),Z6921,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R u65 Z441 65),Z3747,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1016,(R Z4728 u124 124),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6096,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u54 Z2863 54),Z7131,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z596,Z4060,Z596,Z596⟩,⟨Z1219,(R Z5098 u22 22),Z1219,Z1219⟩,⟨(R u101 Z1988 101),(R (R Z6365 u35 35) u99 99),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z3105,Z7356,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z727,(R Z4314 u22 22),Z727,Z727⟩,⟨(R u91 Z1422 91),Z5350,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6769,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨(R u72 Z287 72),Z3599,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z904 u22 22),Z4540,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u27 Z1558 27),(R (R Z5690 u112 112) u124 124),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2621 116),Z6971,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z483,Z3789,Z483,Z483⟩,⟨Z1036,(R Z4934 u124 124),Z1036,Z1036⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u57 Z2917 57),Z7191,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,⟨(R u72 Z1244 72),Z5127,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2058 u112 112),Z6469,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u54 Z3166 54),Z7434,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z758,(R Z4364 u22 22),Z758,Z758⟩,⟨Z1477,(R Z5420 u22 22),Z1477,Z1477⟩,⟨(R Z2355 u38 38),Z6821,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u72 Z380 72),Z3639,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z929,(R Z4612 u124 124),Z929,Z929⟩,⟨(R u91 Z1596 91),Z5986,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7007 u35 35) u99 99),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z507,Z3833,Z507,Z507⟩,⟨Z1148,(R Z4988 u124 124),Z1148,Z1148⟩,⟨(R u37 Z1878 37),Z6209,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2943 121),(R (R Z7248 u35 35) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,Z4156,Z673,Z673⟩,⟨Z1330,Z5164,Z1330,Z1330⟩,⟨(R Z2138 u44 44),(R (R Z6534 u35 35) u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z3233 u64 64),Z7504,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z784,Z4428,Z784,Z784⟩,⟨Z1513,(R Z5453 u22 22),Z1513,Z1513⟩,⟨Z2450,Z6872,Z2450,Z2450⟩⟩,⟨⟨(R u72 Z396 72),Z3696,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u91 Z977 91),Z4680,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1635,Z6034,Z1635,Z1635⟩,⟨Z2815,Z7074,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),Z3873,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1181,Z5075,Z1181,Z1181⟩,⟨(R u101 Z1902 101),Z6286,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2979 121),Z7308,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z689,Z4200,Z689,Z689⟩,⟨(R u27 Z1363 27),(R Z5208 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2159 108),(R (R Z6577 u35 35) u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7641,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7742,(R u65 Z23 65)⟩,⟨Z715,Z4272,Z715,Z715⟩,⟨Z1394,(R Z5323 u22 22),Z1394,Z1394⟩,⟨Z2276,Z6740,Z2276,Z2276⟩⟩,⟨⟨(R u72 Z185 72),Z3572,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z830,Z4496,Z830,Z830⟩,⟨Z1542,Z5538,Z1542,Z1542⟩,⟨(R Z2565 u52 52),Z6926,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨(R u116 Z1022 116),(R Z4906 u22 22),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7143 u35 35) u99 99),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z603,Z4076,Z603,Z603⟩,⟨(R (R Z1225 u8 8) u22 22),Z5102,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2011,Z6370,Z2011,Z2011⟩,⟨(R u57 Z3117 57),(R (R Z7368 u35 35) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z738,(R Z4324 u22 22),Z738,Z738⟩,⟨(R u91 Z1428 91),(R Z5360 u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z6777,Z2329,Z2329⟩⟩,⟨⟨Z298,Z3604,Z298,Z298⟩,⟨(R Z909 u22 22),Z4556,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u27 Z1565 27),Z5748,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2674 116),Z6976,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z488,Z3813,Z488,Z488⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z4945 u112 112),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z6178,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨(R u57 Z2926 57),Z7196,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4130 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1254,Z5134,Z1254,Z1254⟩,⟨(R u121 Z2093 121),Z6488,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u54 Z3178 54),(R (R Z7444 u35 35) u99 99),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u111 Z763 111),Z4380,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R Z1495 u85 85),(R (R Z5428 u22 22) u124 124),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2377 u112 112),(R (R Z6830 u35 35) u99 99),(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨(R u72 Z384 72),Z3654,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z933,(R Z4640 u124 124),Z933,Z933⟩,⟨Z1606,(R (R Z5993 u35 35) u99 99),Z1606,Z1606⟩,⟨(R u101 Z2740 101),Z7043,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z511,Z3840,Z511,Z511⟩,⟨(R u21 Z1152 21),(R Z5038 u112 112),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1889 101),Z6246,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2947 57),(R (R Z7259 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,Z4168,Z677,Z677⟩,⟨Z1345,(R Z5176 u112 112),Z1345,Z1345⟩,⟨(R Z2143 u44 44),Z6539,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u128 Z3239 128),(R (R Z7513 u35 35) u99 99),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z161,Z3519,Z161,Z161⟩,⟨Z793,Z4446,Z793,Z793⟩,⟨(R Z1524 u22 22),(R (R Z5470 u22 22) u124 124),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6899,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z400 72),Z3713,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z985,Z4688,Z985,Z985⟩,⟨(R u128 Z1642 128),Z6054,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2829 u53 53),Z7087,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨Z566,Z3879,Z566,Z566⟩,⟨Z1193,(R Z5081 u112 112),Z1193,Z1193⟩,⟨(R u101 Z1933 101),(R (R Z6313 u35 35) u99 99),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2998 u124 124),Z7318,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z699,Z4216,Z699,Z699⟩,⟨(R u27 Z1377 27),(R (R Z5215 u22 22) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2163,(R (R Z6593 u35 35) u99 99),Z2163,Z2163⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7650,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42701 ok42701)
