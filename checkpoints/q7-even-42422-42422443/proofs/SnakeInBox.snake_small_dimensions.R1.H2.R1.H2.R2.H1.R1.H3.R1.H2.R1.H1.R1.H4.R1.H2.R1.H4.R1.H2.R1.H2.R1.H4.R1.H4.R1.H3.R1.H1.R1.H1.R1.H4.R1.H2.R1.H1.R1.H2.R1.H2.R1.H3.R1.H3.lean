import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s30210 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 98418102820912) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 8707863098672456384560) (lf 14832804051) (lf 14832804051)) (lf 8389566549)) (node (node (lf 11745239175) (lf 1008916277358231624) (lf 11745239175) (lf 11745239175)) (node (lf 1466535) (lf 990890336124108848) (lf 1466535) (lf 1466535)) (lf 12839492374438441861204) (lf 141304224522429)) (node (node (lf 1286173) (lf 8486529180390187106332) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 8117261021547782684680) (lf 139101174472877) (lf 139101174472877)) (lf 15772475619) (lf 3260681)) (node (node (lf 6778429481) (lf 1080969475228434476) (lf 6778429481) (lf 6778429481)) (node (lf 1035941177416278150) (lf 9445624755439914237964) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132507057823917) (lf 3490121))) (node (node (node (lf 1122437) (lf 810731505474502680) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 74772159815688) (lf 16040452263) (lf 16040452263)) (node (lf 14430150857) (lf 8191345264005464424508) (lf 14430150857) (lf 14430150857)) (lf 974935)) (node (node (lf 221203) (lf 6641530511643681980440) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 1062952878165819452) (lf 12416622745) (lf 12416622745)) (lf 9298167940976811344028) (lf 115457138711704186634616894)) (node (node (lf 6241624093) (lf 1080973872335487006) (lf 6241624093) (lf 6241624093)) (node (lf 17114341567) (lf 8707709954294892953608) (lf 17114341567) (lf 17114341567)) (lf 131407143526599) (lf 3195163)) (node (node (lf 2751782921) (lf 8486367063997741006900) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 792718202181648410) (lf 876635) (lf 876635)) (lf 13503584176538449985582) (lf 3424599))) (node (node (node (lf 1122313) (lf 1116978479159509020) (lf 1122313) (lf 1122313)) (node (lf 97318390276241) (lf 891789696731340812) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950489) (lf 8781641079862801956934) (lf 16711950489) (lf 16711950489)) (lf 8255266875)) (node (node (lf 10268893331) (lf 6346436651858344083484) (lf 10268893331) (lf 10268893331)) (node (lf 16845873339) (lf 135804450734160) (lf 16845873339) (lf 16845873339)) (lf 140202833862875) (lf 70927023808577)) (node (node (lf 4228112411) (lf 1080969474959999016) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744829) (lf 8781641045777941495816) (lf 141300197744829) (lf 141300197744829)) (lf 6778593321) (lf 3309861)) (node (node (lf 11745468579) (lf 1117024661466447930) (lf 11745468579) (lf 11745468579)) (node (lf 5436465223) (lf 9445624763136495632410) (lf 5436465223) (lf 5436465223)) (lf 141303419363565) (lf 3228009))) (node (node (node (lf 7379454317793767399558) (lf 1116987275252531244) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466515) (lf 1071955127001006092) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 1153051255569743952) (lf 14832853203) (lf 14832853203)) (lf 68727329366109)) (node (node (lf 85231410240267290920763402) (lf 8486285986010308657180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723839311925) (lf 1112511168515915868) (lf 68723839311925) (lf 68723839311925)) (lf 6510338141) (lf 141304224686273)) (node (node (lf 6509797401) (lf 9150611973642008690728) (lf 6509797401) (lf 6509797401)) (node (lf 15369674953) (lf 8117360102938608271372) (lf 15369674953) (lf 15369674953)) (lf 16846266603) (lf 3195197)) (node (node (lf 59926672416781) (lf 1080987070099095636) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580942) (lf 9445579739234849751088) (lf 184724396580942) (lf 184724396580942)) (lf 2007219) (lf 3473779)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 1360147564766552102) (lf 1112466082901360648) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 16443482325) (lf 9445804919216218685488) (lf 16443482325) (lf 16443482325)) (lf 16712114405)) (node (node (lf 13892968607) (lf 1026943870007279712) (lf 13892968607) (lf 13892968607)) (node (lf 2023615) (lf 1062947930162167856) (lf 2023615) (lf 2023615)) (lf 12839492372788973043740) (lf 139104127525053)) (node (node (lf 6241361947) (lf 9371981903129110954012) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697964) (lf 6936768480020026228744) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7315693667) (lf 3195149)) (node (node (lf 1315106070263562274) (lf 8486403088396713525292) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 5436416071) (lf 1071933684510752780) (lf 5436416071) (lf 5436416071)) (lf 139104127393965) (lf 3342667))) (node (node (node (lf 2617319431) (lf 1008889889079164952) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605737) (lf 990890333439754248) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950551) (lf 8707863105269526151228) (lf 16711950551) (lf 16711950551)) (lf 2023639)) (node (node (lf 10403111059) (lf 1080956279746527256) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 108863664291910) (lf 16711688377) (lf 16711688377)) (lf 1826911) (lf 141304358887615)) (node (node (lf 51131384569869) (lf 8412490009113151242280) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819226783) (lf 8117459179931387346952) (lf 12819226783) (lf 12819226783)) (lf 1108016365720846502) (lf 3326235)) (node (node (lf 335881) (lf 8486511179185817124916) (lf 335881) (lf 335881)) (node (lf 1925325) (lf 8781442897289941483546) (lf 1925325) (lf 1925325)) (lf 132507192058031) (lf 3244381))) (node (node (node (lf 1188989885655097350) (lf 900812294115098664) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 132503030800529) (lf 98415686582284) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117010369560772760) (lf 9445732873716808532038) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980598971)) (node (node (lf 14429642899) (lf 8264898035527627112476) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 129754385449040) (lf 1548349) (lf 1548349)) (lf 122610245099679) (lf 70926889394241)) (node (node (lf 52231030431771) (lf 1080973873006575656) (lf 52231030431771) (lf 52231030431771)) (node (lf 141300197728433) (lf 9445732839631948070920) (lf 141300197728433) (lf 141300197728433)) (lf 1621351947657871400) (lf 3178801)) (node (node (lf 15772115119) (lf 1080987068756918336) (lf 15772115119) (lf 15772115119)) (node (lf 7449731143) (lf 1071941381092147226) (lf 7449731143) (lf 7449731143)) (lf 140753663541484) (lf 3195245))) (node (node (node (lf 1155085) (lf 1008905282241953844) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925874) (lf 1112485875318915098) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846151899) (lf 9445732885811436437596) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672121417788)) (node (node (lf 85232590957989897410068490) (lf 1080962877084827676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 95507501207548606221221916) (lf 6936606350433440595976) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 70925010313297) (lf 9482770506747171700928)) (node (node (lf 1297089471254331416) (lf 9298194933431208296488) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 125358017413252) (lf 9445525676248111906828) (lf 125358017413252) (lf 125358017413252)) (lf 1958123) (lf 3350935)) (node (node (lf 59927477723149) (lf 1080990369439334496) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150867) (lf 8707755012281399296048) (lf 14430150867) (lf 14430150867)) (lf 2023603) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 1008889885857349643) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 806241099449761800) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 8707755018878469062716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549845)) (node (node (lf 113261375897744) (lf 1144037460319125600) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076653869361316282518) (lf 1112497972228702268) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 139103053766813) (lf 9445872513899808129212)) (node (node (lf 33537051025421) (lf 1080956280149180446) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592287) (lf 8191147077034557440008) (lf 4362592287) (lf 4362592287)) (lf 15906676963) (lf 3326221)) (node (node (lf 11342766243) (lf 1144046258291195948) (lf 11342766243) (lf 11342766243)) (node (lf 1477224663142154248) (lf 8781641047976964751372) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 9298240007368015970476) (lf 3260753))) (node (node (node (lf 1122439) (lf 774704907478728732) (lf 1122439) (lf 1122439)) (node (lf 1369129474381430828) (lf 1071955126732570632) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868569) (lf 9445795918614033694780) (lf 16711868569) (lf 16711868569)) (lf 141303956283577)) (node (node (lf 5704491033) (lf 6862999526919656341528) (lf 5704491033) (lf 5704491033)) (node (lf 9150449853405299277976) (lf 1112511167039520838) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 69825498701903) (lf 9445881521099733975230)) (node (node (lf 121508719730829) (lf 7084360464600666636328) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592305) (lf 9445624753240890982408) (lf 4362592305) (lf 4362592305)) (lf 8121016421) (lf 3244321)) (node (node (lf 97318121824393) (lf 1080990366486544436) (lf 97318121824393) (lf 97318121824393)) (node (lf 128657491869900) (lf 8117414153830718210074) (lf 128657491869900) (lf 128657491869900)) (lf 140203773485231) (lf 3162463))) (node (node (node (lf 1188989886728962057) (lf 131952670801960) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8855301943827363070096) (lf 990890333708189708) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376104027) (lf 999920069864292432) (lf 6376104027) (lf 6376104027)) (lf 16846250171)) (node (node (lf 1253401) (lf 9150341751067296202780) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 130853897093200) (lf 68723839311931) (lf 68723839311931)) (lf 8265145767599913156766) (lf 141304359002353)) (node (node (lf 14966579355) (lf 9298113868637915480104) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151800) (lf 6493947545257412608012) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449976939) (lf 3326257)) (node (node (lf 128655344107682) (lf 1144046259633373248) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695943) (lf 8781641055673546145818) (lf 1695943) (lf 1695943)) (lf 140753663541424) (lf 3342701))) (node (node (node (lf 1206988891270258698) (lf 1035930178541109306) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 516153) (lf 135800021450778) (lf 516153) (lf 516153)) (lf 9224371956933029675162) (lf 141304224768189)) (node (node (lf 102815008776339) (lf 1080969474154692636) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472891) (lf 8190984947447971807240) (lf 139101174472891) (lf 139101174472891)) (lf 15101321437) (lf 9482761497348356702400)) (node (node (lf 1335331) (lf 9298275998224501112872) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8191201122429109239820) (lf 56630687899719) (lf 56630687899719)) (lf 1639378441399517284) (lf 3522881)) (node (node (lf 12684992653) (lf 1080990369707769956) (lf 12684992653) (lf 12684992653)) (node (lf 14430134419) (lf 999895880608383024) (lf 14430134419) (lf 14430134419)) (lf 1859795) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 702645114417414168) (lf 1335431) (lf 1335431)) (node (lf 1433767) (lf 1112492471180820488) (lf 1433767) (lf 1433767)) (node (lf 14430036119) (lf 999902477678149692) (lf 14430036119) (lf 14430036119)) (lf 16443416757)) (node (node (lf 11879456905) (lf 139654084034686) (lf 11879456905) (lf 11879456905)) (node (lf 8120639541) (lf 135802303152188) (lf 8120639541) (lf 8120639541)) (lf 139103053717661) (lf 70927023726687)) (node (node (lf 499741) (lf 1080958479172468766) (lf 499741) (lf 499741)) (node (lf 8523341871) (lf 7305757404690416893960) (lf 8523341871) (lf 8523341871)) (lf 6913024071) (lf 3277077)) (node (node (lf 15503515811) (lf 1080973873409228846) (lf 15503515811) (lf 15503515811)) (node (lf 1646729) (lf 8781713105571002810380) (lf 1646729) (lf 1646729)) (lf 69826438324271) (lf 3342675))) (node (node (node (lf 1368199) (lf 864776900026302492) (lf 1368199) (lf 1368199)) (node (lf 97318524493969) (lf 792710503654096908) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711852233) (lf 1071965570347958342) (lf 16711852233) (lf 16711852233)) (lf 8389615723)) (node (node (lf 1243039678521868306) (lf 6198817663272125448220) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 94905178124558541550665754) (lf 1153030368271532102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 105784551419033653416149022) (lf 70927023841401)) (node (node (lf 990895282651873420) (lf 1080966176425066536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543153) (lf 1071931485487497224) (lf 4362543153) (lf 4362543153)) (lf 8121016361) (lf 3178789)) (node (node (lf 96768366002312) (lf 8265006138411358617658) (lf 96768366002312) (lf 96768366002312)) (node (lf 15906611405) (lf 8117459189826991996954) (lf 15906611405) (lf 15906611405)) (lf 8855513644349823500462) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 837764098355052588) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 417811) (lf 999897532962947084) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 1062971565098647632) (lf 6376087579) (lf 6376087579)) (lf 68727732019293)) (node (node (lf 10268893321) (lf 8264916049926136627228) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 140749501890640) (lf 68723570860077) (lf 68723570860077)) (lf 9371950412022486253726) (lf 141304358904033)) (node (node (lf 6509813789) (lf 9298167911833444024360) (lf 6509813789) (lf 6509813789)) (node (lf 581699) (lf 8707556834106585333772) (lf 581699) (lf 581699)) (lf 8255299691) (lf 3522871)) (node (node (lf 3288702989) (lf 1080990367828721736) (lf 3288702989) (lf 3288702989)) (node (lf 53331750412361) (lf 8117414165925346115632) (lf 53331750412361) (lf 53331750412361)) (lf 2023669) (lf 3482023))) (node (node (node (lf 918828891648401540) (lf 131954281414720) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515687) (lf 891811144321777712) (lf 1515687) (lf 1515687)) (lf 68725987057749) (lf 141304224719069)) (node (node (lf 981871590655615122) (lf 8265096193911231774748) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100906021021) (lf 6493947543058389352456) (lf 139100906021021) (lf 139100906021021)) (lf 140752589668572) (lf 3383707)) (node (node (lf 1859747) (lf 8264952087519248678956) (lf 1859747) (lf 1859747)) (node (lf 127007486189767) (lf 8117459182130410602508) (lf 127007486189767) (lf 127007486189767)) (lf 1639378441399468076) (lf 3293511)) (node (node (lf 130304812916909) (lf 1117024664419237990) (lf 130304812916909) (lf 130304812916909)) (node (lf 7852499029) (lf 8191345257408394657840) (lf 7852499029) (lf 7852499029)) (lf 8389599349) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 61027123601455) (lf 630578718045208584) (lf 61027123601455) (lf 61027123601455)) (node (lf 1810645) (lf 8781650074967428808752) (lf 1810645) (lf 1810645)) (lf 8389566517)) (node (node (lf 11745353873) (lf 1035937875122503752) (lf 11745353873) (lf 11745353873)) (node (lf 1466519) (lf 1112510066051481648) (lf 1466519) (lf 1466519)) (lf 12839366271999406669852) (lf 139104664527069)) (node (node (lf 237595) (lf 9150611967044938924060) (lf 237595) (lf 237595)) (node (lf 139101174472861) (lf 8191047997842755108872) (lf 139101174472861) (lf 139101174472861)) (lf 15504007331) (lf 3293449)) (node (node (lf 6778429485) (lf 9150449846254446313516) (lf 6778429485) (lf 6778429485)) (node (lf 1035945575462789254) (lf 990868890010124300) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104396091565) (lf 3162443))) (node (node (node (lf 1155205) (lf 900803498022076440) (lf 1155205) (lf 1155205)) (node (lf 16040583343) (lf 98415418146824) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 8707854098070271393852) (lf 16711868629) (lf 16711868629)) (lf 2040055)) (node (node (lf 679955) (lf 6862891440528599253016) (lf 679955) (lf 679955)) (node (lf 16711622837) (lf 1112518862949941308) (lf 16711622837) (lf 16711622837)) (lf 9298167940976811278492) (lf 141304358985967)) (node (node (lf 4093878285) (lf 1144046257351671838) (lf 4093878285) (lf 4093878285)) (node (lf 12819325103) (lf 8781496930589865377800) (lf 12819325103) (lf 12819325103)) (lf 127008828350631) (lf 3244315)) (node (node (lf 3288670217) (lf 1080969475765305396) (lf 3288670217) (lf 3288670217)) (node (lf 12175328519692063621130) (lf 8117360110635189665818) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 13503584176538181550126) (lf 3539287))) (node (node (node (lf 22541666164743) (lf 1144000076923781148) (lf 22541666164743) (lf 22541666164743)) (node (lf 106114751766673) (lf 891811141905858572) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253227720) (lf 9445723866517553774662) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 17114833147)) (node (node (lf 10671562903) (lf 6641584557038233780252) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 122057803939920) (lf 138001394393243) (lf 138001394393243)) (lf 123710025195679) (lf 70927023611969)) (node (node (lf 6375596059) (lf 9298023796645367906344) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 9445723832432693313544) (lf 141300197744817) (lf 141300197744817)) (lf 8120770601) (lf 3359023)) (node (node (lf 12550791341) (lf 1144046259230720058) (lf 12550791341) (lf 12550791341)) (node (lf 6376005711) (lf 990876586591518746) (lf 6376005711) (lf 6376005711)) (lf 132507192107185) (lf 3309929))) (node (node (node (lf 7379454317793767399556) (lf 1144008873016803372) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 466997) (lf 1112519959240359948) (lf 466997) (lf 466997)) (node (lf 16846135515) (lf 1153052355081388112) (lf 16846135515) (lf 16846135515)) (lf 68726792364093)) (node (node (lf 85232590831888008332066826) (lf 6862999529118679597084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221912093) (lf 1112519964609069148) (lf 35738221912093) (lf 35738221912093)) (lf 70925010329681) (lf 141303956250817)) (node (node (lf 6510092317) (lf 9298185926231953539112) (lf 6510092317) (lf 6510092317)) (node (lf 15369674957) (lf 8191147079233580695564) (lf 15369674957) (lf 15369674957)) (lf 1941739) (lf 3277117)) (node (node (lf 4094009357) (lf 1144046260975550548) (lf 4094009357) (lf 4094009357)) (node (lf 184724396580936) (lf 891809488611885104) (lf 184724396580936) (lf 184724396580936)) (lf 2056439) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3309953) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 806229004821676040) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 891816085681651772) (lf 1761367) (lf 1761367)) (lf 16712114389)) (node (node (lf 95668115996806) (lf 131956428898400) (lf 95668115996806) (lf 95668115996806)) (node (lf 1368215) (lf 1071955129416925232) (lf 1368215) (lf 1368215)) (lf 12839492374438441811996) (lf 9445872513900345131228)) (node (node (lf 1946378253) (lf 1117024659453181980) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808194401697948) (lf 7305703361494888349704) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 827491) (lf 3244301)) (node (node (lf 1315106070263595042) (lf 1080987067414741036) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 44535120453641) (lf 1152998479011381260) (lf 44535120453641) (lf 44535120453641)) (lf 9298240007368016167116) (lf 3178833))) (node (node (node (lf 4764803079) (lf 131951597060120) (lf 4764803079) (lf 4764803079)) (node (lf 11215908654132681343016) (lf 1112510063367127048) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255833) (lf 8781650081564498575420) (lf 15101255833) (lf 15101255833)) (lf 8658034805)) (node (node (lf 14161240211) (lf 6641602569237720039448) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 135802974240838) (lf 12416524441) (lf 12416524441)) (lf 53332690001999) (lf 140204578824415)) (node (node (lf 103914386186381) (lf 8486276985408123666472) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 8191246156226359771144) (lf 17114325167) (lf 17114325167)) (lf 1108012517094375590) (lf 3440927)) (node (node (lf 3825606697) (lf 1080987067951611956) (lf 3825606697) (lf 3825606697)) (node (lf 1794255) (lf 9445525683944693301274) (lf 1794255) (lf 1794255)) (lf 140203907735759) (lf 3277149))) (node (node (node (lf 1188989886728839174) (lf 1008898685172187176) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 132504104607889) (lf 76973800554508) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253129368) (lf 8781713137456840015942) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114816747)) (node (node (lf 10671546503) (lf 8412471988117571960860) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 129750358917200) (lf 35738222026805) (lf 35738222026805)) (lf 140202699612319) (lf 70926620958785)) (node (node (lf 10551960982613777399830) (lf 8265096200508301541416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197695665) (lf 8781713103371979554824) (lf 141300197695665) (lf 141300197695665)) (lf 1621361843396739112) (lf 3211569)) (node (node (lf 102266259734690) (lf 9298167925027583557696) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449862223) (lf 1153006175592775706) (lf 7449862223) (lf 7449862223)) (lf 1153054011731837104) (lf 3244397))) (node (node (node (lf 147336437276682) (lf 131953476108340) (lf 147336437276682) (lf 147336437276682)) (node (lf 1098981675520925874) (lf 846775146571595802) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070875) (lf 8781713149551467921500) (lf 14967070875) (lf 14967070875)) (lf 114852565098911132447113276)) (node (node (lf 87421711769747) (lf 9150395794262824747036) (lf 87421711769747) (lf 87421711769747)) (node (lf 95509714830349899919622172) (lf 7305541231908302716936) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6510321745) (lf 9482770506747171569856)) (node (node (lf 1297089473536049180) (lf 1117024660258488360) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 125358554284164) (lf 7305757406889440149516) (lf 125358554284164) (lf 125358554284164)) (lf 1925347) (lf 3375425)) (node (node (lf 12685025453) (lf 1117024664016584800) (lf 12685025453) (lf 12685025453)) (node (lf 14698586323) (lf 8781541988576371720240) (lf 14698586323) (lf 14698586323)) (lf 2056419) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 1008889885857701912) (lf 1204357) (lf 1204357)) (node (lf 11879702695) (lf 792708309194244104) (lf 11879702695) (lf 11879702695)) (node (lf 14967038163) (lf 8781541995173441486908) (lf 14967038163) (lf 14967038163)) (lf 16980549813)) (node (node (lf 113261375897734) (lf 131956831551590) (lf 113261375897734) (lf 113261375897734)) (node (lf 1515577) (lf 103359462211635) (lf 1515577) (lf 1515577)) (lf 139103322218709) (lf 9335178535360133824700)) (node (node (lf 51129237069837) (lf 6641602572536254922782) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 8707655911099364409352) (lf 4228341807) (lf 4228341807)) (lf 16443613413) (lf 3178773)) (node (node (lf 11745435815) (lf 9298276000423524368428) (lf 11745435815) (lf 11745435815)) (node (lf 1646791) (lf 8707863078881247084556) (lf 1646791) (lf 1646791)) (lf 9298226494919463764140) (lf 3293521))) (node (node (node (lf 11208302727) (lf 783712106733486108) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381414440) (lf 1153019920025387016) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101239497) (lf 990900775847329862) (lf 15101239497) (lf 15101239497)) (lf 16712114361)) (node (node (lf 5704687641) (lf 1080973871932833816) (lf 5704687641) (lf 5704687641)) (node (lf 1531963) (lf 1112518863621029958) (lf 1531963) (lf 1531963)) (lf 69825364451415) (lf 9445881518900173848766)) (node (node (lf 103364630364300) (lf 1080962877890134056) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362575921) (lf 990866690986868744) (lf 4362575921) (lf 4362575921)) (lf 6913040457) (lf 3277089)) (node (node (lf 101716705222793) (lf 9298194940028278063156) (lf 101716705222793) (lf 101716705222793)) (node (lf 1810637) (lf 8707709964190497603610) (lf 1810637) (lf 1810637)) (lf 140203773452463) (lf 3211615))) (node (node (node (lf 110510650499207) (lf 1116985076229275688) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466419) (lf 990868891822161932) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 1062970465587003472) (lf 6241869851) (lf 6241869851)) (lf 16846119099)) (node (node (lf 204823) (lf 9297915703657241051164) (lf 204823) (lf 204823)) (node (lf 33539064504365) (lf 130849870561360) (lf 33539064504365) (lf 33539064504365)) (lf 9371954918371161194654) (lf 141304359002305)) (node (node (lf 14966579351) (lf 1080981569588084776) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231151792) (lf 7305604284502109274124) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315742819) (lf 3359031)) (node (node (lf 128655344124066) (lf 8486511190180933402696) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040845519) (lf 9445723842328297963546) (lf 16040845519) (lf 16040845519)) (lf 140753663525040) (lf 3162479))) (node (node (node (lf 95118293082253) (lf 1135009370343440442) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123072213014) (lf 1071955127940530202) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1810525) (lf 139105067180253)) (node (node (lf 120407194820755) (lf 9150449837458353291292) (lf 120407194820755) (lf 120407194820755)) (node (lf 139100906021045) (lf 8707493781512778776584) (lf 139100906021045) (lf 139100906021045)) (lf 141302345490653) (lf 3162371)) (node (node (lf 319523) (lf 9372062974519473537064) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 8707709956493916209164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1639370194860933164) (lf 3547567)) (node (node (lf 15906349229) (lf 9150621013826612281444) (lf 15906349229) (lf 15906349229)) (node (lf 981902380739747986) (lf 1062946276331094064) (lf 981902380739747986) (lf 981902380739747986)) (lf 1859763) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 711652313672171544) (lf 1335443) (lf 1335443)) (node (lf 1564847) (lf 891811141637423112) (lf 1564847) (lf 1564847)) (node (lf 122609976631495) (lf 1062952873400860732) (lf 122609976631495) (lf 122609976631495)) (lf 991351)) (node (node (lf 96766755176584) (lf 1135043455203901560) (lf 96766755176584) (lf 96766755176584)) (node (lf 3825541145) (lf 990895284127760444) (lf 3825541145) (lf 3825541145)) (lf 139103053652125) (lf 70927023726655)) (node (node (lf 761885) (lf 9371720695450234617886) (lf 761885) (lf 761885)) (node (lf 12953575611) (lf 846751502105542664) (lf 12953575611) (lf 12953575611)) (lf 7449927751) (lf 3326229)) (node (node (lf 15503581351) (lf 7084387492795500675124) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 9445795892225754628108) (lf 745551) (lf 745551)) (lf 69826438291503) (lf 3391829))) (node (node (node (lf 1630343) (lf 900805697045331996) (lf 1630343) (lf 1630343)) (node (lf 106114751783057) (lf 806241099718197260) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852185) (lf 1153030364848586822) (lf 16711852185) (lf 16711852185)) (lf 8389615675)) (node (node (lf 1243039680132513810) (lf 6641539521041959993372) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 11585104750433446281242) (lf 120952453726259) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 105785658228184424664186910) (lf 70927023841377)) (node (node (lf 990895282651873420) (lf 9297996775047603634216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575985) (lf 1152996279988125704) (lf 8657575985) (lf 8657575985)) (lf 6912811049) (lf 3195173)) (node (node (lf 101166412513416) (lf 1080969476167958586) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832738445) (lf 8191246166121964421146) (lf 14832738445) (lf 14832738445)) (lf 9372026984762365821102) (lf 3342687))) (node (node (node (lf 7379382255801213173892) (lf 864785696119324716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482931) (lf 999876091076919308) (lf 1482931) (lf 1482931)) (node (lf 6107586587) (lf 1071978764487606352) (lf 6107586587) (lf 6107586587)) (lf 70926889492573)) (node (node (lf 12416393353) (lf 8486276978811053899804) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 140746079264848) (lf 68723570860061) (lf 68723570860061)) (lf 1843297) (lf 141304358904001)) (node (node (lf 6509813785) (lf 9371954888128416448552) (lf 6509813785) (lf 6509813785)) (node (lf 680003) (lf 6936768482219049484300) (lf 680003) (lf 680003)) (lf 13355992209000642732130) (lf 3359035)) (node (node (lf 7315267629) (lf 9298194951023394340936) (lf 7315267629) (lf 7315267629)) (node (lf 1513262256791076936) (lf 8191201142220318539824) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056437) (lf 3359091))) (node (node (node (lf 918828892453732493) (lf 1116998270368809024) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515671) (lf 1112497971423395888) (lf 1515671) (lf 1515671)) (lf 53332555767837) (lf 141304224719037)) (node (node (lf 981886983952629915) (lf 8412724189696705167388) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557138589) (lf 6936669400828223897608) (lf 106115557138589) (lf 106115557138589)) (lf 15504023779) (lf 3178761)) (node (node (lf 3557105699) (lf 8486313016404165951532) (lf 3557105699) (lf 3557105699)) (node (lf 127008023060679) (lf 8191246158425383026700) (lf 127008023060679) (lf 127008023060679)) (lf 139104127639781) (lf 3342663)) (node (node (lf 130304007577741) (lf 1135043461646352504) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287651155091538) (lf 8707854091473201627184) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 8121131109) (lf 3391869))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 1360121175547961382) (lf 806221308240166920) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 16443482325) (lf 9445732861622180626480) (lf 16443482325) (lf 16443482325)) (lf 7852433461)) (node (node (lf 13892837521) (lf 131954818285640) (lf 13892837521) (lf 13892837521)) (node (lf 1564839) (lf 999897535378866224) (lf 1564839) (lf 1564839)) (lf 105181121531399715726983196) (lf 139104664527037)) (node (node (lf 1946378253) (lf 1080990364875931676) (lf 1946378253) (lf 1946378253)) (node (lf 139100905971885) (lf 8707556831907562078216) (lf 139100905971885) (lf 139100905971885)) (lf 1053968771944571042) (lf 3326217)) (node (node (lf 1315079681447624738) (lf 9298023798844391161900) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 1035945575865442438) (lf 999876089399083020) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139104127590605) (lf 3195211))) (node (node (node (lf 1105927) (lf 954846693550620696) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 74774777298952) (lf 1450033) (lf 1450033)) (node (lf 14430150809) (lf 8781641074365243818044) (lf 14430150809) (lf 14430150809)) (lf 2089207)) (node (node (lf 1812127763) (lf 8264843990133075312664) (lf 1812127763) (lf 1812127763)) (node (lf 12953526441) (lf 1153024870713393212) (lf 12953526441) (lf 12953526441)) (lf 9298154428528259072156) (lf 141304358985951)) (node (node (lf 6241361933) (lf 6641602578033813061672) (lf 6241361933) (lf 6241361933)) (node (lf 12819325087) (lf 9445579717244617195528) (lf 12819325087) (lf 12819325087)) (lf 131407143297191) (lf 3277083)) (node (node (lf 401449) (lf 9298023803242437673012) (lf 401449) (lf 401449)) (node (lf 1695949) (lf 8191147086930162090010) (lf 1695949) (lf 1695949)) (lf 140203907735787) (lf 3178845))) (node (node (node (lf 40134926082057) (lf 774711504548495400) (lf 40134926082057) (lf 40134926082057)) (node (lf 132503030833297) (lf 891789700019830796) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008923978503880856) (lf 8707863110767084290118) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980599019)) (node (node (lf 10268893319) (lf 7084306414808068325404) (lf 10268893319) (lf 10268893319)) (node (lf 16845856923) (lf 135804584968272) (lf 16845856923) (lf 16845856923)) (lf 140202833862863) (lf 70926889590881)) (node (node (lf 6375596055) (lf 9371810772940340330536) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 8707863076682223829000) (lf 106115557171377) (lf 106115557171377)) (lf 1621361843396968520) (lf 3440943)) (node (node (lf 15772016813) (lf 1080973874617188416) (lf 15772016813) (lf 15772016813)) (node (lf 7449747535) (lf 999883785980477466) (lf 7449747535) (lf 7449747535)) (lf 141303419363505) (lf 3441003))) (node (node (node (lf 106507) (lf 864786795630952494) (lf 106507) (lf 106507)) (node (lf 499765) (lf 1153019920293822476) (lf 499765) (lf 499765)) (node (lf 14832853147) (lf 8707863122861712195676) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419772)) (node (node (lf 85232590957989897477251082) (lf 7084360458003596869660) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311917) (lf 5682227753418909384712) (lf 68723839311917) (lf 68723839311917)) (lf 6510338129) (lf 141303419248833)) (node (node (lf 6510092313) (lf 1080990365681238056) (lf 6510092313) (lf 6510092313)) (node (lf 125358554317000) (lf 8707655913298387664908) (lf 125358554317000) (lf 125358554317000)) (lf 16040943843) (lf 3309885)) (node (node (lf 7315365933) (lf 1144046261109768278) (lf 7315365933) (lf 7315365933)) (node (lf 5839167571) (lf 8117459201921619902512) (lf 5839167571) (lf 5839167571)) (lf 2023651) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 16107307019) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 1112473779482869768) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 8117459208518689669180) (lf 52232641470535) (lf 52232641470535)) (lf 16712114357)) (node (node (lf 113260302041222) (lf 1117015862554853472) (lf 113260302041222) (lf 113260302041222)) (node (lf 2023591) (lf 1153019922709741616) (lf 2023591) (lf 2023591)) (lf 139103322218715) (lf 9445872513900345131196)) (node (node (lf 4093878299) (lf 1144046257217454108) (lf 4093878299) (lf 4093878299)) (node (lf 4362592315) (lf 792708306576998408) (lf 4362592315) (lf 4362592315)) (lf 893029) (lf 3260685)) (node (node (lf 1315106070263595048) (lf 9298167914032467279916) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 4899528713) (lf 8191345237617185357836) (lf 4899528713) (lf 4899528713)) (lf 9298240007368016167084) (lf 3211601))) (node (node (node (lf 4764917767) (lf 1116976280136253464) (lf 4764917767) (lf 4764917767)) (node (lf 11215908654132681343016) (lf 999897532694511624) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711868617) (lf 9445732868219250393148) (lf 16711868617) (lf 16711868617)) (lf 13872528070710259515448)) (node (node (lf 945853788618670227) (lf 6862963498122637312024) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622825) (lf 1112510067527876678) (lf 16711622825) (lf 16711622825)) (lf 69825498701911) (lf 9445881521099734106334)) (node (node (lf 121506572230797) (lf 1080958479843557416) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 8707754990291166740488) (lf 17114325151) (lf 17114325151)) (lf 1108016365720617126) (lf 3178785)) (node (node (lf 3288670217) (lf 9298167918430513791028) (lf 3288670217) (lf 3288670217)) (node (lf 1925327) (lf 7305757414586021543962) (lf 1925327) (lf 1925327)) (lf 140203907735727) (lf 3293533))) (node (node (node (lf 9740205152083657170950) (lf 1026913083681701928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8855301943827497320616) (lf 135799081926668) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867118911640) (lf 9445795924111591833670) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17114816731)) (node (node (lf 14429708439) (lf 8486258964412544385052) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 135805524607056) (lf 35738222026797) (lf 35738222026797)) (lf 140202699579551) (lf 14167680482238421270592)) (node (node (lf 10671579287) (lf 8486457129393218813992) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118384) (lf 9445795890026731372552) (lf 869299194305118384) (lf 869299194305118384)) (lf 1621361843262521384) (lf 3244337)) (node (node (lf 128654538801314) (lf 1117024661869101120) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972615) (lf 8191345245313766752282) (lf 14966972615) (lf 14966972615)) (lf 132507124990128) (lf 3260781))) (node (node (node (lf 147337511018506) (lf 864793392700719162) (lf 147337511018506) (lf 147337511018506)) (node (lf 134152768102578) (lf 891811142845382682) (lf 134152768102578) (lf 134152768102578)) (node (lf 14698569883) (lf 9445795936206219739228) (lf 14698569883) (lf 14698569883)) (lf 114852675792886373586534460)) (node (node (lf 102815008792731) (lf 8264979100320919928860) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899516968988) (lf 630578719991365640) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8657838173) (lf 9482770506746634698944)) (node (node (lf 1297089473536049176) (lf 1135039058768003112) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 125358554316932) (lf 846753701128798220) (lf 125358554316932) (lf 125358554316932)) (lf 2056427) (lf 3408193)) (node (node (lf 11879686285) (lf 1135039062526099552) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 9445624775231123537968) (lf 14295916691) (lf 14295916691)) (lf 2056403) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1008892084880957468) (lf 1335429) (lf 1335429)) (node (lf 12819243183) (lf 1112485874110955528) (lf 12819243183) (lf 12819243183)) (node (lf 14430134471) (lf 9445624781828193304636) (lf 14430134471) (lf 14430134471)) (lf 16443547861)) (node (node (lf 9731940489) (lf 136355549151352) (lf 9731940489) (lf 9731940489)) (node (lf 4362543157) (lf 103366106153020) (lf 4362543157) (lf 4362543157)) (lf 139103322218701) (lf 9445872510601273245884)) (node (node (lf 51131384569883) (lf 7084324430306089467934) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341791) (lf 8781442887394336833544) (lf 4228341791) (lf 4228341791)) (lf 134156258156770) (lf 3195157)) (node (node (lf 11342766215) (lf 9372062976718496792620) (lf 11342766215) (lf 11342766215)) (node (lf 13490512009) (lf 8781650055176219508748) (lf 13490512009) (lf 13490512009)) (lf 9298240007367613317292) (lf 3342673))) (node (node (node (lf 13355786375) (lf 810733704497758236) (lf 13355786375) (lf 13355786375)) (node (lf 97318524526737) (lf 806229005090111500) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711950549) (lf 999907975236288582) (lf 16711950549) (lf 16711950549)) (lf 17249018041)) (node (node (lf 5704687645) (lf 1080987066072563736) (lf 5704687645) (lf 5704687645)) (node (lf 11584834534455804051482) (lf 1071965574978715718) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 69825364451359) (lf 9408965512754617893054)) (node (node (lf 120956816408716) (lf 9297969753449839362088) (lf 120956816408716) (lf 120956816408716)) (node (lf 70922862567473) (lf 999873890375827464) (lf 70922862567473) (lf 70922862567473)) (lf 6913040425) (lf 3293473)) (node (node (lf 828759099802173576) (lf 1135039059573309492) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1941709) (lf 9445579727140221845530) (lf 1941709) (lf 1941709)) (lf 9372026984762366017742) (lf 3277151))) (node (node (node (lf 110510650499205) (lf 1134999474738790440) (lf 110510650499205) (lf 110510650499205)) (node (lf 434227) (lf 1112510063635562508) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 1071977664975962192) (lf 6376087635) (lf 6376087635)) (lf 9372081034554964132026)) (node (node (lf 204809) (lf 6641602571436743295004) (lf 204809) (lf 204809)) (node (lf 33539064504349) (lf 135805658841168) (lf 33539064504349) (lf 33539064504349)) (lf 9371954918371161129118) (lf 141304358969585)) (node (node (lf 14966841503) (lf 1080987067146305576) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119024) (lf 693631313797922828) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8255283307) (lf 3408183)) (node (node (lf 1417261) (lf 1080987069293789256) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 7305757426680649449520) (lf 1827023) (lf 1827023)) (lf 1007733) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 1008911879311720512) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515699) (lf 846775148047990832) (lf 1515699) (lf 1515699)) (lf 53332555817045) (lf 139105067180221)) (node (node (lf 120409073901723) (lf 9298023790048298139676) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399599773) (lf 8781280757807751200776) (lf 103916399599773) (lf 103916399599773)) (lf 17248821471) (lf 3227907)) (node (node (lf 811043) (lf 9372080988917983051816) (lf 811043) (lf 811043)) (node (lf 98530627489893313900199942) (lf 9445579719443640451084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1639378441399517228) (lf 3162439)) (node (node (lf 15906218125) (lf 1117024664285020260) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 1071953475720052784) (lf 1744981) (lf 1744981)) (lf 9224480056518695862450) (lf 3187075)))) (node (node (node (node (lf 89070240841860) (lf 756688309945958424) (lf 89070240841860) (lf 89070240841860)) (node (lf 16040583343) (lf 891787500996575240) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 1071960072789819452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503)) (node (node (lf 1204243) (lf 1144052853481914492) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 999902483382517820) (lf 12953526453) (lf 12953526453)) (lf 9298167940976811344076) (lf 69826438225983)) (node (node (lf 4093878285) (lf 6862999530218191224862) (lf 4093878285) (lf 4093878285)) (node (lf 12953575599) (lf 8117414143935113560072) (lf 12953575599) (lf 12953575599)) (lf 6912794663) (lf 3227927)) (node (node (lf 1384489) (lf 8264979113515059462196) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 9445804899425009385484) (lf 876623) (lf 876623)) (lf 13503584176538450182222) (lf 3424597))) (node (node (node (lf 13355901063) (lf 1008892088102420508) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849681) (lf 792710508217499660) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950537) (lf 8191345269503022563398) (lf 16711950537) (lf 16711950537)) (lf 8523833435)) (node (node (lf 1243039680132513816) (lf 7895918118056491204636) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 12819341499) (lf 120958292295760) (lf 12819341499) (lf 12819341499)) (lf 105785658228184424664121374) (lf 70927023841345)) (node (node (lf 120958896808076) (lf 8265006128515753967656) (lf 120958896808076) (lf 120958896808076)) (node (lf 96718788228421268288241712) (lf 8191345235418162102280) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8121000009) (lf 3227941)) (node (node (lf 828759099802173576) (lf 1080987068354265146) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906480269) (lf 8707755000186771390490) (lf 15906480269) (lf 15906480269)) (lf 9372026984762097385646) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 1008900884195442732) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1532083) (lf 1112511163147206668) (lf 1532083) (lf 1532083)) (node (lf 8255135771) (lf 1153043558988234832) (lf 8255135771) (lf 8255135771)) (lf 70926889492541)) (node (node (lf 101165338640520) (lf 9150359765465805717532) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977645) (lf 999920075568562268) (lf 35738221977645) (lf 35738221977645)) (lf 53332690051153) (lf 141304224751857)) (node (node (lf 6510092319) (lf 8486529186987256873000) (lf 6510092319) (lf 6510092319)) (node (lf 811075) (lf 7305703363693911605260) (lf 811075) (lf 811075)) (lf 16040960235) (lf 3391803)) (node (node (lf 33538393350157) (lf 1117024662405972040) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513262256791076936) (lf 8707709976285125509168) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2007267) (lf 3391859))) (node (node (node (lf 918828892453707908) (lf 1135012668878323776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2023609) (lf 98418102501424) (lf 2023609) (lf 2023609)) (lf 68725987057693) (lf 141304224653533)) (node (node (lf 981886983818403986) (lf 1080987066340999196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472885) (lf 7305604282303086018568) (lf 139101174472885) (lf 139101174472885)) (lf 15772459235) (lf 3211529)) (node (node (lf 3557138473) (lf 8264979109117012951084) (lf 3557138473) (lf 3557138473)) (node (lf 1035945575865450695) (lf 8707754992490189996044) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 139104127639725) (lf 3375433)) (node (node (lf 130304812884109) (lf 1144050660901109880) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804051) (lf 8781641067768174051376) (lf 14832804051) (lf 14832804051)) (lf 8121131061) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 11142328850567662002214) (lf 630578722608611336) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 2007253) (lf 8781713125362212110384) (lf 2007253) (lf 2007253)) (lf 16980582645)) (node (node (lf 13892968593) (lf 131955623592020) (lf 13892968593) (lf 13892968593)) (node (lf 1564823) (lf 1112511165563125808) (lf 1564823) (lf 1564823)) (lf 12839492374438441861148) (lf 139104664395965)) (node (node (lf 4093878299) (lf 9150620974244193681436) (lf 4093878299) (lf 4093878299)) (node (lf 139100905906333) (lf 8781343808202534502408) (lf 139100905906333) (lf 139100905906333)) (lf 1876069) (lf 3178765)) (node (node (lf 1315106069726691362) (lf 9371810775139363586092) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 1646665) (lf 1062926485121794060) (lf 1646665) (lf 1646665)) (lf 139104127590573) (lf 3260747))) (node (node (node (lf 1543577607) (lf 963853892805378072) (lf 1543577607) (lf 1543577607)) (node (lf 26941189365801) (lf 135798813491208) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255881) (lf 9445723861019995635772) (lf 15101255881) (lf 15101255881)) (lf 2023655)) (node (node (lf 5570256915) (lf 1080950782188306456) (lf 5570256915) (lf 5570256915)) (node (lf 12953526425) (lf 1153057306910392380) (lf 12953526425) (lf 12953526425)) (lf 9298167940976408625308) (lf 141304358887647)) (node (node (lf 6241624093) (lf 7084324435803647606824) (lf 6241624093) (lf 6241624093)) (node (lf 17114325179) (lf 891787498379329544) (lf 17114325179) (lf 17114325179)) (lf 1108016365720846534) (lf 3293467)) (node (node (lf 466985) (lf 8486403092794760036404) (lf 466985) (lf 466985)) (node (lf 1794253) (lf 8707655920994969059354) (lf 1794253) (lf 1794253)) (lf 140203907735783) (lf 3195229))) (node (node (node (lf 1188972293469052934) (lf 864783497096069160) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751733905) (lf 1112497969007476748) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867253227672) (lf 8781650087062056714310) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599003)) (node (node (lf 10671546515) (lf 7822176177757792567324) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 129749620490291) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140202833862815) (lf 70926889590849)) (node (node (lf 6375858207) (lf 8486403086197690269736) (lf 6375858207) (lf 6375858207)) (node (lf 141300197728441) (lf 8781650052977196253192) (lf 141300197728441) (lf 141300197728441)) (lf 1621361843396968488) (lf 3457327)) (node (node (lf 15772115117) (lf 8412724209487914467392) (lf 15772115117) (lf 15772115117)) (node (lf 6375989319) (lf 1062934181703188506) (lf 6375989319) (lf 6375989319)) (lf 141303419347121) (lf 3178861))) (node (node (node (lf 221195) (lf 864790094165835828) (lf 221195) (lf 221195)) (node (lf 103366442524850) (lf 806241100657721370) (lf 103366442524850) (lf 103366442524850)) (node (lf 14967070931) (lf 8781650099156684619868) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658288700)) (node (node (lf 85232590957988797898440714) (lf 8264952078723155656732) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 6493884492663606050824) (lf 68723570810909) (lf 68723570810909)) (lf 8657838175) (lf 9482770506747171700960)) (node (node (lf 1297071879068287000) (lf 9150620980841263448104) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 116561924391044) (lf 8781442889593360089100) (lf 116561924391044) (lf 116561924391044)) (lf 16846282987) (lf 3326269)) (node (node (lf 7315234829) (lf 1080989269927690336) (lf 7315234829) (lf 7315234829)) (node (lf 102157552558725185994768402) (lf 8191246178216592326704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2023635) (lf 3252619)))) (node (node (node (node (lf 9518817198302440800262) (lf 16107307075) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1450159) (lf 792708304630841352) (lf 1450159) (lf 1450159)) (node (lf 52232641372183) (lf 8191246184813662093372) (lf 52232641372183) (lf 52232641372183)) (lf 16980549861)) (node (node (lf 113261375783046) (lf 1135030261064368224) (lf 113261375783046) (lf 113261375783046)) (node (lf 2023575) (lf 891816092325429308) (lf 2023575) (lf 2023575)) (lf 123709890977949) (lf 9445872513900345000124)) (node (node (lf 6241361947) (lf 8264898036627138740254) (lf 6241361947) (lf 6241361947)) (node (lf 4362592303) (lf 8117360100739585015816) (lf 4362592303) (lf 4362592303)) (lf 958565) (lf 3293453)) (node (node (lf 3154452519) (lf 1117024660526923820) (lf 3154452519) (lf 3154452519)) (node (lf 5436416009) (lf 8707854071681992327180) (lf 5436416009) (lf 5436416009)) (lf 8855504637150434525356) (lf 3244369))) (node (node (node (lf 4765048839) (lf 756690508969213980) (lf 4765048839) (lf 4765048839)) (node (lf 1369121227842879528) (lf 1062947927477813256) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430052505) (lf 8781713131959281877052) (lf 14430052505) (lf 14430052505)) (lf 17249018101)) (node (node (lf 3557007385) (lf 1080958478769815576) (lf 3557007385) (lf 3557007385)) (node (lf 16711622809) (lf 999907980940656710) (lf 16711622809) (lf 16711622809)) (lf 53332690001951) (lf 9445881521099734106302)) (node (node (lf 121508719730843) (lf 6862999535715749363752) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 8781541966586139164680) (lf 1581121) (lf 1581121)) (lf 9076870067985174806694) (lf 3211553)) (node (node (lf 3825541129) (lf 1080989266974900276) (lf 3825541129) (lf 3825541129)) (node (lf 1925339) (lf 846761397710192666) (lf 1925339) (lf 1925339)) (lf 131407411994799) (lf 3342685))) (node (node (node (lf 9740205152083657170950) (lf 1035920282936459304) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8855301943827497287824) (lf 990868890009886732) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794139) (lf 9445804931310846591046) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 14429642887) (lf 1080956280014962716) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 130849266335795) (lf 35738222026781) (lf 35738222026781)) (lf 9371954918371161194702) (lf 14167680482238152835136)) (node (node (lf 12819095707) (lf 1080980470076440616) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 9445804897225986129928) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1925227) (lf 3309873)) (node (node (lf 128655344124076) (lf 1135039060378615872) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714439) (lf 8707854079378573721626) (lf 16040714439) (lf 16040714439)) (lf 1153054011731837104) (lf 3309933))) (node (node (node (lf 1206988891270258698) (lf 1008908580776837178) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 134153036538034) (lf 1112497969947000858) (lf 134153036538034) (lf 134153036538034)) (node (lf 16846119067) (lf 8781713150650979549278) (lf 16846119067) (lf 16846119067)) (lf 141304224768221)) (node (node (lf 120409073885339) (lf 8265006121918684200988) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557187741) (lf 8117197971152999383048) (lf 106115557187741) (lf 106115557187741)) (lf 8657838161) (lf 9482770504547611443392)) (node (node (lf 1297089473536032792) (lf 1144046258022760488) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1630279) (lf 8117414146134136815628) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 3440961)) (node (node (lf 15906250925) (lf 1144046261780856928) (lf 15906250925) (lf 15906250925)) (node (lf 14698602707) (lf 990888681219424304) (lf 14698602707) (lf 14698602707)) (lf 2056371) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 131956831207435) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 846775145363636232) (lf 16040468655) (lf 16040468655)) (node (lf 14967038151) (lf 990895278289190972) (lf 14967038151) (lf 14967038151)) (lf 16443547829)) (node (node (lf 11879456909) (lf 138554572406908) (lf 11879456909) (lf 11879456909)) (node (lf 3825639465) (lf 103362079621180) (lf 3825639465) (lf 3825639465)) (lf 139103322218653) (lf 2089087)) (node (node (lf 237581) (lf 8264916051025648255006) (lf 237581) (lf 237581)) (node (lf 8523341883) (lf 9445525674049088651272) (lf 8523341883) (lf 8523341883)) (lf 1892455) (lf 3227925)) (node (node (lf 15503532199) (lf 9372080991117006307372) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 9445732841830971326476) (lf 13490512009) (lf 13490512009)) (lf 1957999) (lf 3227987))) (node (node (node (lf 1237127) (lf 837755302262030364) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 1112473779751305228) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101239449) (lf 1062958370958999622) (lf 15101239449) (lf 15101239449)) (lf 1153058410315284664)) (node (node (lf 1243022086335823890) (lf 1144046256949018648) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 11585104751533025091634) (lf 1112519963132674118) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 105785658228184424664186958) (lf 2105473)) (node (node (lf 120958896808090) (lf 7084387486198430908456) (lf 120958896808090) (lf 120958896808090)) (node (lf 8657575997) (lf 1062924286098538504) (lf 8657575997) (lf 8657575997)) (lf 8121016393) (lf 3326241)) (node (node (lf 101166882300070) (lf 1144046258828066868) (lf 101166882300070) (lf 101166882300070)) (node (lf 1679501) (lf 891797393983979546) (lf 1679501) (lf 1679501)) (lf 9372026984762366017710) (lf 3293535))) (node (node (node (lf 92919001391241) (lf 810742500590780460) (lf 92919001391241) (lf 92919001391241)) (node (lf 483379) (lf 999876089398845452) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 1153042459476590672) (lf 8255168603) (lf 8255168603)) (lf 2072701)) (node (node (lf 466969) (lf 7379472334386467536924) (lf 466969) (lf 466969)) (node (lf 68723570860085) (lf 140746078945331) (lf 68723570860085) (lf 68723570860085)) (lf 9371954918370892693662) (lf 141304358969537)) (node (node (lf 999903581552459926) (lf 9150593959243499175976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620096901296) (lf 8117261023746805940236) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7449960547) (lf 3424567)) (node (node (lf 4094042157) (lf 1080989268317077576) (lf 4094042157) (lf 4094042157)) (node (lf 1958095) (lf 846773492338098224) (lf 1958095) (lf 1958095)) (lf 111830139851395718072385586) (lf 3309935))) (node (node (node (lf 918820095555379332) (lf 1035933477075992640) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564857) (lf 1112492473865175088) (lf 1564857) (lf 1564857)) (lf 68725987057755) (lf 139105067049149)) (node (node (lf 837756402579759250) (lf 9371810766343270563868) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021037) (lf 9445363544462503018504) (lf 139100906021037) (lf 139100906021037)) (lf 17248821469) (lf 3318163)) (node (node (lf 1368227) (lf 7084360466799689891884) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 891789697402585100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13429788191944845590572) (lf 3227975)) (node (node (lf 103915728511117) (lf 1135039062794535012) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241820755) (lf 1153018270220681264) (lf 6241820755) (lf 6241820755)) (lf 2007157) (lf 3219847)))) (node (node (node (node (lf 9463472261) (lf 774702708455473176) (lf 9463472261) (lf 9463472261)) (node (lf 1958063) (lf 1112497968739041288) (lf 1958063) (lf 1958063)) (node (lf 15101255893) (lf 1153024867290447932) (lf 15101255893) (lf 15101255893)) (lf 974951)) (node (node (lf 188435) (lf 6346382606463792283672) (lf 188435) (lf 188435)) (node (lf 12416622761) (lf 1112511166368432188) (lf 12416622761) (lf 12416622761)) (lf 8265136760400524181660) (lf 115457138711704186634747998)) (node (node (lf 6241361933) (lf 1080969474288910366) (lf 6241361933) (lf 6241361933)) (node (lf 12953575583) (lf 8191201120230085984264) (lf 12953575583) (lf 12953575583)) (lf 61029808365639) (lf 3162395)) (node (node (lf 3288670247) (lf 8265006135112823734324) (lf 3288670247) (lf 3288670247)) (node (lf 647179) (lf 7305703371390492999706) (lf 647179) (lf 647179)) (lf 13503516619794991923246) (lf 3490133))) (node (node (node (lf 13356032135) (lf 131951865495580) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766697) (lf 846775145632071692) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101141145) (lf 8707854103567829532742) (lf 15101141145) (lf 15101141145)) (lf 8523833403)) (node (node (lf 84023517438318590189256710) (lf 8264852999531353325596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107355) (lf 120954265763920) (lf 12685107355) (lf 12685107355)) (lf 105785658228184424395685918) (lf 70927023808609)) (node (node (lf 1302559) (lf 8486367057400671240232) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 8707854069482969071624) (lf 106115691421873) (lf 106115691421873)) (lf 8120999977) (lf 3260709)) (node (node (lf 101166882300040) (lf 9298167921729048674362) (lf 101166882300040) (lf 101166882300040)) (node (lf 1695823) (lf 8781541976481743814682) (lf 1695823) (lf 1695823)) (lf 9372022478413690945710) (lf 3178857))) (node (node (node (lf 7379454317793297612932) (lf 131952939237420) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466531) (lf 1062947927746248716) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 1071986461069115472) (lf 14967087323) (lf 14967087323)) (lf 70926889361469)) (node (node (lf 1269787) (lf 9371720694350722990108) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 999920071542030428) (lf 35738221977629) (lf 35738221977629)) (lf 70925010329693) (lf 141304224751809)) (node (node (lf 4362313753) (lf 1080989266169593896) (lf 4362313753) (lf 4362313753)) (node (lf 15369609417) (lf 792710505600253964) (lf 15369609417) (lf 15369609417)) (lf 15906726115) (lf 3522875)) (node (node (lf 59927477755949) (lf 1144046260170244168) (lf 59927477755949) (lf 59927477755949)) (node (lf 184723389923400) (lf 8781496952580097933360) (lf 184723389923400) (lf 184723389923400)) (lf 2007251) (lf 3424627))) (node (node (node (lf 10671497351) (lf 1144019868133081152) (lf 10671497351) (lf 10671497351)) (node (lf 1564851) (lf 135801497845808) (lf 1564851) (lf 1564851)) (lf 68725718556701) (lf 141304224653501)) (node (node (lf 981886983952621714) (lf 9298167905236374257692) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557073053) (lf 693629114774667272) (lf 106115557073053) (lf 106115557073053)) (lf 15369789603) (lf 3227913)) (node (node (lf 6778363945) (lf 8265006130714777223212) (lf 6778363945) (lf 6778363945)) (node (lf 963883583378350214) (lf 8781541968785162420236) (lf 963883583378350214) (lf 963883583378350214)) (lf 139104396091621) (lf 3457353)) (node (node (lf 1062952877965025420) (lf 1144052859924365436) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1745107) (lf 9445723854422925869104) (lf 1745107) (lf 1745107)) (lf 8389566565) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p30210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f243fb874b1ac135d627a84d49a9308941df83331a921fdc3a58231040235ce0488d71812635be018809a9adb2cac5978b311abf117c3538d5e9acf117c6afc4f309a935760eb81db182101d66ae839d00ea15d43e687d50f561f243fb86b7044a0efc6b38d6b16320d4c6af4d6b806202540464d5f8e9608941df839b066a08c410080910126025400b84ef1abe2ca46b4c121090d357e27783c316561adc1df84f11abd359e1ce80750aea1f243fb8d658f1a13bc6b1c38f07c535860d682329abf0eec4bf807311de1a546af8107177535761ce80750aea1f343ea87630f921fdc3a583c3078a0efc5708b7f16d62dec19a82310402024c00b80191aba04046b08b79022a354c5a94d6182021a546abc10d16a5044619d823080eb0f146258c11066a0efc0888d570786311435b822506a613bc659887512fe30fc03a8d5f88be3532088cc11077e2df46a487f70e9608c41008093002e0064036870f0f721d946ae81010252044461f8695177935761758d5b856635662b481d29aaf304419a83c3188a136c65984f1187d355608e806e996730440938cb29aa711ac07c4cb3982232cc5be83bf0736121c3d687ab0f4e1ee43ea87f70e9e1e44397823104660f8c1008091012a2cb4022816e99670e7c1cd8129196535464c2807310f9353e1ce8c45181e077c2ba4d4d89aa27246a5c5a50b9d352638487c9073a15d40368b7c9a8f0f8c1198d459a3a1e4a570c39d15c1350e314862509b1350626d81a1094534de14085f30a51349e03587070e121fd43fb871f0dfa038c001804a834306846938d3683430ecc27581a1078631a62778c689a7f085c0474d3d80da1c1c3fa871f021633e269dc1b9129134de2758d369a7301b438487f70dfa34d269bc1a107820ecc2778c429a6b068c0254d31857e03ea0d0c1a11a6213ac1d983b707820f141cf839b09b60e9c1d28c4116f21a9c26a813f02a233dc5dc47258faa1c92699c5c50b7534c669381a09a5f008402f4d2d8ce219ec2fa4d2b806a0e541c04d29834a32f2693c3a500760e4c3e14cf7820a33da692c7f50e3e33e2691c03b06fd2b8636e806c83430ed40d049998cc6266256fcd110f592b76130825f0039266609281e9124301ac36ecc8b0ae9087610e85ba840f06b442441a187820f0c1ec83c5073e0e7427583b3076e136c1d28c65171a319c5708add187a0e4c01d837f0702105420c85210a4a348c4908c7d034217142d3809b17f200840f0820700be067436e8d170e1e1ee43e7874f0aea08cc32b832f0dd51b761d483a70dba18d431782910bea0c9432a4207884a343408b85071a2506861d98add15c2319c56f83b70d6e0ea41d285bb13321a8c35485f5052217dc317840705262774226862d01b60a9c15587e901362cf44e28949100a089418781a10e86081a490c2170106088c2d4809b0522248406d815b1165348e04785a911093486068816500be06741194d1f843e023a68ec7b90e9d346e3ca87af07ba0e6c2414d19877a01f2652c3b91949345e032811700d5345627583e29a2701c464585729a231ee43e744d7876e01f2269c4d70756134a2d5c3ad075e13422d2c5ab0b4a0ec266cc625064e3362358c6250d61343e17b86490d193436010839906d51e263c483a29a1701b4684c3dd1a0f1c443b487949a0b1c2c681c04b1a031f9c37f4cff8fee1f2267ec3210db60d5215cc2570571200e40288028c6f188c156863699f70a1c1aa4cf98142038a67bc0a100d6038c67acc8d0e0d20063d887f50f151dc63b8877310011d6e402875a99e7188c31b4cd78c46335a678c41709a133be1fe85f499db0c7c1aa4ceb8c460ab466b4ce38bda1a3a3abc60f19c51cae13987570e5533a631286430d591e6e3fe879a84d7096c17e829d0c2609aa673c62719b51fb63f787ec84df096c1374ce584b60a741354ce38afe1a32670c1690e12337e3fb872e99bb188c3048cdb04f218da3edc6230c1a0a8c31b46f98df21f6c2eb4cdb89f614aa66cc64f0d611d4e37c875304e5335e303863699ab190c2fa4cd3860e04ea134c25b04d109b612d826c99a318ec15bc257056d333e3ea87188d2b119407c426784b6099a348c6950bb61a42462c8c512620b5449b4ccd8c1e1a4c665c5eb0a290d5e31381990a0614a21a9c35704ee0d4a4fdc9cd13f61af44fe4cc9804601da1a5c34b06860a423e1c41706fd1bde37b87c2998f0a940de8285069d31ee0118c7a998b09cc661c7450eaf1fbc3ab4cc180460edc03c480990121d1e3ec8746837f065c29641b9837209e40df4cbf833613ec2944cbd83b201b41178cbb8e121fdc3a54cb9811a023c02e805b019a0ca41558c80996f0e3464d4cb5842216e2659c06f1963121c657c70d195b1f543d54cab8a1a06a40c34ca98c1e17d2653c1a9009532962b183b0994715741d84ca182f217d23a0c7b90e81327e23385f4993b11ac1d84c89991201b6032806c993700ac0254c99841e023a64bc2ab036d1dd63fa8774992b114425e4c9381aa05a2648c51b1311323e37d8c8d8fea1c7a645c7cf0f721c3a644c187190f1c2c39ec7e70e793216286857299070f942084c818c4e065c1484c7f864e193c1634c7d87ae024a63dc3b706d131e629989dc98ef065c2944c7580e604f2639c07303fd279e4f3853113d131c614a82cb0679) (ReplayFast.packedGroup 6 0xda4210836c98930efc65983c5074e31246258bbf189931261d383c5077e198c6208c43177f1a9c6ba4719808a0eec6ae83c300ea195c38c8c450cba31245df813f1b0e370a6e2c031003e025402e4d8786660f0c0838cf90e3e1fd43a4872d0466059c0ce80d101aa361c5954bbf8786197462483bb0cae2efc6e1cbbb1b8304b423284f709452efe1e18bbf1b511cde3b48736977f041c1df8d6b1656028406a8bbf0fce1c5c6dbc265016d2efe3a687230ad236da38cc3c51aba011403a86570e3204fc0aa8151177e19745de84ef020e36fe388872f17831fdc3908cf8977f0eec11283bf177e36f45e08333020e33e438f87f50e921cb41198167033a034406a8d87166136f622f84f30d4e1274267862907d2108c20286eb069a09d46ddcd99076136e610f85be9b33159c2b285f4977f2efc199810719f21c7c3fa87490e5a08cc0b3819d01a203545978d878062007c04a80588e3301d432b8045078a357438c865d189635b622f8d6c8e33117c38c8d6d877635061df8d7c8e330efc1e283c31ad635b422f83bb189e13cc19984a3093a040409683f5177e035405080b90e2e1c643f387d50e9a1cc4380823102de08041ec8093004a0122022c0751a8201144904cb38cba197c61f4921986e198c619404580ea35046cc8d8b044a0efc1cf839b078a2484199811d1a4a1c3c38387090f721fd43fb874f0e3e1cbc1188201008a32cc6b9813f02a21c442758bb91b0e03926cccb7d0cc62de2022c1a10e1201143fb813f0e5e1c46199816a808b35040d087110ed21e541f187090fee1cbc38787b90e9e362c1df833302de08c41198201008a024c0188d989b6f0efc1cf839b014233e4073813f05660b4411882011b6b074c00c80929b671ee43a78d609b5f108c3754d419b160efc1d98d41196630dc5bb8d2506661c3c3dc874f046208cc1008daf011e00c46d8c1ad164d36be5bb8d250e1e1ee41ce8dae9967362c1df83c316f631141998d250e1e1ee43a78231046608046d8808f006232ca6d8c39d07862dec692870f0f7236be3e785730a0e089404d8dad80420e641b44d418766362c03a8657044a0efc22f8d41186e2ddc32e8d25066630ec38784f30f72128c3a78231040236b41df809b006236926a0c3b31b1608941df83c5023236c45be8c4b0666349438487f70e5e36bc04d8d411a9213bc09f816a9b5f362c5be80750cae00c46d74db1876601d432e8db31a8304641e2845f1b1601d432b83bf1b620ccc692870f0e121ee43fb874f0e5e08c41008d41012136ce03a865d078a0ecc6c58657044a0efc04d80311b5e36c622f8b8116fe13cc6af8da3094536be199811908be0efc692870f0e121ee43fb874f0e5e08c410080931a8304fc0a8816b026635026d6cda3012136ae118816b040204fc0494da99b4e30e41e58c349b4f0f141e18c469b4b024c6d1c1510265368606a80a1016d367e67c8bb89b3b11ac07d4d9b82f2074a6ccc39f073a2bac59689991651365635385ba8d27181c349493b84ca0bb23b0c74b0fee1d8249ac93b059624d26c7c2a7069935de26f8486996706b45954921873e0e746258b7f1332310203ac0751816046403a89211b1e35dc09f8cb29b27004c07e4cb38666364c1ce8c35186e15d43e487cd19661fdc3ea8bb70e5e1d8c0b3816b05d613841598c33077604b423280fd002601dc06a8d949b1f01d46c78c0a9b23041c5db4d8f823201d4605892100ea0e746c98d77027e05441998d911b1e35e45de4d9180ea364c1ce8cb31b21365e1fa84889b2b02545934d7780ea24846c983331aed364e0ef8c369aef01d46bb83bf1ad62c9a6bbc39d1aee3642490c9210232045c5b54921873e0e746c98c1116d607844904d9380ea2ddc6c58075073e0e74037870f0f721f3c6c8c575186d362e0ef81dd16f935fe3b487109aab100c24f4d25873e35525d6c019011d01d603a813f1aba0f0c6928c0f182205445d6839d0aea1f1c3fa871f1a9f040c67cc39f073633e2692cd5d07860efc1cf8d251a9e0ccc3e487cf0fee1ee43a5870f046208046bf8b2b0062023c04a8d5516f535fe69283c31a9e0ccc6ae8d769a4b35fc6924d578faa1cca692cd5d00ea04fc0a88d250666355c6c781071b15363e1df839d177a2bf42ba8031012a1f2404787f7040236363a582309b170efc1ce8cb30aea2cb46c4c031012a347a659c39f073632ca6abc075027e35741128d89023a355a6c4c39f073a36245a98921177936261cf839d073636242ba8cf716f936261cf839b0f8e1fd438f80e5043e361e1598d858ad207fc0e74d838fee1e9a6bfc07502a2357409f839f073a0e6c6bf8575177a0ccc0838d610e961fdc3908cf89b0315a42dd4d7f827e1f243fb872f0666046406a81669a4b0f141cf839d0736312c5df8575020e32ce69287c680eb0f146ae807507860efc1ce8cb3181e30546088c130aea357c3e68c0d0faa1eac1cd84eb1af7046c2434d49843e0242659c3c51aba01d41e183bf073a0e6c6a48d6b19662cb46b685751afe2ca2659cd5d07860ccc6598d771a9d32ce6bd839d1aba0ccc6598d810ae932ce61f84eb196536061998d76996735746598c3e9aff13ac09087cd195a121a6bdc3c51aba01d46a483bf0776117c6bd8c4f1afb15a41d84d7b877e0ccc1ce8d670d4e312c6bcc5751aef)) (q (ReplayFast.packedGroup 6 0xac19981df035a0e343a7c2331a061d3236dc3bf1ad60ccc0ef839d18aa2ce43318d788da715d43e687d50ec60bac14dc2b3052f087c2b48db4831f029402283c707820e7c1ce818f18a22e144cc8c58831f01141e08333079208941df818f008a0f0405283c9073a077c14b813f02a20a6c33185750f8e1f3c3fa87b90e3e1c3c6e1429b957e2aec5c1829b17850a5e02283c10792029414b85b1844a0efc10f8d72852f0e7c1ce8c5513322e22052c045078e0f041df839d014a136c14b85b10da6317462c865d066a077c2ba87c90fee1cbc3a586db027e04640b546d389e202922d8c4f701490a5e26d83c1044a0efc19985b1170e077408e82971a4916c61e083c909b616c42798333044a0efc1ce81df0da604fc0a88ad70cba15d43e487cf0fee1ee4397870f1a4a1c440838b548da70d4c6b98119043e318c2e7865d11e2125c4e745b1878e0f0411283bf170a31640f0811d066636ec14bc70f0e121ee43fb874f0e5e08c40b58201027e35ca052c0450da602941e383c1077e0e7414b8c5d18b219740ef85750f8e1f243fa87f70e3e1d2c36d813f02320f1c1e483c118b60efc48f846519f22f1214bc0a5052e0f041e48d6d18bd056626a81590b620ec214bc45f014a08941a981df02320a5a2d6c3c9078233e45e4429786660eec11282971a82173a14bc29710f10c4e1128d9f02b313540488d4d1a96056214bcdbd1301029605283c707820e745c28c5d18b2078432e86dd1b7502961e483c1044a0efc22f8333014a063e5638acb170e0774692870f0f721d3c11882011ae604fc0a8829b178d029619983c907820e740ef85ad027e054456b865d0aea1f1c3e487cd0f9e1fd43fb87d50f721c7c3a587630e1e3494119823114962d54083818f07920e7c1cd82eb05da095c14b831301c602943d04ad797162b6c56b829b179516b60ef8333044a0f241e083bf073a35cc26a82010b5a19742ba87c90fee36322d6c35318c616b465946d3808a0f241e383c1077e1b4c5638c591596317c22f8d5f027e05445e3829b170e247e1dd8d7c8537041c199839f07360774692870f0e0e1c243dc87f50fee1d3c38f872f046208cc07180e502ce063c18980a505361e861398cc304111b4e02287a11b0a0e740ef85750f921fdc3a5872f078e0f043698119123d359e26985f4923f0ccc1df86db027e08c40b382011892035459a46db866635ac6b08b348da70eec1ce81df0aea1f243fb874b07920f0422f8dc11a820ccc1df82310402312459c86d3027e05445e481070db51b4e6b380910da21b4c4e48159923e26040ac8dbd80e623c26c2c39d03be1e842ba87cf0f721c3c0228d851b770f1c1e08d251709361602281df073a1e842ba87cf0f721c3c6de87c90fee1d2c1e08225077e36ec6af866f02aa05441998d250462292410082c71b09370e6928b55020e33e26dec3c9078234945c44dbb83be01141e483c1076636ea3d0cdbd0cae01146e083c1078e0eec6e18333158a2b0c1e48c5b077e371c09f87a108ca2f1410f8c490db62cd26e3c3c1078e0eec19981df077e0e746b58b35004606b4119874b08061fdc1b687c90a0e15ca6e1c101020e128c2328bc49b830eec22f8dbf880612726dec0450766195c0ef83c9078e0f0411283bf073e0e6c6dd8c5b170a2b0c56283331a4a1c3c3dc874f046208046b9813f0f42119467b8bc49b7708941df845f094635d45c48225077e0ccc692870f0f721d3c11882011b4635ca6aec7d50e01248624180759b061e32022c075008a302c60889211aba30341e18c0f077e13ac1db8023023636ec3fb878d1a2a0e3c58c8d6b012a054409b80769b770e741cd87c90f4e15cc2418db38a0e36a61fa836c9b231f243fb878c80eb011460880751242303432d8c1518160f0c60784f5008a302c4908d5d044a36426cfc201046136465b58c0d09d6047c0ff813d11b135d66af81551b7924860228c0b0786303c2788920996707fc4c04921808a302c1e18c0f08be0f146098a8f152201d432b83bf12370ecc3d049198172245e37e87158fee1c52143c28706991e863d0849c922b10242008d98917b1c346ab816e8f4310242008dba8e2f1f9c38b47358fde1e82269c56b076112ae2b6856b0be9011603a8657008a134c61b892103be197461d87351b520eec32b84ab1b8204fc19983bf1b222edc10f8c49164e1b6e06a8cf902ce12c638f87f50e5912ae1dd8dc1077e30d41998da9155636445db8143043e024404980370956136c6df44ab877612c403984a3117e1184255841d117912c648a8917123212c436d891a8e6b30ec27983bb08be128c199812d176e040424e83f5077e1cd409f8cf90e3e1fd43a4872d0462059c10080d518922c9a39ac12d176e02840808aa91ad6359c5938c7f01aa02e438b87e70e9a08c41008091012601cc38cc0190395134e03a83c30e32134c61e86631889134e03a8719078a357402283bf09a604fc0a88cb3187e312c19984eb0242087c3888c490e6a36cc5964cb3878a0efc3318c4117720ccc083821f18922ca40d682330e961fdc3908d9e989300c404a808e89a701d438c8cb31aba01141df8d6b1892134c61f8b2d066635d26c3c21f1b0135d60d6838f0466351468a44d38cc6310c1e28c410d4e2ab41df821f012600e427a801109aa134c1d785bf19b6) (ReplayFast.packedGroup 6 0x369e3858d011a95361e0108035072a0172005cc8d08a6002c0714d5f824a01c26aecc8d08a6039c005c00b0de935462298d4d8142039a689c51b06ed33de2eb875f056d32e6092806a9907079c0384c7988b234f2638c1e100d9237e10b809090170f3c1bf4805871a01223fec3d10076347a3b8c7710ccd1fee1e8803b012506ce0d881b305211fde1e8803b01191fd61d0855101ce30743f7c2b3052f0f5c14b47e7806232e22d8c5e30b611f960338cf68fc7019468947e1878235723efc3c11aa11f0e1e08d4c843b0f5c10e4621879a1f0a15ac2570569104631084108d431884641462d8c3618b230ec61d0d410aee12b82ba81d3019c07440e180ce0382073c06701cd039603380e486e70d641b9437786b20dda3ecc53118f1038e03380e286eb0d641ba47d3861a31c2035c06500d501c603280708f8b0f5c6c347bd87aa237a3cec3c11b4d1dce1e98d5e8ebf1dcc3af47858fde1e123b4c7ef0f391d9e3b487668e531da4394471b8ed21c6a38ec7f70e391cee3fb873a8f3f1ef43cf47818f7a1e023bfc7d90efd0a6e3fe829a8f831ff43fd475d8ffa1d723a1c8050e851ee63dc880a8ecb1ee43b247558fce1d5205fc7e7017d003e3f3800e8f631f9c3e047778fce1dda37ac7f50de91bce3fa86f28f331fd43e947978fea1ec22ebc7e50bad1e1e3f185d68f0b1f7c2eb47838fc2175a2adc7c50ab50f9e3cc83e68eab1e5c1f343a38f0e0e8a38ec78507451bd63c183a284e71d5413940bf8e3a02fa007c6f5001d1bce379800e9a6f00841b44cbf8c4e32fa0dfc627037d1ab631286ac8d6b189435a46af8c4a1aba359c6250d6502b613080ac8a57189c295452f8c4e14ba293c6270a4d31de3138c768a53189c294452d8c4e14b220ec629083908861eb82208bd317a469b47d580760f4464c47b58faa1ed269ec0651a7936f61e783b09987118c6614d5587663552678c3cd19e136ee1d283ab093d36d610982908faf1ee43eb4d9f8766366e201836c8b431a642d0417b82f602da6c6c3d7196934fe1eb8d3e9b1314342bc4d8580420ecc2018d7987320d9a6bac1e700d935760328d5c9ae7141c2bc45458a3615126b6c01f00ed358602487058ed21c126aecd4d0f1a1c240354d5187120f7a6a6c38b07bd352e0d48cb680c7153c10081cc80c3018400880629a831914692c60f0d19340e2b48211039933e63318486844300e4110808e99bf0fac2384cdb829a0a42661c4610be932ce3dc82b30eca0baa3acc2730ee61d62349c6ed0d261bba390c7f70e411cce6ae873298ff15ac6cd4bc1852200e410c809295b7121c0b787a799be1e9a56bc2b3027e0a5a46fc46b02a2237a55fc1ad00a12aee37e87098fee1c22525c33b0cb621f248fc25d18fd237e07c8807802e02323eec64d0d611f3e33185748f9306b40368cbb04651eae4b889590d7e25d23d0c1c507611d8e10d8290843b1aa410e4751854e0a1c06e42c784ba0c94163471f863e0d3413d81568da7087c63e469f866621e22ffc66310f916c62f585670a5616fa2d6c4ed090d142612e82c68913087c2b481cc873f1c7c05c87f50e250c4e1998230814f1fa44028743041102962b481ce80df1da43a8404f87d217d2022c0450782029460d81db00de01141e080a50792306c1e38c19077e0e74027811b182e029c32b85750f921fdc3a5831302a2040c5d743138776117c60e82251abe307c1a9833b09e20c4a053c10107820f1c60c845f077613c4251404f80de01141e080a5078e3064053813f02a2013a0acc1ad008d013e1e483c1183a2ebc1df815900560e3406a81ad009e2f0437e41599b122c6a053c06f008a0f040528c1b014e305c1ce81590aea1f243fb86fd07820efc6b58b1b031f06b465b41598782196c60f83c9078230741e38c190d4e0efc6b58b1b153208940ac80910126006401c8569039a16fc03981b919b6068c28688ca82b30f041e4821f1839029e1e083bf079230741e38c19044a117c6af83bb183e0d4c19d84f102b101be02283c1014a2db408b8045078202945b68c1b03c20f2460e8a93078e306454b8225073e0e741cd806f0e1e1c1c3dc87f50f9e1c7c2ba85730bfe16c409f8151175e038c07280a70c76063c60b81390cb6307c35381ff11be1a7c40387fd0a120a6a0c7c39d03c20e7c037870f0f721f3c2ba86570e121fdc3978a99152a08941df845f031e307c19d816b09b6246a14dc7dd0bad063e1df83b31ae9029602283c9078e0f041df839d073602940c78c5118b63164331812103be0ccc2ba87c90f9a1fdc3ea872f0ec61eac17682eb09120a6c09f8a4a831f01142d6818f03ae0ccc1e083c918be0efc10f8c490da51bfe6a888f48da72cdc0d682330e9a1f9c37f8cb68b5b063c05280450da60f040a885ad020e04845e145ad8da6054409f81df07820efc1ce839b0b5a1e842ba87c90f9a1fdc3ea872f0e961d8c3d5891f09120ccc1768a4b8166059a48fc333043e31246b08b328f430ccc0ef83bf073e0e6c32e866318ae2f0c35387a101ca1c7c3fa8749077e247a3d0cac10566087c2b487a0923f08c41198201035a312459945ad83be0f241e0839d18aa198c2ba87c70fea1c7c2d646d382321b4a3d0c5bf03a605e40bb852a8db7005c07f46d3877e0ccc0ef83c907820e7436d86d3077e35ac1e086631666))) (q (q (ReplayFast.packedGroup 6 0xcec19c8c1f0a3a14641398e83183615742e083b108de11b474d836d0b160fd432b84849d37144428985f49d0713842288e01090e0fe432c829a91bf025c46f4ad7870e329c37e87210efe305c5d780a108a6354456b80e29cfb395c60e4e698ada3a0a72bc02b071a395a6a0cc0b16361dfc60b8e691a8139ce22880d50142050c1cf8dee9cd30f5c60e83870056395e65386fb0eea344a6a0c063076e008c1b383f500560e3465386fd0df6360c3ba8e0118320f4c6898c1c91bb15b41d8477f80c60edc01188d91b0a1dfc0318023076e2a5454c88dd175e04b42328b6d8762100c6aa836706da129427b8e271a81237658d88dd17ae302c06a877f014200ac0318023076e2a5454c840302b20d9c1b686fd0df60e1c39087751cde344c60c8c1d09e2117c48d83b10c1e19142bd8d990d1a104c6f947f1825a1fc246ec0630f3f008c1db80970f3d1dfe0318023076e1dfc46cc40307260d9a3bfcd8511b22f5c031877f175e04b46648023076e01f460583ab1636035401580850d2a03ec04e81a3008e1bf438a80b907ea0db4252849f0c1e161c27b8d0e91b3018c3bf8baf025a008c1db87f183da01f23bfcc0b0efe395a3cfc1ed00f11dfe06a802b0efe018c01183b708060d9c1c381a900991dfe05086fd0e4239bc1ea8c1880c7018c1e8836f16da1e7c0188041152a2a6408b8e69182e04f47398bd703b201ac38683970c4232b41bf8c1908a213847008e7d090e0fe45d78e97183607fc32d88d911ae10ac2148391113e23743bf80d70fe218b2031cb6d022e018a74cc4f109393a3e22784829d0315442b94e738f3e1fd60188e7280c72db454c8a950f3e1fd474780211d020534035870f1a223a5c0318c1a9d2f00841da8d3706ce144471b8e831c09018e5eb81a516da07642b7850d03fe32242b98cbd02e2018a0a6c0310132023402e814d029e06ca747ce6907aa306460b84e108a20e943cf80211bba120c3d78d7f1d1d3a5606d80d905213a4e3848d168feb1fd45d74e7b88be0ee4278849f080a0ff473347f59cf63a04050879f152a2a640108e69182e1fd41da8ddd1baa3064748c5631c2d37562298e6f09c232346ea47f596da39ec60d81e70fea01c273dcb6d07aa39ec60c4e8f9a2e2db2746c4fd1d17183c28a4e8988be3292743c3cb0de936d60468db5011d1d8e10c87629d0b054c0aa82909b6b0ca46da47f58e0e35fc646845318362db408f8c0b06b21e7c0188065014237bc09f808d01322f5c02287f50f1138062708e009d0711bc1d84e8187321e7a739c099193139a66c2879e9c470f44652479f96da2c6c711811f00d61c346ab8707191a1e7c7398c0b0076188460c8e691d02035473f4e8180760f443fb8093041e026a73fc13f02a205a42708c189cd339a45d74e7396da047c6d3806a9cd3114c0a18dee9c472c6c3cf8e691816305c01d862118320f441c08b6d0766100c1b2850709f639f45d78465076239cc7118c1b1cda15a460e4e7383ce39ca73ecb6d1cf7050c22c87e49cf31d7c2eb4e778e16340473ac1a900a139ce2b18c1a9ce309dc0ab4e6f828611640714e69871a39a2736c1170fc715443f14e6b89ee12720bdc17b0de539a65b68abb822e2aea727c1171c9d393601b80390521336e0a78cda8f3f39341c98c0a8f0f1e7c3c34e679c7e0ec2726ce4d16352aee55d802b194d39365b6811716da01ac1c3802b1c9939962a783b09cc712c40b44e61871a329a3d1c7590f45397e01f82909cbb028405c4e5b8352011a72cc41307e5395e6c28b1a9cab157464e4e5381aa2062728c5691939393e0358e4d8e16392e6808ca69c8f0ef47234e49839a005403e4e4783ea01f2722c7170e45390e229811301cd14160bc85049c830a940db420b8416073268fc3d71a3d0dce1e4851b06e538fe2b08e3d8abe17d271dc61704dd38e630985929c6f15842af8e049c6b15741eb8e33876a0ec2718cce70b7138be0f7858e9c5b118c23285089a73076469c4e2b9a0a01b2714c56303de0732713c3b50a22144c1b08cc3094a15ec1d84e2583b201b2711ca951532144c6618ca49c4311b42fa4e0d8d06383270fc1d91c3b38740c74df98792146c6fc4dd7827e35860858dd68ef735843bd4abb957601aa70ecabb00d9386e3848cb89c3307d403c4e1786d20d9c70b83b08ab718e43c2855a9beb00846fa4e1788d214447024e158de21bbc32186b49c270c9c32786b49a270f246894e1189f614a2707c20f0399383666183b09c1715742e1858e9c1305e40e84e078e4a0e8a702c3ff080e17d2701c45301cd380622884829bff35fc035432386461422650c0ef08da11bc65081d09bfb0ed428985930c220db26fdc70900d537e602583770eea1bea6fbc3ed015937d61ca803500b537ce35384ce9be3087c0e94def814237b608780e29bd7194c16340cb818e032c00e4de98cb615e26f3c01700b537960b88d589bc714342a44c9d87a632726f0c3671bbf185428a4ddd87ea35e26d9c18d1b6602ea6edc65b0ae9376620b837c801f07340e781710566003c39180e69baf02840714dd58f4a120a664c3b71991374e0f68cc08edb08442dd475d8eba1db26e8c20f0121373e1e8803b0402024a6e6c45301c9372e2ba8dc98742121a6e3c01503990f9e1fb840d01460f9a6e1c60909f614526e0c009030d) (ReplayFast.packedGroup 6 0x397a7aac3b706cd3aee0968eba837b0aac02b828b0379015e02b82ab01b93d4e0a880fe927701c4387876512753d461e08f2a9e9f008c1b64eb19d6201223a9c0290ea53d361ee81d51a1d3d2e3c883dc9a1334240354f49822e04645b94f478e121e341f14f4580760f441bf4f439a021e3c1f14f4187260d9279fc3b306d93cf61d9802106d93cee0508db69e73078c0384f3787660d9279ac32d0d653cce1dd813100f93c7e3f08b2081cf028478f80e697bb2f745b24f318d021282797c1a512bd3cb639287909e571c243c683de9e5317047694f2784ca06940c64f258c52188c2234f2381920072790c6f70a953c7e392870d00e13c7630c826c97bb07640f18bdc8383070400e4f1186520c946ac4f0f9e223c3a78dc75b0ff13c661e083de9e2f189c31285b49e2b0ebc1d3807d002a0742789c03d07013c46788896b0a8227d2788c5430a7a257a787c94913ae14fc4ee437b883a0dec2264f0d87ea3c22785c551078a1bd2784c3e30ae60e1c283836a9a671a9c69944bf827e102c25f4f0783c215d2782c03b0c413c0e0928cb91e0332bc2414eff806a0dfa77ec45107861c72253c42306fd128625083a7094d3bee08281e100e13be61d780f503a5064e02d805d0326325a77bc05b00ba064c74a4ef5826207dc03d46dd8dba01c260dc021183537be2298dee9de707d4778c56303a13bbe3b387ae9ddb341c1f04eeb87520e9c15f8ee981fa006c0e8437580560dd2773c11300d506ce02d805d018606ca772c2bf01f916561eb8c4888630e5c02f843106fd16362c683a90b293b8e2d48647833614a2322c6450c8e0ec2770c14501a605a276fc3b30761392e2868e4a9dbb0c6c2844edb80760f4404745a58b4a1aba163c0ed058d3b4e2ae85908c87190c3584d7788a235da6cfc45f07a60ec2057c0af1b3e2c22767ccc30ce612726cfcb1900c6367c76781d503da37c45744ecf963a3a8c76a8ae89d47386c3ef4d9f9b3e1e7c5744e2787a635f26cfcb1900c6367c0ea8df09b3f018c2018a17163228641c38ecf1642158c3ef878d0f161c243ba806b0202389c59183730816083c0e6801b002a05e46cf8dfd19863a8c2524ecf8fbe3b2e3c687091ae902be1c380631d962f540578c0d1d9e1e7c5b5414d829a3aaa767ccb90e1e1c24688878d1da607540f78c110a1a3b3a769ccb91db230442b187090f1a083c0e6817702f214ac76985c307ae16e276cc1a903ce143476bcc8900da00146824e1b9c361e32057c79f015e2daa76ac097198102be1c38063015e07540f7806d18221c3c384850d1a221e34767c3df073a15ca057ca8f15220e1c03181a9015e3b3c02586fd0e1201ac036810103ce30447138ed398263b461e283de9c4f158c7134ecf83522a3c5488005041e3b3c6088563039a00540bc8dfd198632941df83de9d9f079c0c4c50d191102be0d4878d0f1e1c2439d8d0100d601b4025805103ce00146088563041e073400a8d9f0a0e02bc0c44ecd89ba0f6a765cea900c5389e10885c31c16340c0e785911c4e05dc33e83d319ce33642db4ec580563b146894ec98a923b1e37b87789d8b1dd43c587c29d870cb435a4ec189ee3a8275fc3ad0b5716ac267832d0d5d3af61d7858e9d77119424f4eb9875e127a75bc03706953ad62798df29d6732e46838eaa9d633a9c1ee4df387a637ca757c11308a6120a71ec5950b1e191471e4ead8ac2157c677c40919dd3aae27583dc9d53352c3ef8ea78e0a1e52752cc2f186230a461186a707a6117c2674ea38ce60fcc74d4ea18cfa127274fc7770f1d38c62ae85c3042e0f5c1108e310b1d3a76683806a89a30f542684e4b8ae6322c0364df18fbe343e683806c982f114c38e4a9580561f7c0a6ce4b0f1d018e0a68063152a0eec74e4baf8aba16ea5b6c61704d12a662b48df0952b018c011814d0202135c6648a951532040c08d8baf182e100c2328d55094a0db45b684f70c1e161c0428d0f01f53a7608d8c169d07061c73fc005009538661de8e189cfb054c0464e7380320732734c4fb0be9237623488dc9bbb11a42338e9a927f146c49f4d4188320dfa60ecd6b0652312260dc3970fcf0f4401a83810fce0dfa60cc035072e1882605c3bb025a01da5ebc65b09da122a06dc0db0ec52c6e20b852907091dfe3bf80b895af128c24f86110c8a17d23bfc0030091193e0508e6e890b193c19386ae829b018c54a8a99076e008c3bf8c17090a3774018809500ee04dc5498c190732017402d82ab15ae0f5c110814d036d2b5e0318095004631ec1db80790a0e075460e8ad703ea306a56bce8115be3802549c3d502a235aa402c1fb00f11216242803b07a22c6c3bf8c1700c6008c1db8a951532201463d836706fe0e041fa861507d213ec2fa8621183239cc7348bae900b0e4c24247338e6605a23c4c56d1c09121658d806300460edc6058d41090a0d9c1fa80d50efe305c03183b7152a2a6472b8c1d0f122a4c60c88051c012a5e237846d1d35201601587a91a022012549cc9d0ace15947024789805603545d780a10172333c38088048e571c6c3c444859816121473e414b8e56052a242c387181600ac65387011aae1bec3ba86fd1b061c141ac80d50efe305c0318023076e2a545498a9715322b5c73f88df17ae394460c83c708a213841ba837707ce05a40b7840f028e)) (q (ReplayFast.packedGroup 6 0x11445e2502b8ac6083c0e750298ac6083c7b7502784c2097407e4c6989ca31a2812c13f0d2e12f2710c46f1c410c8e0e8832303993dee2728f7aa0431c248105023874e0ebc2c950218f1a3df280fc4e507863bb280ec3b90d12129280dceed00d540661ea8092a02f0e941d68592a02b13bc7d14c81854a32027bbc0c707e53d563c983da81c3042c07045a187961682762ccb91a0e3eda725c1e91eed32861d78ca09abb019c6ae400b80ce002a218c0350861039e08580e69bab0e3c7624b7583ce392a58dc1091ba90f361e68b1a87cf0d641f3499980ca26623aac35b0ea92c960f98b748c1b0ef45924317862e183277ac3bb1de939662338e5891bf0f5c46f4d51821e35427a7c0231ea93c761db8f4e8a0b15ac28242a185423c72809c3ad0b213f561dc8fd480971bcc37d804aa0230f34744500f8d123052806c5630b21402e22884b8a013200425e425984223dba12bc25904ae380a63bc4fb18ed401e27483e0a0073f341ef4ecd89d6120a26bc02309ad3a6606a80b6985b0e5469b4c2788c63a6a60fc45f1d313056232812f09492dd62b182bd039d2c960fe8078954b13842288f0283db1ebc6bf8cb88383307c0e087090f1a2a940f68b25071230546c28c19184e3df461641c183822dd40f68b251b0a32e46134e939d2a017a5dacfb71a0e357a553c51b11252a96552878d07c63b3478c8c14954b07047498b74838307040f683991649070660f900303822ed40f68b25003e2a9c5528c1d07aa30b4796cff11e5a193a801c1ed164a025403181c103da2c9400f8389182a236409b8cc89d9b07b459284e5183230b270bc3cd076107060f68b25012a2a4c6168e17189207046b683bb077a018c27c84e50f3e087c2e7888a838307b45928e171ad6007c04a8031189203ac0e08cc09c2f07b4592801f012a2a4c1d283d700ee01e4031812d1c2e13e43cf888b03ea173a68dc3c31d9930c6228848697c31be43fc86668c9f040c3274abf812e34fa38dc11b0e0b346c382871b0efd07b6031838f03da30c455f809717c12afe80180d500c60f7c3c78d01157d400e03183c3078230b47fd8c149cbb040c72e4e17825a13ac61341eda006018c70b81ed0ba640161c78884a007374c61841ed872630c46608063182a07b45f0900183463e227ffcd8319fe120c1d085729ffb011c00281869ff31cf43a64c319c2e30c45ba8d7500c60e3c384878d1ff230541ef83c3185a3fee01d86209ff32dd40318df11c2e079c61847898762134c3c44ff786b211441e386f49feb16e42db832d0ace131c3584ff38a0e0d9270bcff31c2e352c60a4ff39c2e30540318d010f1e1f0a7f8c4e507c53fb60fa8cc09d230fd47814e1787a2018c1c78ff116ea008c7f68c2700c63a441da8aa7154a0e4c1b383f51c6e3fcc1d88e17089e30b47a5c483078632b47a54ff39fda046c6134ff180c63fb46138e9107263fcc0088cb90e121e347f84ff3876a2a9c552836707ea38dc1d8844f1e053a461da8aa7154a137461683930c4200447484ff180c6188461683c3071e0f727f7c56303993fb620183b51e823fb41da8aa7154a144c2888e3f19860f441d84fed88c2388a7f5c021072a0d9a46cc3b311b13aee1dd8eba9bd703d46f54fe98046100c7aa4e8788a23a1a7f3c38d1a253f9601880991a7d3f8e0ec80708b7b16c428445b78b7a0eb42db4fe1876a14527efc63b0ccd09a63098268853317f414c4fdd86561aca3e0c62d0cce1f043f54fdb9a5a1baa31fc6810945183631f861c85470a8c30682689fb3171c33f85909faf34040234fd58d12164277bc3291ded32ee1198cbb00e118de30486369fa70aac1484fd185fe0d4a7e7cd0f07c13f363c687091c493f2e09f8dee8b2b087c2ca4fc983e23cca7e3c12d00f93b962328ee49f6319e47d84fc58d0e17d2698c465025e34c27e1c1a303b208ca3a9c0270ea53f0601d801c9f7f106429282909f7b075c7b54fbb9b32367a7dcc38f07bd3ede27583e09f6b0e2c6534fb38e6e324e08d8c929f6319bc2fa4faf87a200ec3fb837f027e102c25c4fad81363b6a7d5c2a104cd3ea63c78d011f4f03540284fa581aa2afa7d1cf9907c53e862b485be9f3f0f0c2728f9d9f320f827bfc03b0f263dfc3eb83a10b3937661e68dd880eb01d42434f9b842e3b6a7ccce930f193e5e00c835707013e561e48f649f27149c29685eb18fe134c142846b0a113e4601a83809f1f13ec2934f8d8396006c07e4f8b99b216fa7c4c38b0f863a9c64d4f87804a023a6fcc02b071a37e27c2c3bb025a35b25dfc3d3177d32be65780709f070f540464f819dda32e27bfc3d10f261e2c3eb8797097a12dc09f840b01260e1410085170b453df626e8f7b87860f820d0c3df03420f8a75ec3a71d793de6010836a9eef198c2a886dc9eeb0c043484f7387ae00ec29083809ee30f141f04f6f857e073a7b6c55d0772367c3ee83b080f70ef40fe807a9ed70ccc1194ded88a637b26bcc01f076e35e27b4c12109c2114467c4f679b2215ca60ec031012a312460e8ef69ecb00ac1bb4f638cae15c27b0c5110a26330c24e4f5f873a079c2b94f5d8d1204ca7adccbf06c93d6608f8dff890e37fc3d746218726188267accf500d53a8622f84f31d413d5e08f8f019e0201c2760c3b91d81397e1dc8ea085330a64316403d807a) (ReplayFast.packedGroup 6 0xd9a2f2c5d90366356c2f2888322722ac2441cd5b1ef6430c3c68a6f0e1201b40ea81e703c62acc8148a908bcb176404c81b30712146c3138399110517660d985d90f3e29322ecc1b30bb244e456245d98366356c555851b036612a404c803105120a3c31387f5041e0e9404581570bb240ac0f782bf01da442c031811d11b517662f285d90a2a36b20d9c03122a606ca8adc79f16fd45661c38faea2af1e7c5ca47298e52193a0d9c09900620084107907302f20e640d951558062454e0108adca05707bc81541b38fea0e94107836906ce06cc6ef514ba03e01aa8a3c1e7228d39be6468775229639ba861d0c31ef5454609f84b8a29f14b444947299dd61ca43dd514d89de0f827cccf990fbd452e0018d12a28700841cc9142a293171c33e84f70b163e3c4f45147871243028a2cf191d3e344a8a1ce9500b5426e1c4909aa283143474045ed8bda1a323f1c50d0fc544fe28681170fc536de08c8db6831709940c5513d9b223a0289dc5490f631ec43c74e7d87aa39f289cc3d50fe928de51b8a35052144de00a8e29841e38a289ac4eb16f144ce39087b3097944c61e283c3172944be1ed8ff109de2e5a896c3c90015338e2ef8ce2a25713dc33e86eca25303341c251278756022407f51258f2e402a891c7d70b3944860618156a23f0284070511d8536098c13941b38062026404581ef20563fbc19281b28fc7079c3f141b3802a06ca88dc00903153f1633b8fc498d313ac634511989da314288bc1eb0399445623281329b8f158c6e35113823e0414580511193ba276429c894885d70cdc175510f87fa0fca886c5691b3d442e0f18062808706140018043016d44261598d5115fd3e360b88fee96930afc7c64b4396922cf42718b42a20f1cec0c2510583de164271ec1f90b1a1a1471e51038cbe35da880c3af094943fe0bb81d2841b083459250fd8d120ee42c950fb87aa05440464cb58ad232d2772c12f1dc943e61088d58a1ef1a0409950f589ea37ca879c6a71b0308446c050f19a06006463e50ef841e1fea876c65d066e0bb2875c0c301b943a612e825f03a5439e3eb90e58f263b42871c65b20fd43860f58d02a1bf00d41c150dd87e6005c1bf50db8c1e1a2a179c2f303a143662a88570a1af048c03150d581421bca869c6250b6d12062288480a1a30e8424050cf88a22c7a866c5510cba048c36e50cb8c4618943774fbf879e1bc437686350d5200f41bf8fbf0701392e0948e4a9eef03347bb50c9823e16b632d85aca18f119409784a2a18b356c55650c3820a3a72860c3c51a1d42fe08f8c3189c230c282fc68120bd1b6e23586daa17b03c405650bb81361ff285cc1250cb61b7285bc1ad1bf142d674087d11afe31c2859d05b03a542be82d8c7e99eb041467a90ae8ab30cec0b744578ab2115c37a50b1833614b2857c1051cdd42961e290a48217042c5cf50ad822e3a747f850ab878631ba854cf991da1429e27783e29ea33d4403648d7826a235a071cc8d0012038a819c3cb206542962a8859e8fdf37bc3f78d50a1471e4468d50a1827e1fda84fc40b027e402a2dec91f0b7942560ef9094a13b087c2dc509b8a36152284cc4e907c504563318115090d425e6c88578a12b198c2bc4f3b820e035479d50938dfa1c84327509180fa2f1a847c119017142362a883c90de91c762a883c90e391fbe09f87eea1170c843594eef9dde0bb2844c78f1a293eee33c8fbaa10f0f5c10f87c5204a024a73fce7f03093dae0ef8f6aa10b057c4675083882637ca072c13f01c942060ef866320ff15442ba507d83be198c6e5c1211b953e963c78d011f4941ee37c87e8a0f30f5c31286271f43087c7d040e980360274074507787820f0c5f3414789d62fe2069c0310da502fe198814702d602c40b6409f813e00b4069840f017d0c4e0ef8312a0eb146c4ec5073811e0eb41ea801d03a6022c82dc0c720b5373e09f8dce8447088c3fd504fa09e1fec18f832d0dd5413e195831d0dd5356e1e8904e8f9f077c3e7480787aa054440380fe81d3356c074469588a61a526c9c33b1b2637a23b3c7670fa137961598de49c930eec09881f11c913ff66808ffca0e302cc0b4506f9ed241b603e8062a0d7364c2bc46958212120a03bc017077604b434a807f00ed3f1e1dd8fc6a0d30cec273816a9e6304bc27b8f30a0cf072c040801ca0cb019c2298fb71e161e2a831c4f10776117c098849e9e2b1e4c7db40a9815203fa1cfc0d50c9e040c050839e9dd7050c22c84b89c0f019c22c8e070c9d364e830823280fb07c415f812b1dd63c546c9807c9bdb37046f6506199fe1d2a819c067206503ee09780faa0bf04bc250505d857e055a82dc32501e2055a82cc33b04653d9e7b38f7a8e2304842708f690f4e1c4282bc33702d541563278bc29cfb00dc73e46db82a21b6c63e50539662138c5955051874e0ebc2c84db5807236d2827c6270c5200ec1c2504d88a61144581504b878a0f0c6335049878a0f045974b4989ba13a45a4504787820f0c595504583f21a242c64d0f9a1e0f7a717c5631c5d111e26384cd088d410e3138384a08307e47ea503f967a3c14594503d823e380281dc3b90b160ebc24e5013874a404a81cc3c507b540de2e383d5042e15746ca503595fe193c59a503388b21bd2818c0d5194e000c05b502f878a0f04620502d88a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2de41c78ca70002001c77e445596f63dec3c687210c9e2d4c67f80d50aa215bc2cb83b30806119422a81012052127c25284f7087e33a45c085c90bb111562398f7b0f1a1e5439b878f1a021c543c584e501aa2904522816f02d23b84188838f194e0144818877f0002001c01481af0c0a3c2c13984550f3516ae1d984030f46307a0b6c03b0c4205b45a48599072602645278af109ca16ac57784511ee200ec1e883810a2e348c20583c50f261e2c3eb8797214a373c25c45ab81320f441c98d23083200ec1c0856f0b2e0ecc2018f370a0e13ec7088cbf0a2a09e414287fb0c12183c06e8157089a305427b8ae90b562bda527c393078a026468b8ec50e121e347bd8a4f207d08f611e87fa949f0f441c98d23083200ec1c0856f0b2e0ecc20190a91e6e03447088cbf09f6145414287fb0c12183c0ab844d08ca136c2528f7102023a720b6c03b0c422d2425a80d500760f4404c822507260e0428b90a91f563dc47f287930f161e3c3ca811b0fae340439b8b8d14a6293c1c78ca700a2000400381af02da3c2a854c03b07a20e4c1c085171a4610642b785970766100c79b8e11197e13ec28a8279050a1fec304860f01ba055c226846509b612940808fe4a0530ecc25287a38f463cda7f2cf710f261e5439b87d702d2373c8524fab89d63d8e2728b8c8f371e6c1fd4b4981322d242a885991ec62dd45bb4f6381aa00ec814913f0c422e0c08d8b85149200ec1e88d5b0b2e0e4c69183810832145c7d58b8b1fca04fc0a187f70ff608e45aa8213047a32fc7b186351e1d3f961e88d23081613841e58fe4a05303542b78597013240a281cc4a3083e1292814c03b07a2100c1c98f371a460e0463b841909f638440d4851504f2182406e844d115213dc2e44fe78a0214a27f2c16920161e5c3964fab88a20f2c2a886990b5a16743cc87a4914f0574453475398ae138462e44b5871e42a20b6c4e501aa0f142a890a50b3a0c6425a86990ea605a40b6876b02320cf22f2c20f03d617927cac4151cdd3d8e66d8291042a024a366c65f066e1b327aad1230ef13c560b280469d930eac2524ea19d0234448724e8987ea3d3a2ccc79f0b3139be055910e9c0f1c846a84c2782a2024a268c46b02a2134238cc5c70e312b8e2e389049213195c245490589ee19f41dc903b1d5a162a3d1c5071ec51e1e20184f70b8e19f4760903b0ecf118461347198cfa1632367c02b1fcd1a861ea81510e311a6e10781eb057e072a11cc09304720232309c1430c9e116489945ab823209940f2865d0ecd166672b85990b56184a315c5631c65184e309809915c62bbc275862b03f20e2481c878d0e4240ac81482b31aa22b92315caef09d6046c5038a0306de165c09e8ae904ca146c1c490390f1a1e4c3c58d830e2a1ee43ba8d1306e6000c017802d1b6e02ec06b862b0b8e2bdc32f9103066e1b34350869b0f4518ae48288e90a5a09e413345ab8b32184c1da83c906de165c04c89090806146c1c485ab0d12305460f8ae515e2040c2728e6f0c561e2c89745ab81322ba413285aa8c5745241d78ec08b5704642018389076a165c703878d0f261e2c38a87210fae1ee43ba8d1306e6000c20580bb0c562bc41ea845f09e2307c7198ec10ce616aa315c3890eea0dcc1f28d130002146c5038a0308e60f241ac84e50c9e115c57284651d822bdc19b86990d9e167431585570f0e0fea703d0391fe213bc5788ea115ed242657185988eef0f547444677a22a1282309c3c906b20264309867714122bcc5028aef0aa224243bb81d5041e41947db8ae50f1a1e2c15f8f6f0eea072c63f83a9075e15b400d80151c0a0d9c07f838702a22bc468980011df92eb615f8f6f03960eb45d6477789d60f241c4877707b5242657783c915d20794331907f1a223c5233bc3c90132451c7628b3e8c270f241ac859701320ecc5718a0915e628142a8890915d2100c7aa86810cee3b240ea86131c0e2bc41ea845f09e23b7c26985ab08263f12764c35907920ecc2a8890915d2100c7aa83891d913d5660f8c1515e2381c5724ec98cae1a0483f8af71a2213bc7aa4da7983e39647e2490983ca0e24470ced10eef1e3467f91408b330f241ac85970132289c5118aed00ca045c6d38b370eee2ccc76481f90a36083c8158e290ac640a47ca82c1003600540bc835715fe04d43928dfd1c0a17d447084531cb20e8c709859912113e560fc8099205640a48844ec98132369c59b8f9515d91dde04c8b37076a288c5138ec908063eac0fc8689182a307c81a87230eee0dcc205902b1c52158c160801b002a05e487e8e9b1bfa330c1f94fab81322cdc7cac59700c6078c132851b1c5207bc2b1801506ae25ec6fe826e9d930ed41c38403226e0d9a6d3c099169344fc5764719841e07ac15f871901252b8e68b87090f1a0e247684ab387162aea402c3bd10092ac60fc90289523114c08485ac85d719741754a6f8cb6436252ec51b071a06a42868ec91f291d9e87687670af1236e6d3806c913f227c7d588d491070afc09e47f58cc6122a309c09915ca083c2f2c465025e2d222ecc699116d06ce309826e813306cc04c8fe50f3e298c56a8d5b156e0f041c48d170e121e347558d8515c502663cf81b30bb2179404c913914b902666ad8a47013200c41c4851b0042189c27283990fea016c4e983a5086e) (ReplayFast.packedGroup 6 0x35406e8829104213e435b8433087a109c412882d104e18141f282990f361faa166ca2904ea0a0c06e80d51045058e27283c304be0f743c6870900d6047434d8a9a80ab02641c78a28809301248aa8a1080930154542825f04c201241c58a7902c6008c7e0416382c6136c02a8a8500920e2c53c80d5008228ec04d80779a2e045c3868d57214205a2024c049215a28ea024c0d504be0984011801d004a012437e8d010e421e3c3278d1b14ce01dc540405580aa2a048aa8a111ff629e4129c3c1071600ac0a6418388d6201a02ac4f102c5014e029805515b9058e13f827504b60b3416c8a3b02c60d340c184eb1502045c68b870b0e2e094c41a812f14ce028474c8d851421094e16c8a3b04fe09d40b1834d059a060c1aa84eb15021a042728a8508be345c3838c8d022e1adc1648a010be60a04129825d05a620dc439812f0c06299c88f8d4d027e116c22e877319e22f845458a790a5e147c43842d3859a0b640b1818309d62a0413f827506aa0d3434086b705920b4c3f487f905321b5444d86e3112d0b4e16c8a3b04fe09d40b1834d059a060c1aa84eb15021a0427286b70592200c18b82d30ffe1b5444e8cfd112d1b563018fde85a7045c35b87ed05320b4c17f88430dae2102169c2d310c61b5c43042d384be09740f381d10ac62a220c1c27f04ea0d5435b834d05920cbc51d825d04b621bc4348183111e18ec30186d502020bfc169856f0cca1ffc3fc87ed0eb6200c3998d17026a1c3406f8d5705720c540b547338daa096c434825d10de1adc0978a67014233d418b88910dae0a6444646d5907a047c0828a8105be299a169c25f04ba222c0e885690b99060e34083031502047c41e416385b228ec166825d04b60b4c53a86d502c62a04275811f10de21a441e830d0ede223c18381830ee21f4c3b5875b0e660ad23b8c5ef0bc2097c12e86b70d1615ec0e8418382c62a0427582cd05b228ec08f883d05a629d436a876f111e0c1c42e825b10d2060c444476f84b621a412e886f061a28ec540811f107a178413a87710ede1f4a3b8c63b0ed61d6c15c873381be04d20b1c2cd05b228ec16986d514ea097412d847302c621bc43487330c76180c3bf87710fa51dfe2f082750edf1adc3638cf311191cce44786810d12174c445416388e629d412e825b09de05740b28163151a1a041858309025e075453380711a7a0284383870b08b6323438b911f017202dc3e986050ede1da41fd46d594ea097412d886d10ce21d427784eb09ca2a34540868110fa18ec30186670ffe1fe43f6880305320c5c43d887f0daa21e2169c2d914760b3412e825b023a1ccc3bf886d10ce21d416982d709de13ac272807110fa2a345408a850e1e19f424d84911a222a2483f8e2715151dfe16c82c9059a09743bf84eb09ca2a04542845f100e04ca3bfc25d04b621bc165886885b30b3413f827505b20d3453a828304b60994434886702ca20848aa80dc8e67097412d8837106a0b2c41c42d9859a09d414182d902620eec16f8d6d14ce284406e81031ca50b6654084eb05b2126612f8261004600c400e42d9859a09d41418a1101ba035441442cd84ea097c141825d04c20b3454084eb05b2025450880dd02360354452802300e6419a16ec1fd1a310b668aa809a859b0b3416c8a8509ca128c09882df14ce040c16e42df88ca409a16eca8504fe0a0c5338157028622fa16cc2cd0946117c0988d54859b09d4141825b14ea0b7c27584e515022a1416c816302ba059416e82cb059a361404d80dd114201cc45542dd94ea097412d82dd123a22c44718da304ea0a0c04a80dc85bb09d4141825d05ba128c6c280dd115a01cc45142d994ea09fc13a834d04ba096c16c826513350b6616f84e5150a13ac54084ef151a29d413f8275069a096c24c82d91512128c08c88e500e607944bb44a39b0a026a16cc45f04fe09d41a6825d04b609841dc867d0946269416c897700e63d4c099449984ca29d216fca7504fe09d41a6825d04b6126416f899f13720b5416988ef18e625fa16fc25d04b61ccc4ce82df05ba23b4639897c8e67096c16582cf059a25e463988e6893329d413f8275069a17bc2f0825d04b61ccc5468337133e26e416a82d305ae23bc4bf89cb00e61a3c24c85871e7a026a399c25d04b61dfc4cf89b905aa0b4c16b88ef12fe1ccc4e5477f84ba096c3bf899d05be0b8416e88ed137e1ccc4be477f84b60b2c16882cf059a25e447389ad0e6701cc33e813c8bb337ac3fd4455820a2ee2188d0cf1639001e00080071e1508f63998050835f1f1c3d285730906141c1fa836a82ff04843fa416d846a1fea0a5c15121dd00a611e87f6804f15442cc809916920f140b6802715d6345c762870f0e122ca4688878d1ef63b4459583870b55009e0b68b490b32115425484b5078a05fc5bc913502363edc3c68d83004e2d4c09a906508a620542d684f51701009e08d80d5078a3edc3ca873702d205bc188878f1a02290452280df071e329c0288029004e06bc0a5417f896a03541e285510766100c60f86570bb22e048a6878d0f1e33fc68085ab0aea15c41c3817f00a117661d98403183e195c22f84f1093e0f541e285510d0204cc1c7815107be13543c687930f1e1a5c67f87d71a0216742b8853500a111560b68599169212d45bd8f7b0f1a1e3c680855108aa)) (q (ReplayFast.packedGroup 6 0xec40488deb1ab121ce2d48cbe84b307ac12c487180420e6402d486d8026379a434c1251962357a433c1291e71219628d85510792167a431c9fb10c62186360886090c71ae44e748618d8e27fa42acf9703a116be2d7819b1fcd210e08b8ce11a2d210604a8f84906f13742288483195a1e447be482d81422c6a414c5071e39209e78e84d70b0e1292412c403120a144c2888cc31d8115ae0108d3706ce18542b5482387a616fc2dc86a70ba5208627d8e04903b04f46ce481b88d6385a40ac1fd1e650c8e27f8322900f00c487d47f5806a0e0463b805c8fd7158c2b5c56b0a291f4e310801111b11f0e0a884d48f770f4c87947a3922a1daa3cdc4eb1f6e1e346c18cff20f91dfe0fe867f1e511dce0f08d5f0e1e1c346888cad1bb60e848644771985a377c7f5452b91a601cc42a4503806240620ccc1990a0614aa2bbc0710e1e1c346888cad094f37242bb40c58186031404640eb8872129a063c0c701d637da3b7c8b3086e27523b5c3b31b3d131604783290119130626284c107611cce1dc867d1e5115661c583c11d650fc6276855881930fc406480ac8c7f13dc31f46d783ce2dd41ce8d0e8dab00ec1e883808da3068c65e469b84be09847e045ef8aba0ee46cf45ab87ea35e2021c0050085166e2b190e880ff0994492405384be09740ea820f03950126140827505060124112807f00a6166c8aa809b145e06d406e81a301aa20722cdc0490b36389438787091a221e348aa86d1070e17bc1e087c307c213ac7bd8a29145a117c2d583d50a9e3b7a2f7c69b00fe0124112915501363b6c13a8281036a166c71287090f1a1c2c680870f1a3a07842f78a1b1ef608cc557833b07aa2ae427a808f1096009478a46d18d3601fc024822522aa026c76d859b1c4a1c243c681e121823c642c48ab48d3701242cd8603840234a22cdc049044a014c03f828104ea16248aa809b140a06d40d185cd10a1162612f825d1531014e24c8052838b0f5c0e28c7c8a5f351408841c59ade0242029c07f0092097c12e856303a608040298d29147d014e024833304be158c12e81d3044a09fc13a834d00fe014c0e2809b0102454a029c04906660c4c112827f04ea0d342c385830b1201fc024822510f2026c0298d36893307cc189c25f04ba3bc203fc07f03e21a6a0e2c25d04b6219c43682d710f901fe3028049044a09fc13a834d08ba0c4c24c803100920ccc2b483af044a0a0413a869b03aa07140da860300fe068c518407f80920ccc22e82250be60a0412e825b007614bc03f886510ce21b443c887705ae173c2cd887d0da221fa03fc33303aa09d41408225036a180c22e825d04c201fc03980ff0666096c0d18a0b020e099447245ef8346286a24cc45d093217ba34dc45d04be0974660808103950c4e3028049044a09fc13a834d08ba0c4c01885ef8092285c0d18f8900762a3a189c25f04ba07440ea845d044a0a0413a8333093206d4301833304be09740e98201034628bc189874b19fe097412f81d103aa074c12d821f010228c42f78e808c0b097c12e8ef28c07097412d8927118a01cc42345ef908e0604433445d80462b721a4c1e703ed0c5e2758f7083ef0e3c6874163871e329a07bccc1199207dc09b40558f163dc2024c0490132015407b816300760c5c3108a2c862f058c01d8621071e17bc52c416386920e3c18b816286930d2422e8a430bdf345c06a8e7688bb2a541a4c099145a28140b18a1b022e0f0468484db09de13ac5198a290ee60ecc201845f1aaa054487b8c1e85b3097c71442d38b8a0d2435384f50dd903de3cf804880ab012413f8283095201540ab80f7012e237c3fb82d3028629cc2cc8a6c85a71fdc0b1809904ea0a0c06e80d5103503de07b827f050612a40ab84e507860b64169431784be097487c42d98286097c12e90c314a2117425485ef04fe1fdc01487fb042e08ec35a8a61004e297c16c912b14c90b6634c892285a7026451a8a0b022e0b361c78d0882c702645188599143503de228827f050612a40ab809901ee282c0a1864f0fca1c945028791012e3fc43fb82d881ef0264141827501ba09fc254815701ee025c16687f71a361e343c787211a02329c327802b14d903de04c828304ea037423984e504ba096c09a80f70e5e1e347f88c93028628d408b831701aa29ac0b788a10596228a07bc28104fe09d414187090e42345c3278a3680ab1394024816300aa03dc68d878d0f1e1e543848d830e2a340439b8d170c061e7c08d80d5194e324c8188c3102de00ac09f82e10cae290c1698a3e8c0702642f985e1140a046c04b8e011982008c1db83f503f614541b6451f842e0f5c2ae85c30b711176521859921f2298207bc79f01ed0b3604b838709ca0f0c12d838b059a0354660882103ee099454742cd88a23ebc3fb87bb027e3eca07bc099059a02641c3816309ca0f0c12e8261023e0c5c09e80f7027e117468b870d1aae324c16c445d9e8a102c8058dfb0f650c5e08f8099070e13941e1838f1a2e1c1c3868797195a30c432b82d91e8a427c16942d98712286a169c25d04b61fdc3fd823504760c220b1c09904ba098423282df01fe0404096813f02c60b4c080914a85a70264166c38f1409058e27283c31a12281406a81691aae1e447f840558092026402a816314a2025c1668a2909ca12a413a828304b6) (ReplayFast.packedGroup 6 0x2fdc4dc8b69162e035408b8a171a2e1c343848d570f1a0e2c602855909d628cc5ff4559942e26e45b4811701aa345c3868d570e121e341c58c050ab20e3c41d888109e204f21c5cff109ca0e2c51481688ab326e45b481170ab22ffc1d98bf71a2e1c1c3868c8d1aae284451a8c0509ca193c5d58465025e36142018b1706ce035400988ed02d128d65fb89b916d215645ff8a2d162e28ce3e98ab317d928b62ac8a32942326e45b48d170e121e341c38a11162e28d41ca83dd07822fb2508c38713722da455d839317d915665088b1717ee26e45b480d5142e13ac2ac8843145342845f64a1193722da45088bf6941707c409b49b9945217445fb8a17145a2c5c6bc839918f626e46048a0b17d928a65fb8a171992008c5148c0b02622eac1db80231b0a100c58b836d11c630143b585ef183e159c6924a2997ee285c5ff8a29071e0e2458b897d17d928a62758a171992040451b8b1701aa28a47448704946f13ac6bc8399110210dc0188870911f1a444474a3589d628ce6c28bfe9463370405c4a2fa27a3dc2516c02318122fdc51684eb17fe236472b8bec945b03546048bf70ba20e3c72b8bed07261dbc7a74a17942e2ffc6c28a2d142e2ffc7f4809a945b285c5ff8bf7070e0e6458b809b0046236454a8bec942f2fdc50b8a2907322c5a514c4eb01aa0e4c5f6889b8056226a50bcbf709d6046c50b8b17013603547a783f5071e1c1250bc09516d2284676283c107862fb460c8c0494173e3c1c4907494030e3455d4405880a307a336c01b01fd0ae631d86651e360ae2334c29f04d1175633485d50cd927ee2d98cbe937f0c54668486381aa423a32ac3ab075a1952430c86313f621844e849b9806a0e540108df500ba109463b90de80970d64015838b009526b61db89a5812a35b23bccf210ef1267e0108395006a017a471c14311c5218e34b8862828b087c878409f828a027a3f3c69b0fcd0f9e22883e68eff0ef43bf499d88c239ba4cdc46d1f2925f68aa8c1a84b315a412c492780922b22007c067001d24760338d26915b0f2c7bf48a5875e2b5a0a6c14d00c5204632583b08deb068c7128c890e1600147eb414d829a1bd4590802111b2308c0a686f51642306410383c310222472409c78d1f6d20460a686f516420e5401083d115462a8460e46f5829a2a8c550839307a23c147a286d5040e0f0c27288ad1846114449383b718f63d3c27d83f5084a107c702811b01aa3804452881110261e9409b86f508de3992493c14d07263c1410388ad18460f0c48ecec516e522b60a683931e0a081c27283c31fd22dcc7a482cc8827008c46c414d98220e240a68d85184624745b98d7907ea0f041ef878d1b06046c2758e010906081c2298a93176505366088b2100560e2c1e0814d123a2dcc1db8c1115462a8461188ad0806136c27284ef040e070460f8e57185e3a942098fba924711ac0a88bbe923b304448e8ea31845247608b8c111b0a3c7a476c13f01f122b6031802b1159238e32784e50206035473148df89c21c1c462c7971f5d167e2a883cb0b3d228e1ac908c913b0f4c699471b9e021c3c38483f51a221e347844323843e05442814207840e0c8c6c28c208647081c010809917b6018c1918b710e361c3c38687091a2232b43c6811f1f6e13ac1cd839d0782120c60783f51fd60ed461481e11e111c6e103809917b60c8c7128b708647081c00f8095064638646144323840e025454e8c1b181e018c191809917b619ce0d287df0a1a1ec484d432398561654103c063163e22743398c0f00560f04103814d1841081e3398c0f06462dc41038c29163e2a7c54e84031e3a395c28985111856330c71a4673913a0c8c38d8b7086472c7c031838f11be228c33983230f1e34041038c2907722c7c46f806d03aa2a7c54e8e2511c62f6c64d85631c52303c2c9817907a23832339c3230f1e340458f820718522a7c54e85130a22330c4718cb71c46303a191c20718520ee446f806d03aa231448e8c2b0aba0c8c2c885c311d90c8e1eb8207185215741dc806d03aa2a7c54e860f0ce60ec42328323198524767688062918b081c61483b900c6237c462806d03aa081c6148e0b11db07645ed48e383522c7a46fc70b1a022c7c0d48fa7163d22b606a889a8e37008c58f8063072623647a78c2101aa0fd4275871a913b22b458f4207963e018c1c78063040e22745b8809717b6008c2b788df07be345402288d91841237e58f8207113a2dc404b8fa517b5228e65c8c20913b2c7c0318805871e1b5a103cb1f040e0ed44028c2b00c630a41db8b71113a2f6c69f88a30076303c1c58f50913b018c63887090f1a0e3c0d0480580c60f141db8b7107660e3c7598c20840f2c7c031820717b6227440281d5117e30ac6ea88e2917f34fc01d8e30900b081c58f8063100a2dc41c78bdb00da22fc46f48e38faa303a46fc7090f1a018c462ced1185522fe0318d3f00763d446074805840e2f6c44e8023100921d61eb8874916334fc1108eb6913b227461448ad871e018a451c1d503ce33045b8489d963e018c1c7820717b6018c6e986d716e1081e58f889d181e0e4c0318b1f044a06e41c78206913b4004031489b87820e2c75848918be21452446c1db030d222620f8f4490ff0cec0e0487d8aa23c1a43dc3ff06cd21de1fa836490eb347c2b4821f0032))) (q (q (ReplayFast.packedGroup 6 0x742559c2bf03e63ba21bcc3790a4d2a6e08c8ab28b6b2a6c67385b495af0044009841507e60eac1bf4ad18c46110a564c6bf13d12aee4c789910d7e262a4b3ca6d076a0da207ec96701f92ae61eb821f15392ad608d8b609567045c08d8b6e8f8711ac1ea87c2863b0c7c18e809085f70bec67246df8dbe214a1a6c3cf1dfd08fe152823f069918de31b858c955f100c2504aa3873234ba550cf2b00e12a7e01e83848c17182c42945a59022169254ece4d0125066e313819b05212a6e2da819b0b752a5646e8d6695270ed41b34a8f833200724c3c333023a32ea4c1c983130d0dde26e84510786085c1eb8a8f097a04fc049802506ee3a7c68d4a8f8f6a428a2dec5691ab2445c2de4a8d870e1b5a545c9eb13da1b1c4e44a89872e14847c84a858b4e1baa540ceed18e129f67e683e0932f1a641e589958a363d5436749938ac607cc7ea437d8c52189c1be47678ece408a37ac1d90de926162e18ed28b0b0aac156844a8af715ec2c283b09307264c4c286b91305264e36086bd1325261e4cb89870d8e265253bc1a510a12546344895094eb19fc0f98f2894db37745084a65874215c2530c17704323fba52fc1f50ac60f5c10f8fef039e00640498deb136928a61c78e7493f313742288f4a93eb0fd47f949f383c242d24f8c3892289275e0ed8076936b158c1de83b092e3075c0a64963997e1b5249fc1cd039e05e41608e048a4b13747c044c5898a055a01fc03f0a4a0e02490c92107b524de1de81f500f124d66ac9117123d24c677b808c925f0f4c2e08d9490a70aa467948298ca603bc76e46e3a10a22a2302c021032234ba067c0cf1e45166e5298ce90b2114c61c78ed0869f0f1480342d987ea20a203dc13100f509860248a4884bf09944da41bb909a02640dd425d8a2e429211bc25d04c211ac7a941bb909a012414082750376014c2f985e1144606a416c89270a2a14344af422d80921e7c5244053845a075418980530b121732029c053045b08b411b825f1c52249a11bc22d069e091411b8edb009214c4554434f8b12166c302822d1daa02641a786e3140a297452146e38b1217a41168099069e1b8c4298a1b071e4302429c38919211b8e1a78387218118162f485328b3716242f48531155214ce1c986d48a6308b404c8a2314ba0d3e2c482e780922b4212dc4e1201508b6116828104ea06da116c84d034a213402485890b9a1624568834f0bd2181424c859b0626018c10085830b02096c116853105ce0e1c29986d50dc624fc55442e7a2aa1d2c3848a49144601c41738a3a8a63250c4b189690dc614c44b8425b84ba096c49a825d04b60b44170892e869f16242e7804915b229f413f827504ba096c24c8313069e018c2c18335126224dc16b8942909f4184117484d809229f2419c853109e14c442648318a2628a202ec03300b9089e4198227106106c614281b106a925464ae8fd488ab11545bc48d3822e046c0818b56918f0c7c18e89d688ff010406e447b88f611fc23e8479118d11ee4a8895908f6234a464c1d903b62e3a23fc47f1191240e1468db4920306a45734539876a0db229ac5390a6a240a29cc539119614c446645398a7214fc48049d78062022a113c227105d259e00d81d2920f119424e47d98fb2241a4a5c3bd0b1513561d28ec888ff252c23f8958874f0e941d384d492c30c7c0ab495d87524402468d0df06fe0f3c1ab45438c461894373453b8a76444429b854312c914ee88889f90a7625aa3ecc7d911a2276229ec6b912b514ce4ae85330a8214f44b3495d92ba14dc29d896092bb25742a189f2920f275c4f8853713e9234629e89f88a6b241c29a88d0807305dc01c90728aef07a433185769077192476e41958072022a0c8c19503211f861c38e888e0b02544be42cd89ba0b3218bcfe106cd01de03b831717b20ecc6c280af062e2f646c28b0900ee2f547f48b5b1566018a03bc31717b2297c03184031b0a1f4c1c98f4f1612081c5ad84e501aa01da18bc06314be0c5c664810109d61f8458480d5071e1c145328e888fc3297c18b8cc908e604dc080897d15262f54103907707123aac3c68d830b56380218bc4eb08e6297c53b8a7516b6047c09e8d170e121e3418b8bdf0fc22c244be802104422f541c383c11a111f8652f87e1071e2f541c9883a94bf29845368a5f17b2386c52f8bd900c62a047be8206950329840318c190fbe2f52530ca61013529e632d8d7694c32c240318a611d522f52530c06314ca3d3c1fa8b09071e298452f8bd914e7346c3c68d8302363802532c3b7072602ba52fca6516b6008c52f8a6516b60eec1b78a7914e602ba53cca651fd22d6a539ca6514db02545ad4a6b87764432533c0230776366a532cd8500d2026a530cf05040d229626988a494bf23645ea48bd9972047c45e4079803e025403c422187ae00c4110805b00ba13140628fd28b6f33642db4a59842202920c8c1910039294e32586ac94a3099488d80ba949f33141024a4587ae328a520c67d094128fe1d48eb894771d2c3a6873b1a0239fa51bc563039d28d60d281a9161d28ce2ed8cca8be317c42f58470894f360c67f84a6945b07c40e64a299bba399a50bcddd1d7928462ae83d31c6526e62758d6291db15a43b54881876a3faa02acf0b00a915668108cb8859b0494166438b871628445fb438b945a) (ReplayFast.packedGroup 6 0x29963318a651ad136961eb8d7c8acb0f5c20183b308be13c460f876b1aaa15947458f3f002600446d38da49bcf17bc5794ab388ca2aca6f0c56303e643f2559c12f1565376e1dd8095196201e26eac0951a3d34961dd845f09e2418c60f8df31a4918fe1dd863e920b150c4824dd38e2a3cea43fc87f07160cdc03b4dcb8776372622f83d50761370635e88989b6b3ab424e423f918e08fa69acf431a6910163418404894f07943318121094d368e7e586d29b3b0f046c18d9d15e23da412c8ae89b3b054412c814515d207546244d6b853a099a2d5c5ab0d29312633184eb1f6e1e346c18cff1b952c2600f8095006231246b58201027e08bc58481689b370ccc7de8b0902dd24c60188930820f041c1034a5183ae29426cac0090315328e10b8ca29ad3198c6b44a518232294264fc3d30c8a327a45fc3bd03f6025c45f4d91827e034a484c563121121fe199887e9aef144c6844d6f802a2d2264fc3d31e2e327c1d84c3182423bbc61849bf87ee0fe473c89be9adb075c132865f05d9359e00f80950441156e6c1810908a6305c2ad8486982f019c60b4d3d87a6237232ac5c31a790b0e16186548e6b1cd444e4d4583de1cca69ec1f90cea3b4a699c2c1039d349e32284709a470f544184d19857a086c0e7434fa1c636441a74d1583e637f4684c1f314ea15741eb8a45043e2c940528fef058205e40cc85f50b7e119c5464d058aba00c41eb8a45043e1b4c6f58d59033216e42df85c1065a33f62658a8c99f7171465a4cf9833a06323ddc5c50f7533c63ef850d212d33961c480770cc60f041ef878d19fe275c6c44cbb84ca32ea670c0231f91332e0ef82e18a1a06941704619876e1862662c51b0f8e205c45147a1877601e41ea845f0f42312265ec7150e7636ca65dc1a51da227c43c68005220d32de2838a6692f7146c4bd4cb183e221d2651c62721a52efe28f81991c51003e050800e86ef145c34b83768e6b0ebc5df44118e6a104264dc45f1d6920962e0882499230cd4119490983ea3c741fa83bd09ae164c080890898eb07ec76a4c73876a382c4c2821707ae147c5228a6d0c8a339c74d828b04f20a14236834c985f3a9c68d4c2b804a058a614c12919f10c1604d8e2b197a0c1468742e18af2063417082328c33100c78e85130a22330c522407f84de075c03f444b889a013c225430584020efc7c3429f8ac6074a136c619053e09b2134c30504d1065e0cb8ce69847136c02485c70cfa144428985430772330c24e8ead2209226e6f08d36809f185402747e188a61f92245c78d13710f6e44d80770cc604841db809500f225f45f881d50a1a41dc27583db10ea300a1edce810f9a3444656879309161f841ed489b91362e960f88cc09137008c44d8fc917f1226e04a8b11174a226c6004ba580460b745d283f518463d3a44dc1f11135308e61183991621308e1c38bf1184634048444c239a9630a244dcc2318422c4426b866300ee2e941fa847901aa3d3c1c98bf111362f9a611cc211622135c0808bf109d6308c1fa8f4f01aa226c614c39317cd308e58884eb091632b43c889b8974b04040958ba501aa114c72e87170f523b345f84c21876e01e2607c337020e23ba401ce9d16e11fe624285ef19b11fb614f8b6c84e31ffc3fc87ed100618b4138861c956b0a1401f86b48a7714ec65f8f0e951b1f7440886b09203143489d87de91c318242038f78869b055c54e40e1835206740f981eb11c20d344808bf3161a2fd46078d7503d62fd42b48707006200846468a7f109a0f5c10f86d3027e03840bb81990b7e0cb474a8aa281c3074c159801d03a6027415f80e117412a1654286f092030d340d481f303d607544808b1318162fa41e083891a1613ac6c28bfa920307ac1a681a903aa37c44808a8d1e8924065858d7516ea1c241ce878d1b0a3edc5f2434d91c206740f881f303d607545b2890116ce2d7c286834d181e2d741e0839900621b4c09f83df004234bc3c6879501a233fc39087370ae60e846108b6309ca05a46c28ab4984315a410f86d30646208c09f8b5103323076074801c981f00d41e7839706fd0d361c38389069a2d72470c1f103e607ac0ea8c0f16ca24045af88e10712302c5ae4c0f83e607ac0ea8c0f227e43045f94a4f8632293a60dc03b1db60f44100825d0709303e0d481f303d61504607913f1625303e0f981eb181e0e2489f8bf2981f07cc0f581d5181d304615f81d2981f0e1c7368be9006a0dfc1c183a50ee213ec6164c0b872a3d12604c4cb0fb93016682807097ff35143ef49d783ca275a31fc1310c7d2fde08e8bed83d201c2568c62915a12f8617f8c7497bf30fc28d8c6a850f09ec1434bdd82560b725edc27504fe06ec112835485730c3415c4bd9829a075c5ee49319262023a15bc63b061a0b4415b433d861a0b4419e4bd5875e3afa559c56315652ece0fc8fd8836309e40d848d1806a234201cc21900712a261e78a888dbf181c36f482985de20a201fc3cf007d2eae8658fbe96e70e6474b48278766209a5b8c3c522992da60f490cc88af0f2c22b471d86b21c725adc1d71e4d0bce18282f29693087c0e64b219cba056c6f74b1f8c3209ba58bc00903092c260ce80d100b120c61da883095bb09ec67d456b875215aa56cc3b308063d022f6c5df0bd916f610885bc8cdb158c15f81f30cda)) (q (ReplayFast.packedGroup 6 0x1f7c89e8b1485cb00e400f812d08ca0b94208c403104d0b960c58039003e210453381b9025a11942e681a51a76233c1b08d55129e10fc05888a8831700e400f84650776369203fc0ab01fd00e61c4803880eb114426e80751ef900e63cf836f031601fc1728937012a008c2ca803917be17348a742e5876e007c0c5807f00f207544d6812b0fbe14343c6859519fe1cec7408bfd16b6309203fc023076e007c0c58a3500fe10445878b3f17ba0b9458e4411803e062c03f8a351a96395c3818d011a3a1e3c2088bdd1bee429c1f18fbd09ca30940e08923040d10468538c6b18da0f8c272892318c901fe03f81db0a390b960eb82651f7a04643a5873b162e32f20c5c79f0ab6007c1e0818b1d561e4c3ca8d1d0e6e24dc1b783b709d6008c04a8031134a04040958595007205342e6852d154e366c603418b8ab6012401183b7003e0f041b784eb1d561e343c9878f1b061c5439d8d1d0dee34046a5841117ba175403b812104ca11b458a85190a36001400180bb07ea3c742838f8f0a26062c13789b1135217442bf86e513660b944d0446d942a39545228b1108da11bc2d589f88bab008c5ee84eb076e06947de811b0baa2c8c84d85071211175650c8e55148a0c44236846f0b56120a208c023076e2c4c0d284108b573a6c6d4455b803e09543cf855a84ab143427587df0f261bdc68e878d0e7633fc0ed81a51bd2046c6788c85120208cc0c6854d1ffe198432c85530c3e0ce412a83f720f618b22adc07d19c9147603e8e0c8a3327c458a441180fa0c56715814c861f0694715401f803e0c54208830f0f3e0eec75487df0a1a2be43c680791bb633fc0ea8e8117510c3e3cf8411062a29a45d3830f0092007c72b861917510c3e208830f01322c1445f8599160d0c3e18a8411061e2e9a208cea90821116e04b8ef488231e7c00f8ce1062a14647968067003e0f043ef878d0f261e2c67f87d70eea14742ad85ab0aa227c438e88650a360dcc017802d08b6167418c820508221d122d5c7a11805156e58a855113ae321228ec3bb0ad2367c2ca8b108a331e7c00f8d85062a146400f83bb0782299c589802b1f6a245c4718e570df60fd46008c070eea34f41ba840b1a49146600f8d85062a008c00f881500ee0124533851304de146428e802b1f6a374c37e451d86de3e3c2888513142a2c5466182650a3626c44d385d106c23b0228cc5ef0c3228544718a86862b007c75483151b0a008c7e48518862b0c5400f83c107be1e3467f87210c9e1cec0118a670a0e2d6c7e4820703b632142a78dca862b400418a801f0a3a3614582451d8046007c40a8d850a33299c57d8507034a2d6c7fc8fbc862b008c1b78225003e0c547968519012a376c01c85cd0f4214b45538c6e8a330eec5a28a671b9613f47458ddf183d0c561b78023003e20547968563126e07d43bb8a6114be299c6fe8b47040e339c13781d704ca25ea00fc01f076e282a129c58f0097164c33f85d0803f007c02580f700ff3aa4587404b803e012c3ef87931a3a1e3439d8cff044a28d47de8ea9163a076c2868673190a07c40c38b410a9e05c45a4404b844a007c0258bcf160200ac72b8fb517a234043c790a717a61dfc03f404b86de089400f8a350372019c01183b704a60b240f880a100960c5472b851b167e158c530852d128e25942e886b70cfe164c4b4850706c2175484d894d0ffe1efc30087690eea0fec1f28372862b40045a0404b86de087c2b483d7169234641d881710032066402586d30b7216fc59f85c119f9094e1128a35026e391c0a68bff1f7901fe5d88ba30046158c0fa8dfd037228d403f40f7812e03da00fc79f003e094c1db8315174e3aa457c851919c90c5600f82531d520c3e49b8af884a7007c18783c1062a043c22983c106b213ac75582530f1a283c5098b131b0633fc3908c171c2e1a542438def1aa2154c2aa89be861f0f0400f830f062b13ac755878d1b0616aa187c3bd109a0f041ac84eb1d561e343c78d830e42305c68086950c9e153c6a583f516222854713401f8ab60c541db801f0fbe1e4c68e878d0e761c5467f81a51c5613ac08d861b0ce6076c2868cf10cc232144808fff046608bc0c686590aa6187c28e83f7061e095410487470f05186e0a6851983e201e218ad0010fbe1e4c68e878d0e7633fc18a8b0503b614340d28c8505c208bc0c3854f15f608040b88a2c862b1f7c3c687211bde354418a83590782305c320810f04ae028401183b70f261bdc39d87151b0606946d984eb0d2a0fd41fb83f91e3a141c2a685490c36146467b455b926e01241de90010fbe1e4c37b878d0e761c546c1836f0046156c50681a51c562bec0fe84eb0ac624246fe85071a12426c5834e2b824e075c1328b171b65389e78e83d51bba0ec22adc7df0f1a1c84087825706b20f042b787930dee360c0d284eb0d2a0fd41fb83f91e3a141c84d854d0a92186c28c855a9b67075c1328db29c4709bc20386178c2e3c72505c9ad141601e270dc6cf1d8e426a70bc4eb14c925c60ed89709c1b1f7c754878d0f262c7467f873b1a3a0b826fdc1a51f792c264d28079020207545844df794be2ff23e7c66321a21f3a6f9c4690761309e1ea8c26922f00ac06a89171f6937c61db8e5096131e5439b87931a3a0f5c5844917922e3972532ca6505b205fa6d3c2bf0305) (ReplayFast.packedGroup 6 0xd6408d81f10ad2087c03e8d7d178e113c007457f9c8a37ba116c22d0a1f0dbc5df422d8a1e08b22b2c1a9034a2c322a6c3bd1e3a252c30886450d1d143e52f836f0a1707f4287422d845a0ed4285854d03e60e222a6c50b076a0dbc0f98d048a1700045af81a50aba0f5c71983b517062924526850b00c6049c132854d03722304492813b04de2a5c71c454d804237f4137813d11a9142e00083b5149229342ae836f0a16164c3428d088a170ed45248a4d1aed08b60ea800106de142c1168ed5170e151628f862718e5142e28580010a8a2fcc2a281d50002314c2b4821f031e25c40528f6f0dfa0acc7038bc68a8b07541b785450a1e00045af454583aa00041b7850f0aba07545268a4903ae018c28ccb49002a069a285c00106de07542a285190a1515160ea8b87076e01e459b451983aa143c5768a4d149200840eb81a700c5143e1de8a450aba0f5c10f858914be41e45a48d091ede00640cc85df0bb611c436984cb0b7d142e5f98b0d16be13ce1de8078896713dc30f44818ac233ba23ec15d107110360f08aa087830ee48074389813621d21bbc3d308be326c27986810c52246a19cc46b14210c6635585b0835706ac19c823284e31374240411588a60452101c5611be50386101869d0b4500067548000803f41e40d38d04800f158c18c40019f32007c1388a0901c2001c024838907820dbc0008af107aa0ddc2cc84eb1d562bd43c9855d042e170c81b8c730f7216ec57b81f90d2e1b34574437784e2007c7cc800115e2001c1da80e10fbe1e3439083771caa1fbc572437781c23e6400f82710fbe1e34390800115e20f540038af513e200942b18e3308d62b946f7813f01360232000c27101c2001c1c48001081a15741eb82170a3e170c1bb85ba881b3e6400f859915e9000607084dd095209c400f8f9908e6001c57381b9034a000404d884b10a2170427c40019f32007c1388ae7034a06e41c480e11a361e2c3ba87930dee1e3439d8d8308a2137400383b51406281c2b7835915ea146c4f883732136152c0028001081a141c285850f08ae158c3c286f90ffe1fa423e86b7096635ea23ecaf509522bdc2e886990b1633a44b7427181c2001c1c483c104e200841da839915260fd427583dd0f1a360c522811b1d1d0c660f98f6e84e30c64010800700923e6400f836f073200b45498f8f07fe09c45318d23172909c6003802107322a4c1fa802d0a0e03841c4851b13e23b444ec80030f1a1e4c2c0857f0e2a1bdc4c489db213609c40be847d01750c660708319000d12ce332829903ae061218cc02107120e6454983f514e509c61cc83890a3627c484d89d3004a067421b8aa2840b3a6c1b240e19f32038400f8aef000e0ee41028a4508ca2b942b78de715e20e2479642059f32007c0708af50b32007c0708f9915ea2b9c0dc81a5040a174412ac09b10a10816070801f1f322bbc2018007141201241c4867d1d821d9c0ea81f319762ba20d3c3b50aba3452070c099000e03840248f99003e1f7c3c98d1d0bfa06947de836f076a00b46c2851314aa34245b740e1800e3e6400f87df0f261bdc13885fd034a426c283802d876a36b2003cf99003e001c0168af30132007c7cc8b650fbe1e2c3cb87930dee1e346c181a507120f041cc856b09d603845cc81a71a1a141c2a4851707ae034c10f813f104616fc5c986971929069e1fa869516b2046c7008323172503861b785970a3617344ec81bf129100b6003802d0a1a1f7c3c68255034e360c7cc801f040a0264108856907ae3674572810901c2114c2d68af1113a2bda070c50d0fbe1e3400f8f9909ba129c574814301c1081604c8af4834f1f7c3c987d70f1a33fc1e0851b0aa227c40d390d914de21942ce802f0cb20c6430e8809040900b600382551f32007c5738f99003e00b45b387df0f1a15a40108ce50e420dbc01883d701a6087c09f80e116c60c8c4118b5105c306642298c1c81c313ac2b487df0f161e5c1c483c106de114412d84bd08161a5c2df85170332240407081cc84ab0e2412a402d9f32007c3398a39147a00b2003cf99003e15341708f99003e001c13884b301322bba259cf99003e12cc04c8a0514122bc4108856489671f7c3c687211f32007c04c83b307ae35f4232864f15c909c628c8b90800f1f7c3c986f70fae1e3467f878b0a1a0e241e0851b0aa227c474090d90a8a069c2ce800703ca17e431e86b904e2199a0d3c7df0f161dd43c987d707120f0428d855113e20dcc2ce84b3000d00b628687df0f261bdc3eb83c10a3615444f8909b10ca1674017802d034e293a170cf99003e0b8457385fd9b0a2d82170cf99003e0b842a6c6e5171d0b860d283890fbe14340ed8cf10f1a1e4c67f873b1a3a1bdc1708573031a08cc2a685550bfa0a5436387c08dcb361457945b7877215742e1821103de38bc7f789850e66183c0cc81790b6d190627b8a408b6f084452c8c9f0b6d187e3408aae8c3706642dc461999ce16fa086c0a1021a02ea2eac5071a1916ae7fb87071abd156e13281230179147634b8bae8a33361457a446d82861f82208c55d125d0b960b8829e831707fc42f40399c0a0d9200fc0390316008c1dd83890fe2007a0c5c3890072007c4208039003e04b4232841103160b942368b131cae301a236c0390316299c283801f025a135c0ea82e51d52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35411e43158272007c18a8af1217617061e7855d0b86085c3fd85bb099638ca18ac139003e0f0c26e8451062a3df43c587970726026c7d7431588a213741e18d5b00760f3c024855d0b86085c28f8d3f0ff616ec29083150f6a1e4468d914d070e2bdc7a286a3082a0ed470282048a8b07cc1da893f1fde130600a8366862f2ecc18b418183020c5e1da855d0b863c5c6c081ef14b238bc116891e859b18841c9801112cd06061da83cf0aba170c78b81f90caa382c74d85110a260ffc56b831682730604166800f003e2ca409c8be51c4a1c2c6808b2906730354514430b871e400a09cc55d07ae170c10b85bb218a01241da8e33061630f419c903714da130423384cb1772310c7058e3d012213bc60681390486303a185c4e5078601241c78f4d0a890b361668181003e2efc18584eb0b82180e7128d071ac517061c7800f17ce0ed472a8b9f1e8e3b9a166c181003e2efc18583c305990c2e007830b161513a610f84c587ae16ec81281c4861738943878d1d03b206941859059166106060078b79003e2bac0c084c516f606e40078aeb071e06045ae81a316f2291c024855d076a29b464e8b53021e180c2e08b8109d2426469a878d004a1c846d146038b16163c66988ce898b007c0078aeb07ae013c012821f0823026c0474181801e2de4024832716f613ac81b855d07ae170c10b85bb001e291c1da8e3314da382c26581d503f202441208180864f114426e83c3042e170c027838f004a346c69f8c7d0c3a1e2a185ce250e121e347be8b2b0c0610420b1c2591631013e0b1838f185d007e49b8d850616199c0ec84c5064e007c46980710e1e1c1c3868d1d191a32b43428c19009e069482c46858d0a4152027c3271ab6007c01883d70aba2b0c62e83b5185a38cc60588810b82144402780eb083e191432686e68d0b40f41fa88808ccf1314193801f013221345f78ba1076a3fac35583f5105a2fc2262c32707ae1574366430b864e356c00f803101320f5c2ae8a4917060ed47f58c2d072a1a147198c0b0d56109407583ff083e3a6c01f8d2f16aa2e1432286530c9a06dc13682a50212138409a830b0dd621fc477401f926e199c00f871d098a3894384878d03b200c41cb880b0832306469481a50402261c7bd87fb040e2c940ab44c5803e199c04c83d70aba3e7c60c83b51fd638cc6c283f5089e2fe42758f02811b13140464733870e346a394d1591a35199e00f8c190e3a007c3338d85171a2d5c1e184e51816102c394466788e600c404c83d70aba0ed47f58c2d072a34ac7198c0b07ea144401f83eb08e21094075841f0c8a267c46981b7054a199a28cc4eb0a311c761eb855d0d9a007e024801e8dcb0f3c6a28672899b13342df46cd806a0ed48a98e33185a0e541be8a968d570f3c010839506fa259a34ec0ad00391a161da822d185914be29790068303003c5b58b81066e2de4090855d046a090c0c083d31caa16ec09c84c111dd06065c0833716f2197c27c8b7b139624f461885870302271a19cc339187919ce2e181ef14b233646c040bb84ca048c05d466583c61992333ca850aba20dc5cb84e9151636f42c08ee30ca60292332c1d900ed18f61ca8df51b0e00fc64b461f80420e641ff8a9284e31e346c182708c33114c0898f008b071b04486450f8772160a05dcb170175003e287800e8b6b046c599418f89ce415a007c18f001d160e2328a44831f160c000818f0bf22d7a0c7c5830b6a063c2fcc55d043e392452f418f877200042ae8aed1b3e2e141c6818f078e1bec3ba8f650a2e0f5c2ae821f0b7e16e42e087f91eda0cb414b45b586de0f5c1dc855d1a0a087c0f98a751bc22c945308f6d0c31160e2da8583000201a404d8b0d14fe21342ae83b5001e367c5f883c7104a0e2c1c681b90aca139c2fc884910961bec21e8775148a3d9423084630a2e3a6c419458380d2026c0ec800f0002387c0dc85650aba0ee46cf88451446289c412840316760cec82c8851108e1d2c2c183530e42305481a461d8f2e0c5230dc33b09da05aa28ec4df17150c561eb813f0106147425e400f8002003c18a850f17dd17e600085f8801f003c18a81bb06de07bc2a2400f862a00042b7800f19721c2c68085b50bf3352c58645b586de0c9a2d8c73b16b5142619d84ed13910c9e8aa801e862b16d418a856f001e00041b785b1064e38745994327876a29142ae83d706de0004112856503721f1410f864d0b7206645a481d303e60c9c284806301de04a446745b5862a0dbc0108399005a2a4c1ff83b50aba0f5c52291551e2e16d43268ddd152e11c22d8c3d70aba075410f861b1fdd146608f8d5f0e1e1c3468e8d57067636aa00fc021076a007a18ac5190ade003c1c685c100a600041b781d90b62289c59983151a52018c10081a703e6371a2d8c02d0a0e16040d28d29191208047c645198ade003c2d88001044a15942e081d90a32018c18a8b3318ae099451d8c90862b000470e8315167514660f9800106de014c0ec85f90aba14622fcce1d144d16c62b7800f03b20f5c01685810732014c2d8907916e516c6034811711ad168e2f883b08b3b1c5439d8e2a862b06940938c91066a1d846b6422d952e0ec2007c22d001e00043cf8b86801f08b40008b8718a62fcc01183b70b2a2cdc0d6818f0dfa1c5439d831500022cdc01583b707ae) (ReplayFast.packedGroup 6 0xed467586df04a2161c1e043f38d6e1fba1f2c7830fb6110421a89b7116e02cc4f143c1886a10f41b2433f8d6e0cfa1a2c6b71116090c19fc6cd0ca90bee1da900c85e3138c2b78049076a1adc00782c903f2166c17886990c6e13e4239868920824114201905113fe144c4a883f313c6180443082fb05de26dc4e1863b0cd61ffc3b480b307f622dc1f2842b13c90bc61da86b7001e07e42cd84e3009200041788689208241143df90512026144c20183c107e62184333833f068a08ec4048e3f153a3ddc4b043f38c4610a421e8e3f07e6004c54942f1876a1adc00781f90b3613e4271888b03f2262c35b82d5068a08ec3d5862905e228da3d5c85319ae144c2c642d589c61adc32a82d519d61f6c3d5483382fa26aa0afc15f00e920962898852904706940ee47bf8d1218a431183b90d1207e482090511b6905b60b687f68c6f1adc3df89ef065e33a47ee8a8b0c6e0932404cd5b156d1fe652986ad0c9a0ec216bc33705ad1fc608c818e897f0d4c43f89c8864f0f4401d86990786138c3c58327115a1e5c10085170ff612fc1c247ef93de422c67486cd8f062a2a089c113203516863668062864f0f4401d84e307961a643c9878b115a1f5c3cb85170b420e141d083268fbf000458547dd8b362642093c12700e91f0609480748f7f27bc84589c88f73321c0c646cd8cbe1b323dacce913dd1eae4d5817d12a91d4e3a988528f4306e42b288508f2b0ed40fc900c8f2317e484586668d970b543c886cb0d8627f23c8c2d513a21afc4e646c1938a277436089de8f0b315426f8c5a8b07242c2c188f08f071acc35682770bb633ca3bfc4f521051d8644588950d7e2262070c3cb01c10c661e9831885a30f244ca42b985a20ae228ec6250a3918162c486048dcb0a04372423d87a208f2202c3b908091d4e1cc88e08e8f0bc441d4745a1d224fa39bd0b11f2507760ee89868e3b003c4114605a0f22ae2019c0330c091b9614589028d9b04a46ff468f8bba17ac34746c7892e13e21f7c11716f2043c5a943eb8c4a19342fa83ef07d61122067c0cf083919ce33984ef09ce44622e0c3cf006a17041cb803f1d2518a64f5862913d908a64e4898b0452255201ec3cf007e0df401e46ab8f561aec36289728ce731a43a94223864a088a0a3c4e5028d199e44a88990d72225a32ac9ef13da1af44e4403d807a3504148464390f2370444b46298d7227ba2fcc897112a1b1c43c42d79376268c16b89ce8193032400e45ef91ee23d435c88f286530f3c19482228a7b1eac29e89568b870cb454645c18c52410a194c32d065216ea28ec61119a911765c1851d17090c5e71080f885ab27bc4f586c1139104e61c38fe8801f170418b800f027200ec22e82d48b8317e4007455d866613946a343398f1e340419c451f834a1522285c64f15f90e263278af8862f003c285813885b72f9c7968b9e85ab0e4c6ad855d043e1512138c2711a350b3e1c78d4684d32144496893900e6233c16a82cf05b624cc4a0896d053a09a211ec03b0daa109c1c241a7862e24f209cca5f001d007e1968642801f04e411e801f0a3e003c5558aa90aba0e240d381f31add0e261da83888a3f08f45df431792b21af44ad423d847a1aaa12ac5650372095211ec3b5044a06ec2e183cf0aba00ec10b867318fa2ebc19686668273007c007823d062e2bac50f81390092147c5858e250e121e342f7904707c22094829451f862e147a287c6651a1d08f618b800f047a04e428785ef0b6f2d4c4718b7a862f04e46ad804907722914166c46308c20b3211ec38f047a04e41dc800f0b6e0f0c18b8a450092343c18581d50cca29ec18a45b7847a04e42db83b9001e291428785ef089e2eec5f38e251a5234e43838201004a32346eb8c7c8b6f08f428fc139062f01242db43158d121d9a11ec1390772291423084630092356c11e855d062e0e3c18a431783aa199474d90fc862b04e411e81a91dae141c6f08139003e0ee41c442cd9d362b6211ec5ef0dc906062758c928273012400f8139062a08f428f8a2b062e0b3459e8181161e407c7124181870e0f3c0c04317803e04e418a823d0a3e170459e83c3062e400c5874317876a0f3c2ae831703c6195458e4317967a0ed41e183cf0092157418b8d0a8b8317043428b0e8ce7170c1e786728a3f06a41c78139003e187428f838f0272170c1e7855d042e1fec5d7813f0d2e38cc22784e507bb0f0c80483dc8a3f0c5411e81390a3e04e4355c01f2175147e0d4838f0b820f3c2ae85c31e2e012410b851f1c661fec290844f027e045c48e8bcd072600e2339c217148a1fec2658bae862f0c5c5a14655976619ca11ec3150ab20c5409c801f047a195485d46859a5208047d646559ab60f3c2ae85c3042e2ebc3fd813f065a170427580491972047c383870d191a355c0b583b51c662a342278bb31bfe081c32b82d10b1637341168b02847b13ac18a8139003e42ec10b87fb027e06a41c7811f04790c5600f831515de06a41c7865502721a1430ec1b90c391a1625483cf009215742e182170ff62ebc19683b50ccf0c5c5464655862a007c09c90bb0b822e3201cc3b5045a11bc01c4327881612da18ac139003e0c9c18a461d81360e4c4244327a17606a41c783cf0aba170c10b83270ff616ec196813f076a38cc26587dd09d62ecc1038121047b)) (q (ReplayFast.packedGroup 6 0xf3c7c88517006a202c20c841508160df4544803f0092076c2b583290b8200f474a819d055a0a94286806f05c6295c52d8b8d1f6e1e343c9878f19fe1cec37b8c850af206342a383a10aaa154c33082990fd21be405183f70ea90b8e0248d2914fa080426d86730b760dec28e8a8480df14340ed839b073a0f646428b750f961f343e88b8d0e7a355c656806f031a08bc10087fb027e046c8388ecc831307840d28188834300840d2850d113615243d881a084bf36546db42518c8a107c373864b07d60ec20bec4eb1719038e0008c3d16f613ac0f0811f1abe2ed4387870907360e74688878d1e1a3c0203cc07917e23164071817d04a2316a071c07917e2038c0becce118b214340d2820703be0ccc11985b10e95038e62c8bf100f20ecc0d2850d17e22e140f083d7043e35f42278465038a2f1409f8efb020a3224071870680f305f46288bf118b2097c1db802300f2081c84087cb0e2e1cf41874079876e31645f881db034a07c4496807903710b561c98f4484bf3164128d13f170905f60be8c5b18a22fc462c8251040e33340d2850d12be19a413289ae84a32fc40d281db05aa1654128417d98b631445f88c5902fa081c33181a50a1a25b44fb87ed04bd0b5616a8bf0837b24b40de88ae85ab2e1428681a503b631c46448d290e0e00240b88201191a356415982bf1c862f120becc590a1a2fc40d281db18a205f45c2811f1abe32246948707001205c41008c8d1ab20afc1598e03178905f662c8bf1034a076c0be8251837206c60f8892c82fb2b1456183991acd02be05786b7001e05f40d882510d320b546748d85037215944b742d5801e1adc1f983b505aa1ab43268dbe84a306c40be80af09ce0942165c6bf12821b7c4b54251801e2fd435b82510d12018c19a89c91b0a2ce466381ad12a906c600786b70596003c35b817d015e2fd462a878508a206c41718b8905e215f42c381fd0a9a3c7463d868f06f210e44f389ea85e306c40078bf50d6e135c25f83030a110b8e32b800f0f0a31540ec88688363003c35b83f30d2e2fd44f681b1067e091c314865f1672182c03181ad03720bfc23d417d98ea05f20fdc69907e505f600786b702fa33a405781fb05c61a64273800f07e50b8e0078b8909ce1a240318657066e047417181d512750b8e344806303c62aec36f897e83f7003c35b81fb05971a6433983f283f7003c0be80af171231543c28451001e315432b8f5882fb003c0be81fb09ce06c62c68513076a1adc2cd833f10a618a20bec2250376003c0be869905960fcc16a862503610b5635b89ff0d921b144e883fb13f90b2e0be8699015e0ed435b800f07e611743ca806303c60b2a0bec00f015e2b5411281bb02fa06c620183b51ec240ea0bec0af001e2e2462a878508a20bec0fc85a082bf2dfc53e8bea815f057c35b817d015e06c42c386c709ad06c60118539086631ea057c17d0d6e057c05784f90d1236141a9809b10fe21e20bec00f0d6e057c67480af09c605f425f802309c607f416e898b06060b520bec00f09c6222c35b815f19d202bc04d8031097e1adc17186cb05fa0c044d5898b02fa255415281b1036d0b8e6758cd7055e2a8a16bc61f1d3600b20afc00f09c6057c34c83f3015e0ed435b82d705e20d4c27c82e3080609ac430859b0ff201cc26a42f18d6e003c1a984f909460b8a16bc00f09c6057c34c83f30d6e0b5c011881509f10b5e00784e302be1a641f980af0d6e13e46c283e501361e42123c6b707e60cfc34b87530c51057e05784e30d6e003c000815f048e0d4c27c8d8508060b8c04d802304d63c7446c88610a26304c709826f05ad0b8e35b85f90f06190a135c435087a3d3a123c6b706a60cfa0afc4e3076a1adc007815f004607f440a859b0b1a13e432a88250c51057e00080af0786003c1238d8502be026c0dc839310a222140d2838f1629094635b89ed07e60cfc35c83fb13d5091e05784e30d6e003c27c89ed07e60cfc44586b901361d4c4f5415f97d62cbc1858b7e815f0bc427186b7001e057c34c83f309f2100c1288ce9091a125c4f1890d048e02bc13580b5136d02be00786b719d208941da80af059707bc3ee40af93a20b8c6c283b500020b2c0578b19071e1b02165cad907a215ea128c6b709f2100c1da800f04a21acc7098a5321161ab42cd828504ee162c32681fb1c222db4252823d0202166416b880316d5094635b83b5001e0f9444c844110c1057e17880490d6e003c000834519d2057c27c848d092e124c413824704a209ac1658887107e02d443542cb801e202434183b51c5e38a48158ca50a22006c3a38085062d09460078583000232941e8811716fd091e1da8ceb0dbe09441e085870af6021c126415f89c6222c0af82470d6e1f6c66b89ab055e100c45a80b313c1057e271888b00921adc0af82478d96090c123898b12aa09ac419415f8d1e338c32b86230fb6181c66b86df0bea26ac15789c90c9222d44de82cb02be30921a2c00f00020f0c27183b50d6e0d1427c83830d66294c2cd82850b1607540fd8e111f9e08f45bf43838d6e138c1e18345070621841da86670883090c8064383880601241da8623078210a421e85110a263d3c1b38cc319e60044252827900020404708901b07062dfa1a2c6b707e60cfc34b862905520d143d543fb8c16214c289903a84a3) (ReplayFast.packedGroup 6 0x260048d8504a900265c381d918a6114408f84e106f232e46ff83f50e1e1c3432b87411aae06ac1ca8feb04da3de41d283a91a56141c0ec81a519120634004817119ea2f1c5ad80b3029a05bc15f832f03a627ec37441ab970e32e43868d5709c22cdc04d81958fee064e09f8c9282c3356c34d80b4819f34b45d54079825201e2058c05d1e3901e66578c2880bb177c4484033806601e4058805c816b0f4401d8f450daa03ac20f842509f6094422540b187263d3c63d83b70046101c46c83931ab60f4401d869b1e8a1b54075842509f638141288b3b0ce6035417d405d80661e84019807900b601747f484030372159405880b51d76033c454816102ca056c4678941122204c438f40cf885e254c25684af12de2444196912080bb00cc03c805b00ba033a05ac1b90aca02c44aa405d837202d41b0805c816b15940dc83871e3a253c28380b112aa13846198b330056329c06a81db0dfa06f439d8073031a02d446740b1887e076c05840cf806601e4011805b18f63d3c1ff83f50a0e06e42b2833f1bbe252427f84fb019e25944a983711866076c1a0403380f21c140194191918e363a030c3991af2332401180311b8a21c464b81930322031c0ca405d8a1a3cba019c0791af2008c1cc8c7b012a017444981ab0876108c21a886d00c2161401981b68357221429b88948163253c454892d016201cc467407984aa06ac02d82a11b0a2e2c03c8b8307ea046c70087a507fe13842288a4d14920e5460586d50816107c28b88fd061a0c5c09e8b89151234b203cc1db05420e5401087e7006a3fac1d2837f0832102c1b58d2b09f6145c28383a90356016c6c28b8309c211445c58a4900820dbc1bd8b89065214546e18e8b0b8200f40d285f705260a9437486970b661fec09f81570976037c3db86f70a92046c03c839086f73a0418b87c6835736140d5430d872a00d41e88c0b0daa03ac2128419209e1bc4640899e835706ac1fa81e10542016c1bc8c5703c201b43878d1d072a00d401083d1181603ac20f8425133e06740ee822f0466018c100832f0ff61bc437786711d8615ac1c141ab854206ac7f583a500420e541b5863d0fe906ae150805b072a3fac1d28d2b00420dac0f0804106de045c036870f0e0e347437b8c8d0356193c27d85170a0e14546e185f700f20e4428f40798efa1e043ad87f30c5a263c48581ff05ea0b2403c42a18542026c186834515d90c3602d82a1061a100c150809b037221446d882a103c2026c42f805b061a387459d806d0e0e323481a8f3103fd0c3604d830d15da2ddc5c1838d09c22214445843f01aa20aa186c09b061a2c9c1a2c1ad03722142186c1e100ca0f1c70e8b33061a13846af84510a9e15443838b390f2e13a2150c37b1b0a0e64010805b00620a841a28d3707520fd40ed838307820f621edc17103110f6622881db16ee13841e3850d02363ffc3d9908687830fd41bc434587ae0e642b58ddf09f64272150d15506f636141cc802100b60a841a28d3686f3114408f84e11e010d161d283450a1a0de21a2c0310c4e149c8588a8f126242bc6b842a19b0a0fd415085071f1e0d141e042a185422e2202ecce7032e01721bdc37b00b50f065c189f318a90dee018839900420d9c1d483a506f6087c0e285b9033242cc5474383970634a40c4820102e207140e9905b00390dee68685071b0a3e3c1bcc37b08a2076c1a28b8918722b3c56982a11abe13840c4886907f20fdc387870b0e1a05cc0ba86590536347404f8d57035602fc139434583b6154474083790f8e04941a2437b970644fc62a437983b6154474087c70fa235fc038834596ee146c40b8ff68683046c06a8e010f5a1ea43a0871714610cfe59985b51c021eb43d287a90e82323438b903514a241b218bc3cb0f2e1e6425c8dcf0b3d0c3e2a8880f1d0d0c3657685ab164d0b3e339888a843b15a468f821f043a006401b81c520ba356215ac0d50de90a865528c5484db00847f5836b074a370c69540a7854209b402f4079921627045f082b5061a273202dc07900b6300405382cf004600045f388d9162200045f3838f028e0e4c7a780d50edd0b3e588838f0dae2d8a053cc01059e30041ed80a6859f2d8c0f38b75073a2ed4053cd8517f101be00086d716f5016e03780790002016c62282cf168a0e3c5a2839301aa029a167c0010e0a3112083c1ad1f5226e202dc07900de016c00081b9034a214416784db09d6041c180c39305fb31ec7a782fd0da9041e61e81db080624b475d807303e22eec08388ce859f25541678393047a31ec7a782fd89f6377a167c95510a20004595838f03b62524167892d087e01cc37141c3838e070c2ec83b080b70e646bc8d8500461c140008c3d012a00c4275805b086e222a17dc41f084a22d2053cf4f116610947a2406f80f201bc0008c45014e026c0518b44814f01e40378b9303b2000462283950daa145c6c28c65023e13ac0388bb50e1e0e6c1e28d1d0e821bdc7488d0d0a0e34a40d2818d046632242a38299066205cc05342f1868e0d0401e42e387263b6c0d0c96315b101be037817d813606e453b40a387264012037c0791b0a01bc05181a1227e05f20d0c4eb18cd028e05181db14fa2e54071c50d145d028e1ce8b75226101be03c83990042361407183cf1f22145c54481a100f20e640108d8501c6))) (q (q (ReplayFast.packedGroup 6 0x103c7fd8b92881f0e3c27583c31fe20fee3c58797072602d20c0c21707d632e43868d570ff604fc0c043f789ba0f0c38387090f2e1e3439980b487d7003c00083710f3e2df21f4c3c309ba114439443e587861374805407983d201e21ecc517078306a46f143a987263d3c63d83b71bb234f4410438381aa0e0c4dc43a589d626e43c68d8319fe2992046c3d10076106420b808c80ab154422983c51ee201543c6878b06ba0d6c6c18d5d090e0e5e66886610cb239e21c8c46b13690e0e3c78d0114510dfe19c853086f704fc39a43759aea1c243c6870f1a2214347af8fb684b7102c12d437199721c24245436f8ca60ec2167c5930cfe098a11fc26309f20b3a0c8c3530d221bfa02cc031047e064402c4361834a143483543418af215d428383a11b2e0daa19fc00116f1048e4cc83a100f102de1328123016d0ca66c5814d03c22daa131c5d3001e1742017c5fb081e001401785d7030a098c3ac421d8cb6079c6ba8ae11dd905f63878d111b1103261bf8f970191028e0008c4080b7028c004805b17e605840be8bf300022fa410e8bfa82fb008c00088d917d1058602d800901462fcc1c58b6502fa361404d90c3174e13dc201905f02c105f602d800901462fcc5fd855916c9028e02d8009014605f41c583290716000401188d909ee100c7f48ebb070e0b6a194c02311b2361427b84031fd22f8c5868ebb070e00ac5d082718c9e323c653417d8146002402d817d04e10c5e6c18f69032905f6000830117ca0184585817d11c62e7a0bec38f02fa198c0ca427180122fbc051805b00c20c0458684e117c609c45d082d98286193c2588c9284e32c3401582710dfa3982138cd8320dd08761c981bd837a3d3a0cac07d00ed05f668d878d19fe360c26e8451090e09c408083f509ae3c740ea8d728147002402d817d032a087404d8ae70002028c5ae421d89ca0f0c0008b5d07c21e2c3cb87930fae0e5c2fe8451181602d436a840b0402145c25b90a50d2e1f145b34195862e05f20c5c00116b905f60be80090716016c5af818b161a026c0ca86810766045c68b80d50e0e32343278ba1025e305486384371031065602d8009071605f40c5809b161a2d7c5f7845119721384383870d1aae08740ca8be2843b2d7c03288a3043a2fd20c5cd8517de13845af811f08a2062c65c8f030e0e37fc1fa8c8d0cae193c5d08d0d0a0e3fac1d483d107323e4401081bb04da079c89f8bf50652170401e819d068e322437481710b6630420c5cbef09c211440188b5f00ca2f8c1e38cb90e0e1e5c451908717e905f6004805b00ee05f46c2809b03ca062a0bec2d9067e01dc5b0812102fa01da19fc077203e2fda17dc38d06e90b6603b8bef16be1144150c1e709c201e20d8c6630f8105f6331807482c32f640c540db99660a5a004c17d1b0a05f406d81b100b600240b08001187e35e40dec3f5054105f606d81b100b600240de8001189a13dc272817c84ab040425941bd81b606c402d8009000230fc59682d91ef9058606d81b100b600241e18001187e14945be40db80b6002406d8161072a13941db8feb1a6e09543b8417d837206944aa416180b600240d884e501b60e4c7a78c7b0c2a008c1db8f4502c20bec06a8b4c81b7036c6c2817c81b706f40d8800900b60cfc5c78f7d0f161e5c3c98d1d08a213941ca8035124e0f0c60583d10daa02d420585af1dd62d6406d81d517b20afc8438854867f002418bcf9f00b50c361e18a7c837b06f40d8805b0012026c1e183e10f160e4c3cb8faf110a11441c78b3e837b00240d8805b078613745c7830b167d06c60d880610379095627d90df083e108c4ea89e90a6e27aa0d8c1bd0012016c12a81b100463dec000878d0f2633fc39d8d1d061a0c3e7e48ccb16310c367bd87931a3a139401181b9035a25547b58fc909ee07020d8c05b001206f412a81b9000213947bd878d1b0633fc1868b2914ca076c0d281b116310c367bd82d98f1e34040d6838f1f4d0a9663d8f1d07ea0e1c4904255860206f2128d09505b21f3a0dec00900b606f412880011ef61e3467f825503b63dec3c587970f1a33fc27283c3190a087c1d0854f09890a8608d883684a3094401088d904a20a84004805b0786302c20584e512fa0f843c587970f2634743c68cff11920f4402480db1ae204fc25c83a119090a8602d800909ba09441ca804907863df43c9878b1a3a1e5c05a81db01b7302c20c82011ab608bc0ce80db133d0a4e0d2850d111909565bf81db22810946004805b037a000404d825115ee028c5c042518002026c40683c304a213947bd888b0f1613dc5bc830f0f362dfc10e8b6a84a30f0c1c980a309ca3dec445878b09ee1e5c57784511f5d06f602d80090786139454041278a1a3a0a05acf45213e1fea019c663024d002600480610066016c6308009166e02d461b81bd18a6100c27b8ebb1a96424c5e341bd986e2cdc01581a300460edc06a80470dfa1c842ce864f2122053205ac3b7124e2b341c98c7b1e9e101c05a4061812a01820d5c03507da0fa4468801c82eb0174056400980b600cc63081ab001230dc5c381751b0a314a0bac1a503b20de41fa85d508a2047c2708dff00ca32e43838ff70c721c346ab870f0e821c2c0ec83790c022b2c5638c89031a05cc0ba83f7017e027c88e41ab801230dc59b8e1f170d) (ReplayFast.packedGroup 6 0xcc0378123036206ec82480750b32009c5758b2d022e200c80d829f166107de0008b2c8363000459441238f3e01bc019812307de06ec019806f024606c41d9839308062b643e985070daa3d1463b84190342384427d8dc314661fec13c8285156a3a2c0ab8465182a241c735835109b61724126886103aa2d3c5178b4c82472bbc68b87090f1a3dec7fd8b3c80df1e7c03740f984de102430b406f83ee048c000800f00660e240378c3f11da311486183e9177901be01981f702460e2407c88ed022e01ac1c787090f1a3dec03740f9800203e461e84e5070903e61bd8001042e0544491846b18fa310c00b80f9020201ac3848d6486f7000410b8455177201ac86187070e1230f4646878d071e429c1ef8c4306f6353a1c4c00f1ff60f6440283e907110f661c98f450832085c3fd813f07ae00ec1c08ffb001e055c13b880507b2100c56c80dd1b86113426d843487b32f3c8618c64824707dc019821702460fbc007800116fa0ecc1eb838f0ad236943b5844f08ca2dec5a984e51fe2050c1ee87930d2e1bdc1ec85be87df0ecc10b87fb11b2005410b8da521c235647888e2c87d30ecc1f1c4651b49048e0078b8f00022de41c783931ff61b545c6851702463fc219cc38f06723fc2106c3d1007643bc7148ab1041a0c5e1ab912902ad0c561e890ef205637ac65242c78cfa171c22041f7806606ec16381f7062a000418b84b510121e1c1c79015189d0c5e000837f100a312a18ac1bb03ee0c540008a470f0e2e041c78339214d0c560008b7d004e2dfa0fbd02f062a0004620838f03ee14c43c6870900d61b5c61f81e3181a2ac41f7431596f22e4418a8b7914aa06a470d8507076a40ac71481ef0ac600540bc859306da1924702431594ba2e3a163c03303760c5c1638ffb062a06c41d4839315b2100c0d086d51b861fec708827921d6113426d8f9c87530f14855431583763fec1d481b19ab60f4465281b103de0c521d4c3b317322e4c1c784e507c60c9c5cd839315b2100c27b844b0daa13ec7458906858f0c5c40282c686e33d141c390e718350b1e7fd856f0766083c87788d907262b6420180150daa3d142838a3309f6370c7458e11019a3b0c13c828501ba055c22684650bca136c27b9039058e0d442e481cb10c207545178b9c83430e4c0d043499e8628a218bc3171ff60dc41a4838983020e161c78fa286e32e3c7fd8349876a0f4401d90ef0362103c1c24317862e3fec8258348862f009c5c8431187260ed41b28593202e0df471b429f89b619f42e38c2312090656288851308060ed45688ecf1d3506062728c64806700cc1c18181032a1f7c0dd8a1507520a7c5888f7d0f1a1c841c4429f9622003c58983c3062e204a0cac3830066060400090bb16150606019838303022c540008b0b03f213ac14f8b131ee21e346c18cff14ca065214fc1bb00022c2c1e88a1502950606019838300022c2c0c08ffb1621060658a818115cd094e4028be8843b0c9c5b8421384c6169c31a8fda840b2d9c1938b6283f30f4401d83931e8a023404d817d804603220b1c2d318f5052e0118e4703ea158c4da8dfd1941012e1da856303e618ac50b8ddd0095013e0f9804f0a0904a61da85611c6e0812089c62b0be211c43238653053d013e2d78cbf04a500ce02780330f3e0004575812909d6044c823800f165a1eec10e8b308227052c0b181128297003c08a8b2c82532bac27590491f01044e0898afc80eb000459740338f3e013c0a58ffb0066085c03a8375001e04a203ad04d09d600ec0078af115ca2bcc1e181091efa01d43c58af70f2e1714843403384b2003c10b803b18fa05440fc847302fa0e6c019831082fb13ac10b800f02fa04a60948b4483f313ac57883c307f63df20bec0790ab2081a0a5c04f029605f457a8ffb06e105f60be847303f2084c239911309d611ea109c02715e505f67fd817c83630f4421790ee82fb05f457a8b0708da2d1a0bec02702f9052e02781b10296084c57a83718ab22d1a109cab1004e2d145798371197106c62458b231ff62bd468b87090f1a1c1c3cb8b4703620fdc1f482350106084a245c027029605f61e8820f21de10bc5a28af302530fdc65c4033806604a424581e90cc605f4038448b8a4a2d12019caf300662bc20d8caf5169606c45a3447b878a406a220c563220910ee1be82d2809f0dfc02743e590020f921b7c65106dd07e61c98f4508321b547fd83d103f21104109c3930daa00a43fd821308750e161c2820d02ad11761da8f5a88972d644718b928883055c14285291fce17c471942d3876a144c169443b876a38447f3858e886b03544214385851603341c285291fce168a217d02b1bd618aa207d02b01eb03d431543eb82f207321e0c39310f50b4e71f822c830313741e28f80809f013c169818086e3083c1fb42d386e20b4c7fd915685a703541c78c2f14510606027800106e2456a027c181009e0e4c36a8517071e26e4091c7930dee0f0208ac1e90245013e1b88181009e13ac1f5811b0f3e00045a98b7b08a626e43c68d83152204542438b8116d6195c16943eb8f3e00045bd815113721e3c68083ea809f114427583d7009e04fc08d80750f3e00045c0838f0b8a0f7434b8d80809f085c1eb8093004a013a1f5c21707ae30ac04940758cb601d20c0c217001e0fac01d8abf0302)) (q (ReplayFast.packedGroup 6 0x1a40198225013603ac02a84db01f2041c76d81a10629041e1ea8049001601a40198225013603e401c8d5b1db61fdc1b882c70402132420d81070202444c1d988a51dbd041e019803903c2103403883870e1e1b543eb825c81d703e40198001165e015411280390ade3fec0758b4680ab03e402783c5078641247fd8b46809f00cc01c8a810017015407c800115d60edc005804f1652041c093c0f9143e286c27284ef16562cc43d1811388be307c3bf8fba820f00e401980f9020e411c1f087931a3a1e3439d8cff0002013c5948023061d041e07c8001009e2ca4535800a809f13ac07c8001009e041c5958f7d0f1a1c8403e850a820f013c0058033044a081a027c00101f200e4019856f16320114027400b820e03e4000800b16522cbc019803909ca13bc5958b3108be3fa431f8a67070e2c642838112820f03e40008b2f0072002c594802300663f2458c81df196e28ba005c4eb000203e45979049143a00e41f0804f0f1a1e2c58c872100fa2bf4084800a81d7138c10640559ff603ac1a880f915e200cc11280390ade17340918af480170f142a8806704ae01540a0800a81f3041c0198039044a06b41c780f903c20c1207cc38f0066052c0838001007203e40e38b7a81f3041c01980010296290c1c78039044a15bc07c8b790766100c22f84f1183e127c093853107be2dfc02281db06ee0c1c131809b10bd058620183b307aa117c2788c1f1aaa3b7c32b81010a9e1b72083c38f020e008c0758033007215bc7e4804502c1041e1c780eb020e00cc0008039044a15bc07c81271fe20f7c61e8045040f07c40fbc569043e1c740cc8488838f0f0c0b0c12707bd04e648c8050824f1e3c680878d0e7606b40ed81268227077c75041078226299c28380330072041c09c81db1d41041e01980390ade08942e68345035a06e400080eb0226299c09c840303b624b403981f1020e304c2ae8c46822705840898032837b076c6424161806603ac00081ad188200e42b782250b9a06e40ed892d074a07c460941078776117c6e58e8d094903e61c78107006503ae0b08038817715a410f84cd0da5013e01c803307c21e346c18cff04a100e601c80eb03ee000407580390176008c0198225037206940278b29102a299c58c80f904ca075c49985811249013e05d80eb0072008c7238101006606940078a1f209201240278b2b1efa20dc3c983f51a3a3d3c7de838716322f747968afc817703ac01c8aeb076a287c0078b2f009200cc71281d90e1e1c2c86087410e2e0e1c2b181a51a5208042a28b19017627d45ad40eb806600e40758207037a08940dc8001071e068c01181c7189600042b48fc91b9605344b8855d1889071e000838f034608942cb85cd1f9205344b8855d125a09a462281c71b95081e0758033000200e45be81d900da1c2c6808603145205943e441bd800200e40758383187d044e1c782da81d7044c0758039004620542b181f51b963f1c1c7800101aa28a41a486fd09ca1c541038f3b1775044e0078033000200e4112811316fe0e3c18586d11a720efc10080250821044e1c78033007203ac1e280010eee044c55990030b6d044e01c80eb0eee00cc0d6800102262dac5bd81d70ab9044e1e282250a1d03ae0008039001e0dfc1c18c40809f0f540118e47136a04042278ddd09d60a9201cc03900462364027814b167e00e47fd8393037a2d12027c0390092003c01181f8807301240a5803915e600cc112868480730f446ad862b059a0f443158563076a003c01d8d5b006608947fd83930daa3d1420c841503723e5c0898fad152e00e4100845d0ec6177402780eb084a09bc158832f0602075401982310e963474384879300da2bbc7be8af086030c4475e86e10d1d094e4698135103107e61c98f45082a0ed401d83d104a60da20a5c14b06020ce20e1c3d10385052e19c8d5b07a2003c0248033044a052c0fc4345844a0d121a8c033044a42ea19cc033035a0e3c01982250c390c9e19a8fc2862b13942758b3c85b73e9476842c782a21fda14fcf110b7908362e6805a83630f141e18c028217171c33e871909ee16448288543093a13f42404075801e01d2037c3b9058d00ce085806f00662c3c0d88023041906c6037810b00022c2c85d806f02160004585803303622c3a106c00111b22c2a085c06f0216083414f841300020edc7f483870ad236946e5846505b50a7e037820d001e00cc085800106022f92106c10b00de0834000841317d60a7c19c8be6853f00046e58a6709fa0a7c3bb8be8853f141c1c7856f1d42377c83189d6841b042c037803300022f941e8803b00460edc0dd820d17f60e4c1e08c7b04a710ec064420d80022f940b0c56f0601048e10e805a821701bc08590bb001e048c0008252824742ec0c5410b824601bc0b081b100022d745f58be9078a0e3c7dc8d0f0f1a19943848ab3021601aa0d8c1a11f590586000816116ba44fc5f541619ff60e3c2b785cd02c2083428681b0841b1b5c5b341b19da23a840f38204824701bc0198b610246003c4028bfa824701bc0198bfd02462fec1e28b6100022f941e88a8303760e3c2988d0f03aa1994530862b00962fe4193838b0cfe408c7088532824701bc019913f16c101d618a9011041901be3cf803300de048c0d8807500022bac68b87090f1a3dec4768b2a80eb) (ReplayFast.packedGroup 6 0x9a60008bf284bb00045fa425780022fba128c00114fd08c60008b82845f0004629421d80022af2109c00118ad08260008c50840f00045c24205800231720fcc001166907760008c5a838f000459c41bd800231520d8c00118c506ae0008bf0834300045e3419180022f220c5c001178906060008bc282eb00045e5417380022bfa0afc001176d054e0008ba08297000461c4141800230d2091c001164d042e0008b76820f000461940f980022f8a074c0011555038e0008c3a81470004599407780022cea024c001161901160008a24807300045af403380022932008c2b3223d002e1dc810a8013197c0c84001809213ac0058001072a00cc0228ec50736345c78181d9034a34a438783f504021d047bc87fb0a0e04fc0c680b3108500060248011001e00e4019804500020024275830d18890126008800f007200cc0058045001236146328181061900ce005803101f2000401c80090022003c5f48c01072a202c6c2840b00662fea022c0390012002c008800f008a00c4024839510161c142058b93006736440194049808a13ac008800f0072002c07c8009000201245be8c45076e2c247bd404997d21c145b240398072002c008800f01f201dc000800900622fa402484eb07a600840ec8e250a321c3c383870d189a1d046468cad0d4e0e6427a8923177a1a541fa8d0d06ce141c1d381a5027e37b203bc00100220024005800f183200c46ea8b7c8093002c60c80010091011600080448093002403b404580120044007800b008a36143828b8e808b2df46ed8c3e80670f947be4009801600cc01a83950022202c0078419009201140048021031234a40b88201003a2a6485e87fa808b03e40718009001636141ba8bf91d963dea004c00b0066011400883cf1a56145c2cb80090f1a1e4c39d8d1d0dee076c0d2850d20b208cc117818d0a8e0cc414c87e90e8608240b982928013002c07c80330146038c275804500220f3c6958521001e3edc1cd839d03b6069428681bd1b261f2c3e680090e7a355c6568ee3031a1fec09f811b20e2120a071c00b183200ca051c0450016004400780331b0a1c1401a83951016102c464850d18323d8c5c683c31ef63d9c3c583a10f2e45440694049872a008402e81ab1ef1011600580330e0a03e40088d8516c213ac1ca8c1916c60f0c7be878b0f2e087c05a4033801600c402280a3006600040088021009238945ba81a503121c1c1d081dd043e034c0b88c8d181a04fc00e8a9901d20afc5dc40a3808a0dd407c80010146002a022c00b0022165400580011b0a0cfc275839900220f5c018800f004215ac0228b7b078611447bd878b0f2e087c069813f097a1a5c2df8199151e416c54c40458016038c000801103b6361419f850d034a364c5c0804509d6248c27a8b530212002c1cc8011001e15ac01880f90042087c06981f70e3a054c0cc8a8f15320bd40ba88fa808b03e40008011001e01140a040e381f2062a051cd8517c901de0058011001e361461f405983d60af452c40499b0a002a008c00b1b0a004402480a30022012481780590002002c0718077126e2de2071caad076a002c8aa84e5187a0f5407140778016026453e8be480b30004005809900c200440248123187d0126000800b00b224dc008800b00b2012440483b522aa01dc1df879d01c7080c16b40778016004404c804909d6057a02cc00100920044005809917d6312c019806116fd00ce0f080328093000407183c50022002c04c84eb00923e0402c4049801624dc024405989d62d740838b6a80930044005809901c60f140248141176a0ca40f38be88093002c04a8cc10132038c010805903aa00441e280770092173434f814c80ef01dc6248be882832d745b5879b16f9038e00083c509d63e04005802101c6050404a860c8283038c0088140828f0f54025414183e629842b18d19148e002c04c9155006200841cc82d71d2a2a4c33a82c11546029c720830881c70044005809909d6049c5ae8b7d03b6038a093c0951749048e89f8b78820f3dc43c98d1d1bf5013e16b8b730cea0b0a024c4eb01c500460058021009207e408380f90072013c635801118c9041e024800b004207e427581070072013c1d48f80820f0124005802103f2013c00581070e0a2e62083c03901f2013c00587050b9a048c5c940f98132002a019cd5f0e121e3427583e107360e7401940eb86c6185454a404f809e15bc00580990e0a00e40d885cd028e0f8402d8205001602640a38ecb07c1015635b805a809f00e4112856f001600d41e887050b9a016c02791312096078428c404f807215bc11285cd00b613bc1f0878d0e1231c401c856f044a173402d800b0e0a013c5c8821d1719013e0ed82250ade013c1a7820c809f089400583950e0a13ac1f0878b0f2e15bc5ca80b5040214bc10640399832002a019c00b0042357c08f871a80230874106400b80220e740058b750071004602780f9000200440198b290766049c02a4033806600e400581e11769004602a8033001600e403482250ade0e4c1e7837d01d60ecc46c840315b21f4c0088ad710160e0454084190a42370c26d8e8b0a2a113455789070bc2026c06e8133054e084c2fc805a81d7013c07c8ffb0629015602a83c501d5015602a80330016000401c81e101f2041c27584e51652058459541078016)))) (q (q (q (ReplayFast.packedGroup 6 0x77c09f87ad01b6071a073c109014615bc07b81f902e6028409d804901ce0c041db8143074e2c6c1fa8f1d041a369402e8a3308e1039e087856f08a2011419f8cb903c231e4073870f0e0e04fc0a482b31a220a5c0e382e50aa240cc258835d06b60e5a09dc0a1012e33d4180410981ee07e405181090602114409d82a100c504ee05180f702120c0409281f908a204ec0b982eb0e0e320a175c065191a35846a6813f05661fdc14b81231146071a09dc0a301ee0424180806503f2114415f812b024604ec6af87071146071c0bfcd1f00322a6209dc1d503c22eb4107804882570c0405180f703f211443fe81c719720e4c1e588de821310ec6648101076e15bc0fc82c9021229e43cf8875041904261db856f0f5a3444164879f10ea0b9402440f782123fec22580490246071c05180f706020194092812b058615440f08e4b0dba357c85c80630e0e01dc45184f508a611dc0b9809b0f7a10bc42e412b87aa028c08481c71ff60ce422580f7060218ac2358329076a049409181470372000428d813b0e6e233207bc10907aa04ac161839101ed04ae1db81091ff60f541948339014615bc09584db09da01dc0bf837508d61f0c26883b10d4a0da40dc80010b9a10844a7417f838e15442b7812307ea11e423a8f1d0a0e3e3c2e68cc50ae104ae08481c7009215bc7fd812302560fd478e8f8f0b9a146c4f484f509b904ae0248109038e028c08d83b707aa0ca419c817f00c60bac03b84f506ea11ac09587c309a20ec447c86a508420da21bac1091ff6048c1d1817285d715bc1db86b70cb60dd42e785071e3a31ec203843306fa27b2084c0a302120bac1e9817308a60c0400782c3009207847fd83d50ad2087c1fd86a70b7e06642078a9887f704241758301001e0fea1e9c301001e248c1fd42eb82120c0400782c30146085c0f3811f07a6248c36d8c2700ee0acc00c8d5f0e1e1d9417590e100c50f4e05181090602047c00782c303ce05cc3dd8077195e2a42084c1090f3e0122084c00f058608941db8ffb014613744918173021207dc65881f100e60f4a26ec2c303b6089400081b90146098c03b892d0676196c4a08f7512d90e8e1ac84cd03f2028c2298067038e0f2407b82c31146154438987a507461a543928b20899f056c72e40f781ee0f54194833903ea135c0258136899b20b4051415982b213241db8e010f4a1ea46468717095e1332064c03b07a20e4c0644159899238043d28c8d0c9e054c3d48d01076e0564266ca0b0691056600180d502b1132608d8103030112c60f084b085830b0412b8099014507ee2cb84a909ce07ea160c0a3058215440308b7504610b5e28681a5109e15ca160c0a3045e13240f98499126e0c3c1188d29040228dc16082d6899324dc118882300c5004609f8010898b075411781e1184208c225ec4bd076112e625c8924895b266c1dc84ad1035130603782cc897f395c083428f851e09f406e8f24895f035405c437586ea2f5a168c55105a10da60118369095e3d3a25ecbd508d2133a0e0c56f044a11cc348835310fe292c0e0446988d22042086c57f021912e60d98e3b0b2512de72b832887d712ac1f585f4896b1a442e488968967395c08544b180e2322c43e44af89fa3812256c4051c7d0fbe06a8cb907de1c2a251c41508c24372249c551132d12360f98563076a3fbc3a284c08917420456f8d6882ff05fc56f908089030cc42cc82bc88f70c2c013830c88db02641618027038d03d61e8902b01ea43ba22ac30d0b32042a225c099038e1664091444183ba16640a043579ab60f448158e2921de0c940ab827b019a0d5c54f443b974a018a129c09b04a510d60fe84f2885f0bd40c18134883709f407481b703b2069428d892a8823104415e440981361022208c1a30056011a172c2c32102071a115c22b030a0804172440f8566039a206c83f060e225a204c063027a0ccc41c875110310bc606a833b1179033e17880ce838317fc0e0411d823a0baa1fdc0490586028c3b9807686c30ccc331836087ef150402341a984b214340f380631aea06a413287b887df340472d43e58786245475d43e186a61a4447a4211842233ec7c5400984d2018c199822f00120a621efc0630d220d4c1e786fe87bb08243278180807f00fc2e284f706963ec45d543d983b6095a1e9c0a300c6198c0dc80010a56143466688ca879f1974331821280f301e41c741e58a1a07941328cf8878b02840738de50de50f0e23283b0877f349c1d843a98e2e39721d3c10915221e9c30d43a595be2f5a1cdc98d0486272a1cac50d194e129c37e438f84b2018a1c4c109023e0b6a1c2c063069e3ce21c1ce5702bd0e0603e8062819f432c067434580820d121b0c1db06c102ee1ea80ba815f12a4057406181320182105c17704150dfe13c86e4845b0ed4116437d8c8a1a2a1bdcce90d5a193424e43778a361de21bacadf14dd0dc66f08062816f156c4fa8d95016d0d8e14585291e250006000856486a30004816434f8002435a1a4c00120690cfe0008a208673000451143318002317a194c001144d0c560008a7086230004566430f80022b02031c00100c50c360008b88861700045c3430980022b0a182c00115510c060008aec85b700045aa42cd80022e2a163c00115a90b0e0008b36857b000461b42a58002316214cc00118c1) (ReplayFast.packedGroup 6 0x36e04a80a7066e01dc27b832f05920484099815908ca0434122816900df1bc4376863506520ce4037846d07ae1aa406d8569153a03b487f41698cfa126c6d2846c82430434053830103c6099408c80950592048446a814911ca0cdc03b84f711ce05940ae8385106a228445d870f0e16090487582af0e821c5c46188eb0a7e097a0a4c09504860562090c11905920a8c0d9826704de0a7458f82770bb6128427884f700ee1ac419b85ee821b029c04a809b02b1029e6c28095859200bc01a8099012a087412b80df061e075c0078399163e09946b38119027a07fc46a4095805e043404a82c9027a02640a4812104ca0264018803500420e6405388d503fe00b42c088e8821b00bc030817d006a0fd40188169100e3e0c13282db027e04320bec02f006205f468f80de82fb219c3858717006a0fd4018887101a2156a0b4c119006200d41648231040e138409e826500420e6443880a7086e239a0acc1191b0a05640b4800f05c6112a0b4c30103c60b0c2368bed0e1e1d043b2821706520ce413290ed00ee22c42e281e5049d056618081e305920124199826502b207fc42b8d6b10b505660f180710e1e1d94024833304ca0ba415987411a3a00041154149859219940eb80388277062c239879f02b104ae3f28f030e16056c1d4412580ce114c3958e5c82471c9c05ec74105250016132811903ae068c06a8123017a061466780050e02011a091c0d50e7e1d0466787031b6e000c023410f89c20b62084c333034608cc6e9874a81ef15a449a40e787b62a6206cc45f203902d67ae8c1e81671384103405589c20a9201acd7901b2361401080e7006a34341cc8507152628cc02e8055016602642e6820d0d6e19cc27c90db048d02ce01880990166309c1008d29016902ce04c80b5034a026405980b584d244fc12e40b399721c3c3a08021006207640c381710d39015604c803100720c2c18681a503b63a042a88d930f8e0b5c10682010a0618840a8813f02160e2489682da806b039c06c80210132003c02a8039061614340d281db1b260b341cc836b0166003c02e8569043e008404c8031006a188438e80ad151d00d62b480d3043e0f5c010809902ae25841428277065a0c9478881b70b7e31fc0cc8e8b006a0b52059c00f0616026401c836100c6076c28680d3027e087c0a882bf040e2a6463f811b09c205c428a860905261ce439f873d0f2e355c3e581690ae603441ce825b089101561cc800f00420dac02e850701a604fc01880e70ad2087c1eb80d90132047c65c870f0e0e1c3468887971aae32b407b84a909c238040b480d1154601540ce85bf0166065c1348f5f016903de0188cb90e0e3234069813f0ad2087c0108099021206ac07b862105c21c72084c03119721c3c3a080d3043e00840ec81a5030e05c400e90bd1ab103de04c81ab02a2054a059c11f19721c346ab80d3027e05a4387874103b202cc0c640e79b0a0264020823104ae037c10f800d801e08bc6ba870f0e823474688870703b201940c48b751996001400681710742018c6ac83c5057e060202ac02107322a4c06c8d8500aa1114226826d0839015604c84f90db2015206cc28b04f6026401880d9036e2a8a02fc11702060b6a01ac03500be10c421586ea81c31a641e584e70c25037e16081bc81b741e42c48cdb0c09035e04c8473005e1e7c0f780d50236036c06b8ab100c604f406f810b04ca078c44f40df81ea035e3cf80db1c5205e40bb80192056003c06b80df07a243bc1e68325062d037e08587e102bd036e007809908e600bc015859907de0c3206bce290032003c107813f21de024c1ea8441028602fe0c8859902bd02de3cf830b1a2e1c1c64680b70342193c6a88def054a0acc09f8ffb052e120205bc79f0616345c3868d57013211cc01780d5041e02dc1988599057a00ec8778c27027e0a942708168816f0c2c68b870b0e2e3404387874101aa0964031826503c6010c12f83f71c9d028e15b875d0679027e007825d1cae03e203cc0270295011601381dc805f028c07b81f900f20b0c007802f02e60114024809f00760f441c980b702fa0c0205bc3930daa32e40ec87070e161c3463c8c8d0e2e32b409f87fb08ba0fd45908eae813f048c04f8045005e05cc03c82c3001e071c07b81f90692133428d872707ea1bdc78e8f4f0a0e0e1c0008548813f027c022809a813f0114024802f02e601e416180f703f23fb4180809783b2050c63c404581ee07e4017817300f20b0c09d800f0faa112a017c0790586003c01780f5089500be03c82c3014603dc04b8fed03f204ac0248fed060204947f1870d195a00bc1fc903c805f003c0e38fed0602048c02481d9024a3f8c38787410fae1bdc383877500ca0d6422b8d7f07ce3fdc2ab802f0e1a355c38587171a3a0ed4022833f0bae0a6c3af80db016e13841bc809f0666035c11980bf033e09ca06dc0df00c60aec0f982bf10b100be0248045067e0e1c000851b0a960dcc689854901c200ba04bc1f9076a025c02480db00462f7403181f50ac606e400081d704ca12e206dc1f90136025e1da800f08a20ca419c809708960c041e8839305aa138420a8f0305a621da03cc0a301ee07e4228856f01ce036c3cf830109c201e423640db81ce042405180f703f2012404d845100fa018c08d84e10cc61c446b483330916)) (q (ReplayFast.packedGroup 6 0xbc005803500e631d4030802f0592388c0dc800104ca24940eb809e806b018463a802f0592388c0dc800102320994461402f877a31d4011806303fa10d4799860d05ba2f74080800f005e03240378f1d006a15842af80750626381203ac0e904a242dc163406f805e01bc00782c7032206f4173810f028e0772037c001001e03241c1831300de0eb41ea80871a6601d41ff836701aa0e1c02886fd0e42193c6fc814080df000404180750bc601bc1fa80768107179c1ff807786ce03541c380510dfa1c84327800f1cae012c0a0406f80de03541cf80a102820e3409c40759d3612dc074406f87aa080a036c32b0121013e4b7896b0d7225b201ac2cf0b1d00c64a286bb128500b6199874e804318441be40118d6e139c34c87b4801b196c276850911fa0c0c4f640078016018c0088127001a004400580630042001c1ea846b02a2350c0188c270132306411b8035057e19b410d8219015203fc5e08e9507da2a8c0758399037e0ab42e687d8800f008400680110016018c036802d00de001c15f856303e6074400d912702f2298424c80990732013c2948f9708360b1a037c06d001a00446c280df023e00d41fa8cb90e1a32b481e81dd0fc60a92016c06d004200340088099035600b4008809904a206ec01a83f50016018c08f903d0f5e35fc03881e7009e09a2036c0210022002c031803304c2013c0088035001a361406f811b013200e418683f50616076c037820c809f0e64018804f16e612340f98a610656021c8a14021801a0044010802d9b0a037a010c38900da0b6c03a8207002200cc130800d061a306408583c906b20f542298067013200e401a83f5006200841cc83ff005a0c2c2a881db114604943a48d21035d01d603682db002200d41fa882c80db0e24008803507ea01d403b835103da120c008803507ea13840c58fe30e161c5c036407780220f541c4800d006a45541ff806b0e161c3438b8cad00ee0c540c8802d0fc6068203bc011006a0fd403b4075802200d41fa809902a6114c0958d1680df0e94871400d802200d4037800d018e034a006c06f00220e64006803522aa01d4010803304420ffc2038d9901a6006c01080cb010602b407980f101f901be008800f001a455403a8d8504620c2c010839900de00c400e817101120b6c069813f024637ba044c011004200c400e8171001a455403a839900de3614118811b01a6003c185803507ea05441038e01017a1eb203ac39920f2359a037d155013209446b38038801b004401a800f1b0a0fd404c8117001a09a412b8cb90e161c3438b8cad207a2f5c0d5838b124601dc0a9406d899e1f82006c011001e00d46c2811707ea01b4385870d0e2e32b4037800d045e01dc0d0400d8022361403a800c80ef3974757815b0fc101d63b981e10022003c6c2839922aa00841eb8035022e01b43878d1d0e0e323438587170e1a32b40378075183234441ff840707ea00c41a0865700ee397405c831502ea02746cc86a7151e36e203bc0110732008401a83f5006203446908aa31eae18640ce844f02ea08cc87a84f50d4e0cbc6d74075804200d41fa803107ba0d4481e8f0303160a9472e81e11a4101be0088035001e361408b806d0e1a32b41fa806f00ea08bc81e82a480eb002c03182bf01cd01be191801080db01c465c84c480930b7c23282bf1a6212ac07e80890785003604c821f001a095a008c04900de002c031802f08b611b410b82c30602079c0368707191a01d40b981eb0ad2051400881ce80eb018c2f2802e809301bc161802f0016018c02483b300ea0c0404d81e1012e01dc19d8403022e31c40b0870f0e0e1c340fc8d1d191a355c834811104660d2409f8201033a11940978c1501f60bdc1134097809201bc16180750602078404b80710e0e32340058063005e1a041d984031e62307c1a44097805e002c12a806280f706e40008263115101d6017800b19c2018a037c02f0016018c34483b900de029c60a8173012e04c403d84a1094a257406c84db03f2040c0dc8001028639240418074812f00bc1dc800b00c61a240538c1502e601bc02483010eee025c0fc40a7880600ba037c06f005d02566ad80e8805b20c4016405787ae083c1bf87d51932015c04840759172123c487406f801e01d4225405780320a7a005c2c90016388c053805700920ccc0eb800b04ca046404a82c900de05cc06181f50eee25dc0fc82870286258448940c3877606e400088c3124a01cc49988750b9901be096846511ca0d4c27b8d5480af1e7c005c0a704ca04641948339012a0b2418081e3021a05641c2870f0eca002c15181b304ce09bc71d829d04ee015c27b8ae30de21714236405780ee43b4161800f080a1acc43082451305002e053830105920254090813302b20e143868d570e1e1d9408681e304ca0464194833900ae030c005807721da0b0c007844b095a1fec0fc813f031d002e05382650602078c086809505920484099815900ae030c1c2870f0eca0464176865709ee002c0a4824500dd002e04a80a704ca0c0416483850e1e1d9408c81e305d20acc08683390016296423640c3847608d44bb4057812a056408680a706720cdc03b8057042e08d4005846c80af0254053833700ee13dc1978159021a0c040f182650672036c005897908da05940ae85c51156244c12680c300ad) (ReplayFast.packedGroup 6 0x4a4719808715b20efc2c58245204500fe014810500d2009c2cb803f016e036a01fc597007a3fec0148069004e0e4c16a82a5007e032c0ea86d5082a036411281bb0766100c46c8ad9002a13ec0708fc5053239ac1d78e0e807f050c63c8028807b165c01e80eb005201a40138481013203642cc82250376100c3c380e3007e0384220403f877208940dd802900d2005c1ea80b51cf500f6014859700d2009c02a4035907a034440c401b91da41e401a85c5044a06ec10b83d5005201a400b8ffb00ae15a412482450416073452c814506323a1400d8019033205e419280bb0b7e381426584c71cb216941f5863308860d7c02f81350a6900d62b480351b1a00643108198806b085c1ea876d002e03da014c79f006a11ec01e8007007e00a408585c5059a0f5c01a830b002e0b6c1228d4b0dfa15a46818a591b0606641088a910ed608c201ec01700ad00a601f8017044a06ec0148f9b048a2964111803b807618841c98083007900fe3cf803e8133005c05f403f807e11541eb8217002e32d46c0819901ed00fe7fd803508f6085c3fd8017006608940dd8083013202a41c9821701ca1fec7a28f73007a033420a8343065a033c01f86928153026400b820705b6001c27b810f0461026600b803508f6085c3fd808307a208940dd82cd013213e47fa8521072603fc1e880331e8a00f42518429065a0c7c0548ad88133081c16684e7006a11ec00b82170ff6020c04c809521d622d204ac0d5000d020e13d8e7080f33b6c1c9823d01fe117201ac00b006a035c11840358016130400782250016115400b81bb06ae1adc007800b08aa0f441868599082e012c11883b908be13c425e4017802e0ecc232879f01fa018c1078da5006a00ec3fd80f5184e04fc23d80e9012a032c1a780710e1a355c3f84035802e11941d98da50f3e03f4031800708aa00d4240807903d2236a01ac01708ca0ecc6d280fb01b2083c07e8035044a06ec3bb8e29205607bc2b18441002a0b146fe83eb133a100429c8a93084e12743ab80ae802f005c00780f501e1005e07e879f006a020c26d86730f86054440e84850da6005c09e8d5281071e7c07e8063006a030c0418213022a0b32041c007006a03f4031879f0106030c1e78691066e03cc118847b042e043427c8ffb184e042c012838d072904364e5824b13d903ce07e8063006a1e7c19b83cf023207a45f6870f0e1a1d946ab811d02d60acc09f881d09f20e6a061c0fd00c60464079408381fa00d434880630f3e020c0618299045e197c0864083806a136c33983d50105030e01a8111018613e2088c03501fa018c1e7888e821b2a6c09e87bd09f219cc47f40fd84b21e7c07e8ab108f503f612c80fc8207280407140ff8866222207ec5e500d203f455880da81fb1a84034803509f219cc55885c901d202541f984510d320cc432d8f5881f700d407d81b0815321843658495015103a601a80e9036103ee2cc80e281b7036c11740e9804e0a62072c3d70d46159c2dd407980f21202065c06303aa3b540f1847a812b011415240358f3e025401a84f708ca08940dd8099000e032c33c8403051e039423d80d507ae248c76f82071b32266c4ce810b081600ac1c683c70ef60bea072c035019619e43378225037603941c9899b15b239a436a40e5812a001c07283e90069032e01a846508060ecc7354095806a11942018ec080ab035c24040358f3e025449180e900aa032c003838d0216041c01a811f0a1a15dc1c740558f3e03a402a80951246085c16a87fb081604fc07d82310166081c286845107ae09646c080630d2e129c3d984ba81f706a400340e9812a003c3cf830b045e047c05b40cb81d2032c00340e99db2001a065c231021602cc0158395071d025607480550f3e0254073839305aa10643cf847b022e345c3868d57019603ce05b822e81971b5401d83d1044a06ec003804501b61384649813f0ff608e410a819b0c6a14ea04ac055012a08940dd80cb01e20ed41e8839305aa105420f82d306c9032e02a8095076a03a411281bb01e20f441c982d50daa106420a812905a6163c719836502da11bc702814f0a46032a078c0d701d706f42cc810681d31e7c1ea846b1ff618ac073c0e7000d01563cf80070b8a171c02a8ffb01cf11ec072c481004e28040a540558b8e17143cf8055008a036c23d8027000e32e42708a010e1a052c6ab81930051036e01381bc80ab0c2c1178331054a0f2c240805519720b540148707081604fc8924095812a166465182c681b302542cc82c681a73c7421c8c7a81a3059441c40cb85220d2c31a8e148107054404882170105032632f865b0299031e0c188830f79030e0a883d51ba102f624482f7153101fe0a8807e817334b417c83071c1102b6307836c8153191465440a7843e347c2b48cb11ce5027e22783af039a073c00c82b301ca024a025cffb08e6002c085811f000e0104182809507aa035c02580f901aa102204ec88b0d762262036c46900d9025e07c815306b24352044c8291af900c601886c90d8625d2043cd5b0a2232fc1b185290bd21fec142822d02ad020e0c184850f8501de201819506c900de10f8d1f0122006401b8f111df2055a036c6af02aa01b2037c33100c3395c15e403589c20502005c023077a003c00583c107a2356c1c9869b02c60322005c0231c32))) (q (q (ReplayFast.packedGroup 6 0xdc35b8005002211841fe8dbf093e02742f6401180a60294008404d800200dc0038aaf007e06b44b789550d860b2a008c06d008e00dc2018aaf1aaa36ec2328011008e0004036800701ce14b41c9804c814b011c01b86b7000a00ea029c0530002011c01b86b7000a00ec04e8063066a029403280f18caa274435d89ce814b027424883b107a200dc0008063066a001402386b70076001c03286cb19ba21e40698040813b001402380370d6e00ec00381310082027444c888b112e1b0c181887880a7189c0368047006e0ebc2808dbf014a3f14029801185ce004418440a5875e15b46df8047006e1adc002868d0c0e00ec03286ca80db117c1ea800500da0eec2698403183e3a2c78e40a386060192036c005008e00dc35b803b09e2117c1ea800707660004020804d014a01b42168760808f0ecc1eb80370d6e15a46e480a101e100de01b80070002001402080231f92018c0d6809701aa011a048c0d503be0154023403788060ecc051800501e6024401b80e4812337242788c1f147e1a0404840f381e6001c07a810281e7100c1d980a304c20b3401980f3022600da07ac0051db63fec1c98ad900b621cc36a40f3800e028c00280751ff60392051c3bb000a029c0038083014503c602187c481cf0a2c1468279050a08641a640438b86336414b4005800a010c27b80a08087001c021800f002d01de02a882e8087010c00284030c820282021c0f109220404000800b01ce001c2308463000a014c03b87671d3606b41c381d5180a01c4387870b0e821c5c021826506e103c620180051d820282073c00701ce003c02082e281cf003c03ac4b3061900c60d68030800b264c0738001000e018c00584f700ea0fd400240e78002018c199800b000e01040328878812302440994037806e3692070c5631fde074c0f981c28097352c0254047866608cc3a5874d0e2a34040288047070e000c7a783f510c5011614182750502014c23f80451151037605f82a708fd02ee020800681370f5440c80bb10710106020809a808b0104022403f808200fa004c0c3001103460d180e6802312a40084077876a01da024c12f0091032e217813c81530f5454a4027834a009a04fc3ab013d005e6ad8016814b0f5425e40a3868a000204cc7c9000101b603687f8806f0eac01b409792e20002044c3d7011102361e88f96810f0f5426c407f87ae3e8203dc46b00fd01ae1ea846880d3087c052406787aa237202ac1ad000101360208fe901360d1201cc6310dd50006026800f01520004003804100d6015404d8e7d018e001c046803919721c346568d570e161c5c3838c8d0082026c08d80d501c201a409a80dd054e1f846d08a911aa211f40434055800e01ac7fd805500560004046838d194e1bf437d872100f601a40338d51012e0acc0b88a98810f114c0b78487052a028a03dcdf100d7003c000808d0236001c020806b09c201ec02a83930daa0bf40358451001e02a401c80cb1bfe16a432d805a80f701ac003807b140200e203dc00700560004046810f00d21384228800f01520e3465386fd1b0635a41c0404d809a001c000808d001600e465c87070f2e010404d80991cae012c02a806b0726114427083cb1f5d013604c8001000e020c72b80551ff601ac07286b709f207ea000c0010072034403583b3009a345c3838c8d0c9e0f8c034404d8132001c02080010136395c17180548003100c068806b000e3d3c1c3841300aa00ac000843f1d7609c403440018826015400580d10002026404180a900d6001c249805a8003002c068800701aa0104000805b0d6e01ea000c3d701a201ac2098055000e00ac7a783870766035402080870376028427b83e500d2193c3918d0100020132068c8ed013203443e9805481a3395c003409182a20f540c181c9012102ee18e80ba8013034400440eba16e06f2074c31d054e0162014c1ad005100c601881a681cf076c01ec03d046501d672f867d0ced005e00b807480f7005c03d4097802e025a072c0170419038600b825281b7005c1f040d9802e0f6206bc01719d9002600b800881a3005c1ef40cf802e07da066c017047d016e00b805a8197005c7d64001802e0002061c01710fd02fe00b8adc8177005c6c740b7802e1c7205ac017038902be00b8fd08137005c04d40a9802e09a2050c01704c5026600b825c811b005c12b4087802e0942041c0170b9901ae00b81aa80d3005c0a94065802e0d4a02cc01706a9015e00b81fe80ab005c07c4045802e06d201fc017037100e600b8038807b1d2c3a6873b1ff900ee00b85ca80530ddc36740278a1a076c494401b8dd60ac417981b2802f006c00b80270322003c0d08007005235d43858d010e1e1d040f38217044a06ec6a5803f02be05c43fd8f110075006e01380070052006c007803d03ba3fec0a58d4b0dfa1c2465c8777037900f622c81430fca00a200dc029020a01ac3838c8d007a193c00d403f9956001a00dc00700520414035870b0e2e006c10b82250376005c06a80a11e76018c01f81410ff6016401d403f8e161c5c6808707005201940038359005600fa01ec02900d200f4073403f82f6011a01ec029020a009c198806b0e0e32340348ffb0c9e0112013c02900d2005c2cb8027007a015401f81a080ab0e4c36a801705aa023420a8ffb07a2036411281bb076a) (ReplayFast.packedGroup 6 0x17cc27f84d3039a132c0408763003e030400e40038022002c00a800307aa009a001c0150022003c0058007065e000c019801b00e9000e002800700060c3c00a8011001e000419780eb020e006e03c801a8007001c65c870b0e2e3404008800b005e035401584af0006396a015c00701aa32e43858d01000200441fa83b5035a01441c383650a0e0ad200ac00500120044005856f00020ccc031800704260b3465c870d195a005410284f90ce6043c55290bf02ea0fe415c82bf10dd00560028009000e084c008800b059a32e43858d01001e012a008c00900020ccc0318007174a004416680151ff6040a00ac009000a00041998063174a0044166829903c200bc02d84f90ce600ac01d801510790046004801107aa0f5c0724011801200041998063174a009c072800500020ccc0318ba5002204d46a480ed02fd0046000833300c62e940178011005900be0028117023608c2016ce53000d00460088006804f0014003832f09ea00844698135006a0046008807680430014063401f82ca229a00dc563076a0e4c16a808d0daa106401f80e10bd2117432387630436108c21285eb0d6a006a009c027001b01742384009800a003435b800900b21a42004c013000e0b2400483d7001a1adc05e821f0032024c00f804c8027001c0028013001a1adc010800100b200ec33984f900a607c426b80a3045100861648009800a0f5400680090d6e010401783b700460df401080ac801b0034009c03f000d00360038055001a1adc00980a11281004e19d8000801b001400980070d6e0194006800900020124020800b09ae0edc1778297007600b427c8673211618a2016c00d0d6e0f540d6804f064200da009c0070d6e02840068013005a0154027402d800a1adc26384f88027015435b831f001a004c60480d7054e00240428065017e2f6c052802d00fa055c22383b70f1100b60208008801b1adc0168047000a0164004802d010a000435b800d00a613e400383b7008600c2006c0090d6e003400380411ff6034c66e805e801b00b40a8800c805b1adc016805719b20a5c35b80570f0600b202bc00900ae00b41ea86230d6e3fec02980d3076e182466e805f090a00dc006807b04fe11ac054405f843e15a405b405381760022016c02d00b21adc0298ffb001a017c10f80b480bf034c66e807e801b00147fd800100121adc01d800709920cec020806b00da017c00681a080db001435b81370192036a035c005000e12fc0de400d84d6003202fc453000e000406a83f10e5e1cc46c18d010b5a104202cc00900af002c05d405388d61f0c2148086805b1adc016804d81421f12016c007005a001400380090d6e010427c800b0076014a016c04d075a1adc03286b7005a012468c404d8d6e00b410d831b012600640e5804980121adc02081f100c9011e15480d68087010c3fc4037951a01ac357402d85520162009c6ab0a79004606282ab08fd002600280090026002c00086b7000e0cec08d80cd000a0f540638135002100ae00284f90ce62172004c0050026003c00480010d6e037c19d80d5005a00140058231005307640004013800a00a41178001002608c40f080090d6e217c015803a805b216c06e881e8053004c000802d061600a4003402d8cb6004c01680370cb6000435b811b09da1dcc003833b01aa070456d84531b4e0b6a01bc0010ee6081a016c00109be114408d80070676035456d402b8912006468f4013998200260098009107e1adc05040138236004a014c4ed05e1004e002800900021adc009800b03e6018c54d833500ca20e2009c00500121adc6648231002600ec08b883e802700140048cc90462045c1eb80070012000435b833b0023035441c80e910310026002800703aa04040048013046201c43878d1d0052015c00a80050026001c004823103aa0404038870f1a3a00a411786b7007606f45b4801100c500a600081f3064e018a009c0050012004c0f9813c80270014004813d0026005617a817e80230bfc080801080271adc080803b002a032417f80118026004200ac6b70076040420680050d6e12d2004c10103aa07c4002800b0d6e0022009cba5002a004c41f4015800a1adc27c4013800a032a008c879081a1b2444540058766000402380370d6e001c002803b0022004c26b81f1007e06b403280c31281004e0028047006e1adc01d80070082004c03280c310f1004e00880050806011c01b86b70076001c020883f00be119425280011dca1a1c00980ab06da01242838311058e27cc0194011805200140088403008e00dc35b803b000e125c01580411132225c33386bd0c4610f443c836700ca02bc15480bf17b600541778763039500ae00884970052001402380370d6e00ec098826b00ca2182014c40300da011c01b86b7000e294c3fc8e131e6a33a47ee84d5039e074c00c808b00e60102008c06d008e00dc35b801108060dea008c001008e00dc35b8005007600442018f4f009a027404b805700c60cd4032898080230e1c0028047006e1adc01d8011000201b40038393009a0274031802b01ce0a940a082d10a362b24014402b800a011c000800702960cc402a802b03be00b2073c037000202740318335000a011c35b803b0d3201944e8404d800a011c01b86b700760132052c27d05120162029c0f10caa1b2436189fe8023)) (q (ReplayFast.packedGroup 4 0x3c006820701660c3406a811b1cae11440b783cb02161cb41c988c4802300240728011002e0edc05340178012000c008800701ca0f5c00680150166087c02a80d5023605bc0478731004a3f5a00ac003000e004e014809880230024001800701ca00340008041076e008c0d6801103aa07c411980630b3a1d2a008c005076e36941eb806909ae0dbc0778cdf016211c2006c003000a0004006800f0016037c11881d90f9100360028003045e143400081a501b2001c06a803c8007001400080070666018c001804100fa0044006820907ba060406a8723073e34041fa8f4f070e39d2006c009000a001c00180410016004402d83b700020ccc031807d03e2004c09d83f51e3a020c1eb80691b4a0dbc00640138012001400380110006010400583b700020ccc031807d03e2043c15280e507ae01a46d2836f007e004a008c009000e000c02080010666018c0f880111ff6038c0678e5703610046003800300820004199806303e23fec067801701aa01540088045000d0046000833300c6004433d83d5000e000c02083b7002a0ebc3f587891e3900561ea8007000601041db80010666018c0f884d70762119c05c4011800e000c020800b00020ccc03181f11ff6033c04184f5065e00fc11483d500460edc37686f10c5e034c31a85150fd6) (ReplayFast.packedGroup 3 0x1200140068015000e02540008231059a02ec08d800e8003001c000800300c60244004800300c6002c003800d00020a6400889230342025c0844011800e002c00683311ff60182001c00d0016001c0088ffb00de000c0038095000201540098051070e31ec28380d08027000c00087031a3a076c1194011800a000c004807d099200340f884d7076e019c04a83d50b12087c24480691b4a41e400c817702f2022417c846701263a142fa813f0986132c0b3872f0e42027c01c8174801f008409a80031072003473e809b10320d1c23f400d800e004400580410006004c00180110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30210 : (runProg 6 (evenMask 217) (s30210,get4 s30210 0) p30210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h18 h38 h52 h56 h71 h74 h80 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30210 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1148,Z5907,Z1148,Z1148⟩,⟨(R u98 Z2148 98),Z7679,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z332 71),(R Z4861 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1384 91),Z6470,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2350 u38 38),Z3200⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨Z1541,Z6773,Z1541,Z1541⟩,(R u121 Z2525 121),Z3355⟩,⟨⟨(R u18 Z898 18),(R Z5460 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1814 u97 97),Z7008,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2792,Z3658⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4738 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u71 Z1193 71),(R Z5997 u104 104),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2251 108),Z7718,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4908,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1423 91),Z6522,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2378,Z3234⟩,⟨⟨(R u16 Z687 16),(R Z5273 u56 56),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1586 91),Z6836,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2632,Z3443⟩,⟨⟨(R u52 Z999 52),Z5603,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1885 37),(R Z7335 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2830 u56 56),Z3719⟩⟩,⟨⟨⟨Z141,(R Z4765 u8 8),Z141,Z141⟩,⟨Z1239,Z6065,Z1239,Z1239⟩,⟨(R u108 Z2268 108),Z7785,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u91 Z541 91),Z5073,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1482 85),(R Z6608 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2411,Z3271⟩,⟨⟨(R u16 Z727 16),(R Z5369 u56 56),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1636,Z6872,Z1636,Z1636⟩,(R u52 Z2663 52),Z3495⟩,⟨⟨(R u85 Z1069 85),(R Z5702 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1959 37),Z7369,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2887,Z3795⟩⟩,⟨⟨⟨Z192,(R Z4810 u8 8),Z192,Z192⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6094,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),(R Z7816 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3175⟩,⟨⟨Z639,Z5110,Z639,Z639⟩,⟨Z1513,Z6656,Z1513,Z1513⟩,(R u16 Z2439 16),Z3305⟩,⟨⟨(R u16 Z790 16),Z5405,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u98 Z1752 98),Z6976,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u101 Z2734 101),Z3599⟩,⟨⟨Z1111,(R Z5798 u56 56),Z1111,Z1111⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7642,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2934 121),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1174 u7 7) u21 21),Z5956,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u98 Z2160 98),Z7687,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z346 71),(R Z4883 u8 8),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u91 Z1389 91),Z6482,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2354 u38 38),Z3204⟩,⟨⟨(R u16 Z675 16),Z5186,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1548,Z6818,Z1548,Z1548⟩,(R u52 Z2542 52),Z3373⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z5468,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u52 Z1824 52),(R Z7014 u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2799,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4744 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1212,Z6006,Z1212,Z1212⟩,⟨(R u108 Z2255 108),Z7724,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z443 65),(R Z4948 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),(R Z6570 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2382,Z3246⟩,⟨⟨Z691,Z5321,Z691,Z691⟩,⟨(R u91 Z1596 91),Z6850,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2642 u116 116),Z3449⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z5633,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u101 Z1892 101),Z7341,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2839,Z3745⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R Z4789 u8 8),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1246,(R Z6070 u104 104),Z1246,Z1246⟩,⟨(R u108 Z2273 108),Z7790,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z554 91),Z5081,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,(R Z6618 u104 104),Z1500,Z1500⟩,Z2421,Z3280⟩,⟨⟨Z740,(R Z5378 u56 56),Z740,Z740⟩,⟨Z1647,Z6877,Z1647,Z1647⟩,(R (R u52 Z2670 52) u56 56),Z3545⟩,⟨⟨(R u85 Z1083 85),(R Z5734 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1970 37),(R Z7375 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2906 u104 104) u116 116),Z3811⟩⟩,⟨⟨⟨Z247,(R Z4831 u8 8),Z247,Z247⟩,⟨(R Z1355 u82 82),Z6248,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2316 101),Z7836,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3182⟩,⟨⟨Z644,(R Z5123 u56 56),Z644,Z644⟩,⟨Z1521,Z6720,Z1521,Z1521⟩,Z2449,Z3312⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5410,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6981,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u101 (R u85 Z2742 85) 101),Z3613⟩,⟨⟨Z1115,(R Z5843 u56 56),Z1115,Z1115⟩,⟨(R u121 Z2093 121),Z7657,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2938 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1178 85),Z5982,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2193 u44 44),Z7702,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4888 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1393 91),Z6500,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2365,Z3208⟩,⟨⟨Z679,(R Z5204 u56 56),Z679,Z679⟩,⟨(R u27 Z1559 27),Z6824,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u98 Z2573 98),Z3380⟩,⟨⟨(R u91 Z964 91),(R Z5505 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1840 u34 34) u44 44),Z7025,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,Z2803,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4753 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6022,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),Z7731,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3091⟩,⟨⟨(R u10 Z472 10),Z4979,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1446,Z6584,Z1446,Z1446⟩,Z2390,Z3260⟩,⟨⟨Z717,Z5341,Z717,Z717⟩,⟨(R u16 Z1614 16),Z6855,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u52 Z2649 52),Z3471⟩,⟨⟨Z1021,(R Z5643 u56 56),Z1021,Z1021⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7347,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2847,Z3750⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z4795 u8 8) u56 56),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1253,Z6078,Z1253,Z1253⟩,⟨(R u37 Z2278 37),(R Z7803 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z565,Z5085,Z565,Z565⟩,⟨Z1504,(R Z6622 u104 104),Z1504,Z1504⟩,Z2430,Z3292⟩,⟨⟨(R u71 Z765 71),Z5388,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1655 u80 80),Z6920,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u37 Z2703 37),Z3551⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z5749 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z7386,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R (R Z2910 u104 104) u116 116),Z3817⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z4844 u8 8),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u27 Z1363 27),(R Z6264 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2325,Z3188⟩,⟨⟨Z656,(R Z5144 u56 56),Z656,Z656⟩,⟨Z1530,Z6726,Z1530,Z1530⟩,(R u108 Z2462 108),Z3316⟩,⟨⟨Z830,Z5415,Z830,Z830⟩,⟨Z1773,Z6987,Z1773,Z1773⟩,(R (R Z2774 u38 38) u56 56),Z3619⟩,⟨⟨(R u85 Z1129 85),(R Z5853 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2106 121),(R Z7662 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4733 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5988,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u108 Z2205 108),(R Z7707 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z385 71),(R (R Z4900 u8 8) u56 56),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u27 Z1398 27),(R Z6504 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2374,Z3219⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z5218 u56 56),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u27 Z1571 27),Z6830,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2597 52),Z3417⟩,⟨⟨(R u91 Z977 91),(R Z5547 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z7034,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,Z2821,Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4757 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1233,Z6053,Z1233,Z1233⟩,⟨(R u108 Z2263 108),(R Z7774 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z5057,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1470,Z6598,Z1470,Z1470⟩,Z2404,Z3265⟩,⟨⟨(R Z721 u80 80),(R Z5359 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1623 16),(R Z6861 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u52 Z2656 52),Z3488⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5656,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z1939 101),Z7364,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2855,Z3756⟩⟩,⟨⟨⟨Z188,(R Z4801 u8 8),Z188,Z188⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6082,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z7809 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3166⟩,⟨⟨(R u108 Z600 108),Z5095,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1509,(R Z6626 u104 104),Z1509,Z1509⟩,Z2434,Z3298⟩,⟨⟨(R u16 Z781 16),Z5401,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6929,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2714 37),Z3579⟩,⟨⟨(R u18 Z1107 18),(R Z5779 u56 56),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2016,Z7637,Z2016,Z2016⟩,(R u121 Z2930 121),Z3830⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4855 u8 8) u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1380 91),Z6458,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2341,Z3196⟩,⟨⟨(R Z666 u69 69),Z5158,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1536,Z6767,Z1536,Z1536⟩,(R (R Z2485 u80 80) u104 104),Z3341⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5436,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1797,Z7003,Z1797,Z1797⟩,(R (R Z2779 u38 38) u56 56),Z3649⟩,⟨⟨Z1136,(R Z5863 u56 56),Z1136,Z1136⟩,⟨(R u10 Z2136 10),Z7673,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u57 Z2947 57),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1157,Z5953,Z1157,Z1157⟩,⟨(R u108 (R u98 Z2154 98) 108),Z7680,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z334 71),(R Z4863 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1385 91),Z6472,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2351 u38 38),Z3201⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z5180,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1542,Z6774,Z1542,Z1542⟩,(R u121 Z2529 121),Z3357⟩,⟨⟨(R u18 Z901 18),Z5461,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1815 u97 97),(R Z7010 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2794,Z3661⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4741 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u71 Z1194 71),(R Z5998 u104 104),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2252 108),Z7720,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4909,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1424 91),Z6524,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2379,Z3239⟩,⟨⟨(R u10 Z688 10),(R Z5309 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1590 91),Z6837,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2636,Z3445⟩,⟨⟨(R u18 Z1001 18),(R Z5604 u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7337,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2831 u56 56),Z3724⟩⟩,⟨⟨⟨Z149,(R Z4767 u8 8),Z149,Z149⟩,⟨Z1241,Z6066,Z1241,Z1241⟩,⟨(R u108 Z2270 108),Z7786,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),Z5075,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,(R Z6610 u104 104),Z1483,Z1483⟩,Z2412,Z3274⟩,⟨⟨(R u16 Z728 16),Z5371,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1641,Z6873,Z1641,Z1641⟩,(R u52 Z2667 52),Z3536⟩,⟨⟨(R u85 Z1070 85),(R Z5704 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1960 37),(R Z7371 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2889,Z3799⟩⟩,⟨⟨⟨Z193,(R Z4812 u8 8),Z193,Z193⟩,⟨(R u18 (R u10 Z1321 10) 18),Z6096,(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u101 Z2310 101),(R Z7817 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3178⟩,⟨⟨Z640,Z5115,Z640,Z640⟩,⟨Z1514,Z6668,Z1514,Z1514⟩,Z2443,Z3308⟩,⟨⟨(R u16 Z793 16),Z5406,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u98 Z1755 98),Z6977,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u101 (R u85 Z2736 85) 101),Z3602⟩,⟨⟨(R u18 Z1112 18),(R Z5813 u56 56),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7652 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2935 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3891,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1175 85),Z5966,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2170,(R Z7697 u104 104),Z2170,Z2170⟩,(R u121 Z2975 121)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z4885 u8 8) u56 56),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1390 91),Z6486,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2355 u38 38),Z3205⟩,⟨⟨(R u10 Z676 10),(R Z5187 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1549,Z6820,Z1549,Z1549⟩,(R u52 (R u18 Z2545 18) 52),Z3375⟩,⟨⟨(R u18 (R Z908 u2 2) 18),(R Z5490 u56 56),(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨Z1825,(R Z7015 u104 104),Z1825,Z1825⟩,Z2800,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4747 u8 8) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1222 u8 8),Z6008,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2256 108),Z7725,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u52 Z3063 52)⟩,⟨⟨(R u65 Z450 65),Z4953,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),(R Z6572 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2387,Z3251⟩,⟨⟨Z705,Z5322,Z705,Z705⟩,⟨(R u91 Z1597 91),Z6851,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2644 u116 116),Z3463⟩,⟨⟨(R u52 Z1007 52),(R Z5634 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1895 101),Z7342,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2840,Z3746⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4792 u8 8),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1247,(R Z6071 u104 104),Z1247,Z1247⟩,⟨(R u108 Z2274 108),Z7794,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z555 91),Z5082,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,(R Z6619 u104 104),Z1501,Z1501⟩,Z2424,Z3283⟩,⟨⟨(R Z750 u7 7),Z5383,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1650,Z6881,Z1650,Z1650⟩,(R (R u52 Z2672 52) u56 56),Z3546⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5736,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R Z7376 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2907 u116 116),Z3813⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R (R Z4834 u8 8) u56 56),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1356 u74 74),Z6250,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2317 101),Z7840,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3183⟩,⟨⟨Z645,Z5124,Z645,Z645⟩,⟨Z1524,Z6722,Z1524,Z1524⟩,(R u16 Z2450 16),Z3313⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5412 u56 56),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6983,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u101 (R u85 Z2745 85) 101),Z3614⟩,⟨⟨(R u85 Z1123 85),(R Z5847 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u121 Z2096 121),Z7658,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2939 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1180 71),Z5983,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u108 Z2197 108),Z7703,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R (R Z4894 u8 8) u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1394,(R Z6501 u104 104),Z1394,Z1394⟩,Z2367,Z3209⟩,⟨⟨Z680,Z5209,Z680,Z680⟩,⟨(R u27 Z1564 27),Z6826,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u98 Z2584 98),Z3412⟩,⟨⟨(R u91 Z967 91),Z5506,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z7028,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,Z2804,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4754 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6026,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2260 108),(R Z7770 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u10 Z475 10),(R Z5017 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1447,Z6592,Z1447,Z1447⟩,Z2394,Z3262⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z5348 u56 56),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u16 Z1620 16),(R Z6857 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u52 Z2650 52),Z3472⟩,⟨⟨Z1032,Z5645,Z1032,Z1032⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7350,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2850,Z3752⟩⟩,⟨⟨⟨Z174,(R Z4796 u8 8),Z174,Z174⟩,⟨Z1254,Z6079,Z1254,Z1254⟩,⟨(R u37 Z2285 37),(R Z7805 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z5086,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1505,(R Z6623 u104 104),Z1505,Z1505⟩,Z2431,Z3294⟩,⟨⟨(R u71 Z768 71),(R Z5393 u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1656 u80 80),Z6923,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u37 Z2706 37),Z3572⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5769,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1998 101),Z7387,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z2911 u104 104) u116 116),Z3818⟩⟩,⟨⟨⟨Z287,(R Z4847 u8 8),Z287,Z287⟩,⟨(R u27 Z1377 27),Z6286,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2329,Z3192⟩,⟨⟨Z657,Z5145,Z657,Z657⟩,⟨Z1533,Z6728,Z1533,Z1533⟩,Z2464,Z3317⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z5416,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1786,Z6989,Z1786,Z1786⟩,(R (R Z2776 u38 38) u56 56),Z3620⟩,⟨⟨(R u85 Z1130 85),Z5854,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2112 u97 97),(R Z7664 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2943 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4734 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5994,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2207,(R Z7709 u104 104),Z2207,Z2207⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4901 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1402 27),Z6510,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2375,Z3220⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z5221,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1580 91),(R Z6831 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2600 52),Z3420⟩,⟨⟨(R u91 Z980 91),Z5587,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z7035,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2824,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4758 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,Z6054,Z1235,Z1235⟩,⟨(R u108 Z2265 108),(R Z7775 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z5060,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R Z1472 u21 21),(R Z6605 u104 104),(R Z1472 u21 21),(R Z1472 u21 21)⟩,Z2405,Z3267⟩,⟨⟨(R Z722 u74 74),Z5361,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u16 Z1626 16),(R Z6862 u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u52 Z2657 52),Z3489⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z5659 u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1940 101),Z7365,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2856,Z3757⟩⟩,⟨⟨⟨Z189,(R Z4802 u8 8),Z189,Z189⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6083,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2294 37),(R Z7810 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3172⟩,⟨⟨(R u108 Z611 108),Z5097,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,(R Z6627 u104 104),Z1510,Z1510⟩,Z2435,Z3299⟩,⟨⟨(R u16 Z784 16),Z5402,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6971,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2722 u21 21),Z3589⟩,⟨⟨(R u18 Z1108 18),Z5781,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7638,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2931 121),Z3833⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4856 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1381 91),Z6460,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2342,Z3197⟩,⟨⟨(R Z668 u69 69),Z5172,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1538,Z6768,Z1538,Z1538⟩,(R u121 Z2516 121),Z3351⟩,⟨⟨(R u18 Z885 18),Z5438,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1799,Z7004,Z1799,Z1799⟩,Z2784,Z3651⟩,⟨⟨Z1137,(R Z5869 u56 56),Z1137,Z1137⟩,⟨(R (R Z2138 u34 34) u44 44),Z7675,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u57 Z2948 57),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5954,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u108 Z2155 108),Z7681,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u71 Z335 71),(R (R Z4864 u8 8) u56 56),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1387 91),Z6474,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2352,Z3202⟩,⟨⟨(R u16 Z673 16),(R Z5183 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1544,Z6776,Z1544,Z1544⟩,(R Z2537 u97 97),Z3359⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z5462,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R Z1817 u97 97),(R Z7011 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2796,Z3663⟩⟩,⟨⟨⟨Z88,(R Z4742 u8 8),Z88,Z88⟩,⟨Z1201,(R Z5999 u104 104),Z1201,Z1201⟩,⟨(R u108 Z2253 108),Z7721,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z417 1),Z4914,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1425 91),Z6530,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2380,Z3240⟩,⟨⟨(R u10 Z689 10),Z5314,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1591 91),Z6838,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2639,Z3446⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z5606,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u101 Z1889 101),Z7338,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2834,Z3742⟩⟩,⟨⟨⟨Z161,(R Z4784 u8 8),Z161,Z161⟩,⟨Z1243,Z6067,Z1243,Z1243⟩,⟨(R u108 Z2271 108),Z7788,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),Z5077,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1493 85),(R Z6612 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2416,Z3276⟩,⟨⟨(R u16 Z731 16),Z5372,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1643,Z6875,Z1643,Z1643⟩,(R (R u52 Z2668 52) u56 56),Z3539⟩,⟨⟨(R u85 Z1072 85),(R Z5713 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1961 37),(R Z7372 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2894,Z3805⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4815 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u18 (R u10 Z1324 10) 18),Z6098,(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u101 Z2311 101),Z7834,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3180⟩,⟨⟨Z642,Z5116,Z642,Z642⟩,⟨Z1515,Z6715,Z1515,Z1515⟩,(R u16 Z2444 16),Z3310⟩,⟨⟨(R u16 Z796 16),(R Z5408 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6979,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u101 Z2738 101),Z3603⟩,⟨⟨(R u18 Z1113 18),(R Z5834 u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u57 Z2067 57),Z7654,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2936 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4033 u8 8) u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1176 85),Z5968,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2181,Z7699,Z2181,Z2181⟩,(R u121 Z2976 121)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4886 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1391 91),Z6490,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2358,Z3206⟩,⟨⟨(R u10 Z677 10),(R Z5189 u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1554 27),(R Z6821 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 (R u18 Z2554 18) 52),Z3376⟩,⟨⟨(R u18 (R Z909 u2 2) 18),Z5492,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u52 Z1828 52),Z7022,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2801,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4748 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1223 u56 56),Z6010,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2257 108),Z7726,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z455 u74 74),Z4954,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1429 91),Z6580,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2388,Z3258⟩,⟨⟨Z706,(R Z5323 u56 56),Z706,Z706⟩,⟨(R u91 Z1598 91),Z6853,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2645 u116 116),Z3469⟩,⟨⟨(R u52 Z1008 52),Z5636,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1896 101),Z7344,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2841,Z3747⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4793 u8 8),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1249,(R Z6072 u104 104),Z1249,Z1249⟩,⟨(R u108 Z2275 108),Z7795,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z557 91),Z5083,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,(R Z6620 u104 104),Z1502,Z1502⟩,Z2427,(R Z3288 u56 56)⟩,⟨⟨(R u71 Z761 71),Z5385,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R Z1653 u80 80),Z6882,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R u52 Z2673 52) u56 56),Z3547⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z5747 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z7383,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z2908 u104 104) u116 116),Z3814⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R Z4838 u8 8),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R (R Z1357 u74 74) u82 82),Z6258,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u101 Z2320 101),Z7841,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3184⟩,⟨⟨Z647,Z5131,Z647,Z647⟩,⟨Z1526,(R Z6723 u104 104),Z1526,Z1526⟩,(R u16 Z2451 16),Z3314⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5413 u56 56),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6984 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u101 (R u85 Z2746 85) 101),Z3615⟩,⟨⟨(R u85 Z1124 85),(R Z5848 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2100 121),Z7659,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2940 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4163,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1182 71),Z5984,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u108 Z2198 108),Z7704,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z380 71),(R (R Z4898 u8 8) u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u27 Z1395 27),(R Z6502 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2369,Z3210⟩,⟨⟨Z681,Z5211,Z681,Z681⟩,⟨(R u27 Z1565 27),Z6827,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2589 u82 82) u116 116),Z3413⟩,⟨⟨(R u91 Z970 91),Z5507,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1848 98),Z7029,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2805,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4755 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1230,Z6038,Z1230,Z1230⟩,⟨(R u108 Z2261 108),(R Z7771 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u10 Z478 10),(R Z5038 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1468 u21 21),Z6594,(R Z1468 u21 21),(R Z1468 u21 21)⟩,Z2398,Z3263⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5350,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1621,(R Z6858 u104 104),Z1621,Z1621⟩,(R u52 Z2651 52),Z3473⟩,⟨⟨(R Z1036 u82 82),(R Z5648 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7352,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2853,Z3754⟩⟩,⟨⟨⟨Z180,(R Z4797 u8 8),Z180,Z180⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6080,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),(R Z7806 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3155⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z5089,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1506,(R Z6624 u104 104),Z1506,Z1506⟩,Z2432,Z3295⟩,⟨⟨(R u71 Z770 71),(R Z5399 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1657 u80 80),(R Z6924 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u37 Z2708 37),Z3574⟩,⟨⟨Z1095,(R Z5770 u56 56),Z1095,Z1095⟩,⟨(R u101 (R u71 Z1999 71) 101),Z7634,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u57 Z2915 57),Z3823⟩⟩,⟨⟨⟨Z289,(R Z4852 u8 8),Z289,Z289⟩,⟨(R u91 Z1378 91),Z6450,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2330,Z3193⟩,⟨⟨Z660,Z5146,Z660,Z660⟩,⟨Z1534,Z6729,Z1534,Z1534⟩,(R u108 Z2467 108),Z3321⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z5417,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1787,Z6991,Z1787,Z1787⟩,(R (R Z2777 u38 38) u56 56),Z3642⟩,⟨⟨(R u85 Z1131 85),(R Z5857 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2117,(R Z7665 u104 104),Z2117,Z2117⟩,(R u121 Z2945 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4735 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 Z1189 85),Z5995,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2222,(R Z7710 u104 104),Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z406,(R Z4903 u8 8),Z406,Z406⟩,⟨(R u91 Z1421 91),Z6514,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2376,Z3231⟩,⟨⟨(R u16 Z685 16),Z5235,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1584 91),Z6833,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2604 52),Z3425⟩,⟨⟨Z989,Z5591,Z989,Z989⟩,⟨(R u37 Z1880 37),Z7036,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2827 u56 56),Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4761 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1237,Z6055,Z1237,Z1237⟩,⟨(R u108 Z2266 108),Z7782,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z5065,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u85 Z1475 85),(R Z6606 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2406,Z3268⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5366,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1628,Z6869,Z1628,Z1628⟩,(R u52 Z2661 52),Z3491⟩,⟨⟨(R Z1040 u116 116),(R Z5689 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1941 101),Z7367,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2857,Z3763⟩⟩,⟨⟨⟨Z190,(R Z4806 u8 8),Z190,Z190⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6084,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2296 37),(R Z7811 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3173⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5099,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1511,Z6654,Z1511,Z1511⟩,Z2437,Z3301⟩,⟨⟨(R u16 Z787 16),Z5403,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6973,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 Z2729 101),Z3591⟩,⟨⟨Z1109,(R Z5783 u56 56),Z1109,Z1109⟩,⟨(R (R Z2033 u8 8) u38 38),Z7640,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2932 121),Z3835⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4857 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1382 91),(R Z6462 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2345,Z3198⟩,⟨⟨(R Z669 u69 69),(R Z5174 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1539,Z6770,Z1539,Z1539⟩,(R u121 Z2519 121),Z3352⟩,⟨⟨(R u18 Z894 18),Z5447,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1812 u97 97),Z7006,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2788,Z3652⟩,⟨⟨Z1141,(R Z5870 u56 56),Z1141,Z1141⟩,⟨(R u108 Z2144 108),Z7676,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2950 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1173 u7 7),Z5955,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z7685,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u71 Z336 71),(R (R Z4872 u8 8) u56 56),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u91 Z1388 91),Z6476,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2353 u38 38),Z3203⟩,⟨⟨(R u16 Z674 16),Z5184,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1546,Z6777,Z1546,Z1546⟩,Z2541,Z3372⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z5463,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1818,(R Z7013 u104 104),Z1818,Z1818⟩,Z2797,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4743 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1202,(R Z6000 u104 104),Z1202,Z1202⟩,⟨(R u108 Z2254 108),Z7722,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z424 1),(R Z4933 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1426 91),Z6532,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2381,Z3245⟩,⟨⟨(R u10 Z690 10),Z5316,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1592 91),(R Z6848 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2641 u116 116),Z3447⟩,⟨⟨(R u52 (R u18 Z1004 18) 52),Z5612,(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨(R u101 Z1891 101),Z7340,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2837,Z3743⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z4788 u8 8),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1244,Z6068,Z1244,Z1244⟩,⟨(R u108 Z2272 108),Z7789,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z550 91),Z5079,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,(R Z6617 u104 104),Z1496,Z1496⟩,Z2418,Z3277⟩,⟨⟨(R u16 Z734 16),Z5377,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1645,Z6876,Z1645,Z1645⟩,(R (R u52 Z2669 52) u56 56),Z3540⟩,⟨⟨(R u85 Z1077 85),Z5732,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1969 37),(R Z7374 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2900,Z3810⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4827 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1354 u74 74) u82 82),Z6246,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u101 Z2313 101),Z7835,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3181⟩,⟨⟨Z643,Z5120,Z643,Z643⟩,⟨Z1519,Z6719,Z1519,Z1519⟩,(R u16 Z2445 16),Z3311⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5409,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6980,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u101 Z2740 101),Z3604⟩,⟨⟨(R u18 Z1114 18),(R Z5839 u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2086,Z7655,Z2086,Z2086⟩,(R u121 Z2937 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4035 u8 8) u56 56),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5981,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2188,Z7700,Z2188,Z2188⟩,(R u121 Z2977 121)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4887 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1392 91),Z6498,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2359,Z3207⟩,⟨⟨(R u10 Z678 10),Z5201,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1558 27),Z6823,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 (R u18 Z2556 18) 52),Z3378⟩,⟨⟨(R u27 Z941 27),(R Z5503 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 Z1837 52),Z7024,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2802,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4752 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6018,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2258 108),Z7730,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u10 Z471 10),(R Z4962 u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1430 91),Z6582,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2389,Z3259⟩,⟨⟨Z707,Z5340,Z707,Z707⟩,⟨Z1606,Z6854,Z1606,Z1606⟩,Z2646,Z3470⟩,⟨⟨(R u52 Z1009 52),(R Z5639 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1901 101),(R Z7345 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2845,Z3749⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4794 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1252,Z6077,Z1252,Z1252⟩,⟨Z2276,Z7796,Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z558 91),(R Z5084 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,(R Z6621 u104 104),Z1503,Z1503⟩,Z2429,(R Z3289 u56 56)⟩,⟨⟨(R u71 Z764 71),(R Z5386 u56 56),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1654,Z6883,Z1654,Z1654⟩,Z2700,Z3550⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z5748 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1996 101),Z7385,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2909 u104 104),Z3816⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4842 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1358 u74 74) u82 82),Z6260,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u101 Z2322 101),Z7846,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187⟩,⟨⟨Z654,Z5141,Z654,Z654⟩,⟨Z1529,Z6725,Z1529,Z1529⟩,(R u16 Z2455 16),Z3315⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5414 u56 56),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1765,Z6986,Z1765,Z1765⟩,Z2753,Z3616⟩,⟨⟨(R u85 Z1125 85),(R Z5849 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2102 121),(R Z7661 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2941 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4693 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1184 71),Z5986,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u108 Z2201 108),(R Z7706 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z382 71),(R (R Z4899 u8 8) u56 56),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u27 Z1396 27),(R Z6503 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2371,Z3211⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z5215,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u27 Z1566 27),Z6828,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2594,Z3415⟩,⟨⟨(R u91 Z971 91),Z5508,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1853 108),Z7030,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2806,Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4756 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1231,Z6040,Z1231,Z1231⟩,⟨(R u108 Z2262 108),(R Z7773 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z5053 u56 56),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R Z1469 u21 21),Z6596,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2403,Z3264⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5352,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u16 Z1622 16),(R Z6860 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u52 Z2655 52),Z3475⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z5649 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z7362 u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z2854,Z3755⟩⟩,⟨⟨⟨Z184,(R Z4800 u8 8),Z184,Z184⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6081,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R Z7807 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3158⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z5092,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1507,(R Z6625 u104 104),Z1507,Z1507⟩,Z2433,Z3297⟩,⟨⟨(R Z773 u80 80),Z5400,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1658 u80 80),Z6926,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u37 Z2712 37),Z3575⟩,⟨⟨(R u18 Z1106 18),(R Z5775 u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z7635 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u57 Z2929 57),Z3824⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4854 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1379 91),Z6452,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2332,Z3194⟩,⟨⟨(R Z665 u69 69),Z5147,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1535,Z6730,Z1535,Z1535⟩,(R u108 Z2473 108),Z3326⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5432,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1788,(R Z7001 u104 104),Z1788,Z1788⟩,(R Z2778 u38 38),Z3645⟩,⟨⟨Z1135,(R Z5858 u56 56),Z1135,Z1135⟩,⟨(R u10 Z2124 10),(R Z7666 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z2946,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4736 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5996,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u108 Z2250 108),(R Z7711 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4906,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1422 91),Z6516,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2377,Z3232⟩,⟨⟨(R u16 Z686 16),(R Z5264 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1585 91),Z6834,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2606,Z3441⟩,⟨⟨(R u18 Z990 18),Z5601,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 Z1881 37),Z7334,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2829 u56 56),Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4764 u8 8) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,Z6058,Z1238,Z1238⟩,⟨(R u108 Z2267 108),Z7784,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z534,Z5066,Z534,Z534⟩,⟨(R u85 Z1481 85),(R Z6607 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2407,Z3270⟩,⟨⟨Z724,Z5368,Z724,Z724⟩,⟨Z1634,Z6871,Z1634,Z1634⟩,(R u52 Z2662 52),Z3493⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5691,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1958,Z7368,Z1958,Z1958⟩,Z2858,Z3793⟩⟩,⟨⟨⟨Z191,(R (R Z4809 u8 8) u56 56),Z191,Z191⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6090,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),(R Z7815 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3174⟩,⟨⟨Z618,Z5101,Z618,Z618⟩,⟨Z1512,Z6655,Z1512,Z1512⟩,Z2438,Z3303⟩,⟨⟨(R u16 Z789 16),(R Z5404 u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u98 Z1750 98),(R Z6974 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u101 Z2732 101),Z3596⟩,⟨⟨Z1110,(R Z5785 u56 56),Z1110,Z1110⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7641,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2933 121),Z3837⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4858 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1383 91),(R Z6464 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2348,Z3199⟩,⟨⟨(R Z670 u69 69),Z5176,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1540,(R Z6771 u104 104),Z1540,Z1540⟩,(R u121 Z2523 121),Z3353⟩,⟨⟨(R u18 Z896 18),Z5457,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1813 u97 97),Z7007,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2790,Z3656⟩,⟨⟨(R Z1147 u82 82),(R Z5871 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u108 (R u98 Z2145 98) 108),Z7677,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,(R u57 Z2951 57),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30210 ok30210)
