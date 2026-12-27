import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 88521357598865) (lf 1144050660901109880) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862469153) (lf 84671925010446) (lf 70922862469153) (lf 70922862469153)) (lf 1639378441399517284)) (node (node (lf 95118293082253) (lf 3342721) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920724715757726105608) (lf 12013748250) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130856783569038) (lf 1153002877057892372) (lf 130856783569038) (lf 130856783569038)) (lf 1728691)) (node (node (lf 117110136348821) (lf 6198817663272125448220) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622125) (lf 666609719791747080) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255152219) (lf 8707854082677108604960) (lf 8255152219) (lf 8255152219)) (lf 1153060609606975708)) (node (node (lf 6241361947) (lf 1080973873006575656) (lf 6241361947) (lf 6241361947)) (node (lf 12953526453) (lf 120955406614536) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 1062970465587003462) (lf 53332690051153) (lf 53332690051153)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3293533) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 16577003528) (lf 6644080675) (lf 6644080675)) (node (lf 125358554317000) (lf 1062927584633339918) (lf 125358554317000) (lf 125358554317000)) (lf 69826438324327)) (node (node (lf 96216999387271) (lf 131951865495580) (lf 96216999387271) (lf 96216999387271)) (node (lf 15772115119) (lf 12013830180) (lf 15772115119) (lf 15772115119)) (node (lf 1531287650685304852) (lf 8707601877799440515098) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16443416757)) (node (node (lf 10671546503) (lf 9297933718055750565916) (lf 10671546503) (lf 10671546503)) (node (lf 106114751733905) (lf 8781289765007005958152) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725987057755) (lf 990882084149575716) (lf 68725987057755) (lf 68725987057755)) (lf 9445881521099734106334)) (node (node (lf 8117288054694580748428) (lf 7084333445201925619756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16845856923) (lf 81373256269844) (lf 16845856923) (lf 16845856923)) (node (lf 141302345490593) (lf 1071977664975962192) (lf 141302345490593) (lf 141302345490593)) (lf 3326235))) (node (node (node (lf 1220741) (lf 3506535) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 2023564) (lf 125906229469349) (lf 125906229469349)) (node (lf 647179) (lf 693635711173345300) (lf 647179) (lf 647179)) (lf 8855513644349823500462)) (node (node (lf 97317584773261) (lf 864786795630952494) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906218125) (lf 1062946277069520944) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 1071941381092147226) (lf 1761367) (lf 1761367)) (lf 17249018101)) (node (node (lf 10805780629) (lf 1135039057962696732) (lf 10805780629) (lf 10805780629)) (node (lf 64325255864357) (lf 6493974564656153624584) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218653) (lf 122056797306916) (lf 139103322218653) (lf 139103322218653)) (lf 14167680482238421270592)) (node (node (lf 88521357615255) (lf 9298167914032467279916) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658630516849915559964) (lf 11007000612) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1603345245797105700) (lf 140752253354076) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3326245))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 792714901700608020) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 792714902975676436) (lf 14832738445) (lf 14832738445)) (lf 1007667)) (node (node (lf 1220629) (lf 131955623592020) (lf 1220629) (lf 1220629)) (node (lf 11879702671) (lf 130853897093200) (lf 11879702671) (lf 11879702671)) (node (lf 16711950549) (lf 8707655924293503942688) (lf 16711950549) (lf 16711950549)) (lf 16846119099)) (node (node (lf 102815008792731) (lf 1080969474288910366) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 96766150443016) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 1071953475720052784) (lf 69825364418591) (lf 69825364418591)) (lf 9482770506747171569856)) (node (node (lf 8191210140627843104918) (lf 8265006138411358617658) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 130851279847504) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 3178813)))) (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 106113677893777) (lf 806222407751811080) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 8707583856803861233678) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441399468076)) (node (node (lf 774704907479523460) (lf 131951864545291) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716168319113) (lf 87966299349024) (lf 101716168319113) (lf 101716168319113)) (node (lf 184723389923400) (lf 8781641052375011262484) (lf 184723389923400) (lf 184723389923400)) (lf 8121131093)) (node (node (lf 7822230218758660702340) (lf 7895918118056491204636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381430828) (lf 999876092217769992) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8255135771) (lf 8781650066171335786528) (lf 8255135771) (lf 8255135771)) (lf 2089087)) (node (node (lf 6241361941) (lf 9298113868637915480104) (lf 6241361941) (lf 6241361941)) (node (lf 12953526441) (lf 8707863076682223829000) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 1062971565098647622) (lf 53332689952801) (lf 53332689952801)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 98417297686564) (lf 1368227) (lf 1368227)) (node (lf 125358554316932) (lf 999877188910710798) (lf 125358554316932) (lf 125358554316932)) (lf 13503584176538449985582)) (node (node (lf 927828394321764486) (lf 783713206245113886) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128655344107682) (lf 1071955128611618852) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832804051) (lf 8117360110635189665818) (lf 14832804051) (lf 14832804051)) (lf 974951)) (node (node (lf 1253401) (lf 8264952078723155656732) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 666607517010395144) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332555767837) (lf 1071946878650204196) (lf 53332555767837) (lf 53332555767837)) (lf 9408965512754617893054)) (node (node (lf 990879889489035404) (lf 8264952087519248678956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362559517) (lf 792718206208180250) (lf 4362559517) (lf 4362559517)) (node (lf 17248821409) (lf 1071978764487606352) (lf 17248821409) (lf 17248821409)) (lf 3244321))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 140749501988992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12175328519692063621130) (lf 84672327663636) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 141303419363565)) (node (node (lf 792721505079378060) (lf 900818891184865332) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 130303739076749) (lf 1466438) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038103) (lf 122056126218266) (lf 14967038103) (lf 14967038103)) (lf 8389615723)) (node (node (lf 10805780617) (lf 1080956280149180446) (lf 10805780617) (lf 10805780617)) (node (lf 828761849185206420) (lf 87970057289736) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9298167940976811344028) (lf 140748495257636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304359002305)) (node (node (lf 88521357582479) (lf 7084387492795500675124) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900732827557789724) (lf 11812306992) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16443613413) (lf 130857722298476) (lf 16443613413) (lf 16443613413)) (lf 3178801))) (node (node (node (lf 9740205152083657170948) (lf 3408249) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503581351) (lf 81369229582356) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 81369229738004) (lf 6376005711) (lf 6376005711)) (lf 2056437)) (node (node (lf 46731190542357) (lf 131956428898400) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458762415) (lf 14764703795) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711950537) (lf 10737991712) (lf 16711950537) (lf 16711950537)) (lf 70926889492573)) (node (node (lf 102815008776339) (lf 8264916056523206393896) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 990866690986786824) (lf 2023615) (lf 2023615)) (node (lf 140202833862863) (lf 8707863098672456384560) (lf 140202833862863) (lf 140202833862863)) (lf 3162371)) (node (node (lf 1318945) (lf 9298122889031309770816) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1153043559793819742) (lf 17114325179) (lf 17114325179)) (lf 8255299691) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 123708011454609) (lf 98415418064904) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194036617376) (lf 90169483231246) (lf 869299194036617376) (lf 869299194036617376)) (lf 139104127590573)) (node (node (lf 918828892453707908) (lf 138554572243011) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792726454291169416) (lf 12013797408) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 130851816718356) (lf 6107619411) (lf 6107619411)) (lf 16980582645)) (node (node (lf 2080563219) (lf 7084306414808068325404) (lf 2080563219) (lf 2080563219)) (node (lf 97318524493969) (lf 5903597689503081414664) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832853147) (lf 8781713116566119088160) (lf 14832853147) (lf 14832853147)) (lf 115457138711701987074490430)) (node (node (lf 86322065875085) (lf 9298167911833444024360) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622825) (lf 140746616209416) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 15972810822) (lf 70925010313249) (lf 70925010313249)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 9395896371) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 120955809267726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203907735759)) (node (node (lf 79724190736521) (lf 1134993977180651550) (lf 79724190736521) (lf 79724190736521)) (node (lf 59926672416805) (lf 98418102501424) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 10335338522) (lf 16443482325) (lf 16443482325)) (lf 2023655)) (node (node (lf 31338296188937) (lf 8264979100320919928860) (lf 31338296188937) (lf 31338296188937)) (node (lf 417811) (lf 8707529810309797806088) (lf 417811) (lf 417811)) (node (lf 12839366271999406669852) (lf 11006509092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841345)) (node (node (lf 18144022421519) (lf 7084387488397454164012) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389091381) (lf 10335911962) (lf 8389091381) (lf 8389091381)) (node (lf 6913024035) (lf 17180917840) (lf 6913024035) (lf 6913024035)) (lf 3391779))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855876) (lf 98415820800014) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794255) (lf 6493992585651732906004) (lf 1794255) (lf 1794255)) (lf 140753663541484)) (node (node (lf 1812111379) (lf 1135009370343440442) (lf 1812111379) (lf 1812111379)) (node (lf 34637904994319) (lf 130853897093190) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150809) (lf 738678305187987488) (lf 14430150809) (lf 14430150809)) (lf 17114833147)) (node (node (lf 1269787) (lf 8264916051025648255006) (lf 1269787) (lf 1269787)) (node (lf 1098977826827436180) (lf 8117306057544056471560) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 999895880608301104) (lf 1826911) (lf 1826911)) (lf 141304358904001)) (node (node (lf 122608365609119) (lf 8265006135112823734324) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 1146950) (lf 4228341807) (lf 4228341807)) (lf 1099008066820260004) (lf 3326257))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 990890334245060628) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1062930883168223252) (lf 7449731143) (lf 7449731143)) (lf 2056439)) (node (node (lf 83417800140907063963435012) (lf 131956831551590) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226767) (lf 14899634270) (lf 12819226767) (lf 12819226767)) (node (lf 1008923978503880856) (lf 990879885126402080) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224768237)) (node (node (lf 981886983818403986) (lf 7084360464600666636328) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 1071931485487415304) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 120952453726278) (lf 140202699579551) (lf 140202699579551)) (lf 3383707)) (node (node (lf 53328528793625) (lf 1135039060378615872) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 6051198666989325418510) (lf 1581121) (lf 1581121)) (lf 16846266603) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 990890333439754248) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027619828400288) (lf 78070694854670) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 9298240007368015970476)) (node (node (lf 9961593105863866925062) (lf 711654512695427100) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550791341) (lf 98417297195044) (lf 12550791341) (lf 12550791341)) (node (lf 14430134419) (lf 738675005982015514) (lf 14430134419) (lf 14430134419)) (lf 16980549845)) (node (node (lf 10268893319) (lf 9297915703657241051164) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 8117206978352254140424) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569883) (lf 96768029491236) (lf 14698569883) (lf 14698569883)) (lf 141304358887615)) (node (node (lf 121506840682645) (lf 1117024660258488360) (lf 121506840682645) (lf 121506840682645)) (node (lf 11585104751532957909018) (lf 78074721386510) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490653) (lf 1153052355081388102) (lf 141302345490653) (lf 141302345490653)) (lf 3162395))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 122057804316766) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 180325276262408) (lf 130851414065166) (lf 180325276262408) (lf 180325276262408)) (lf 140203773452463)) (node (node (lf 97316511015049) (lf 810742500590780460) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686285) (lf 11812134960) (lf 11879686285) (lf 11879686285)) (node (lf 16443482325) (lf 990876586591518746) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259515448)) (node (node (lf 88520954929289) (lf 9298023790048298139676) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 693629114103578632) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 8191345250811324891172) (lf 139103053766869) (lf 139103053766869)) (lf 70926889590881)) (node (node (lf 52228882915343) (lf 9298023798844391161900) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362510365) (lf 10738565152) (lf 4362510365) (lf 4362510365)) (node (lf 1053968771944571042) (lf 122060555403356) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (node (lf 6912598055) (lf 16577052686) (lf 6912598055) (lf 6912598055)) (node (lf 1810637) (lf 8191093040436098662420) (lf 1810637) (lf 1810637)) (lf 140753663541424)) (node (node (lf 14161191059) (lf 1135012668878323776) (lf 14161191059) (lf 14161191059)) (node (lf 11142328850567662002214) (lf 122057803939920) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711868617) (lf 792721500716531744) (lf 16711868617) (lf 16711868617)) (lf 17114816747)) (node (node (lf 85232590957989897477251082) (lf 7084360459103108497438) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515687) (lf 8781388844198808289288) (lf 1515687) (lf 1515687)) (node (lf 69825498701903) (lf 990888681219424304) (lf 69825498701903) (lf 69825498701903)) (lf 141304224686273)) (node (node (lf 122606218043535) (lf 9298167918430513791028) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 120955675050064) (lf 8523341871) (lf 8523341871)) (lf 135255904018658) (lf 3473719))) (node (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 806234503587856410) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731087) (lf 999880487445594132) (lf 7449731087) (lf 7449731087)) (lf 2056403)) (node (node (lf 83418980840616371454885892) (lf 6198808653873847435288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458745999) (lf 15973376110) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117015867118911640) (lf 1071944679627030560) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224719069)) (node (node (lf 2214830107) (lf 8265006128515753967656) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 9127460872) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 130849266335814) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260681)) (node (node (lf 10625756967207516225564) (lf 1117024664016584800) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362543137) (lf 81373390077966) (lf 4362543137) (lf 4362543137)) (lf 1958123) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 106113677910161) (lf 1144052859924365436) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691323553) (lf 720654010402734094) (lf 106115691323553) (lf 106115691323553)) (lf 1639370194860933164)) (node (node (lf 112711552868493) (lf 123154966773771) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919941079177) (lf 16577151002) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412361) (lf 8191345242015231868948) (lf 53331750412361) (lf 53331750412361)) (lf 9224480056518695862450)) (node (node (lf 6641530511650192507012) (lf 6346391615862070296604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 693631317556019208) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869851) (lf 8781641058972081029152) (lf 6241869851) (lf 6241869851)) (lf 1153060609606910172)) (node (node (lf 2214830101) (lf 9298059825442386935848) (lf 2214830101) (lf 2214830101)) (node (lf 12416622761) (lf 8707854069482969071624) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 1071977664975962182) (lf 70925010329693) (lf 70925010329693)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 10699552943005363372067) (lf 1062947927477813256) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 116561924391044) (lf 1071934784022298638) (lf 116561924391044) (lf 116561924391044)) (lf 61030076833839)) (node (node (lf 96217938927759) (lf 1134992877669023772) (lf 96217938927759) (lf 96217938927759)) (node (lf 102266259734690) (lf 11006828580) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832804051) (lf 8781388854094412939290) (lf 14832804051) (lf 14832804051)) (lf 9298276040562678857908)) (node (node (lf 14429708439) (lf 7084333436405832597532) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607889) (lf 9445372551661757775880) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332555816989) (lf 999889283538534436) (lf 53332555816989) (lf 53332555816989)) (lf 9445881521099734106302)) (node (node (lf 990879889489084564) (lf 8264925065921484406828) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126004372998078618) (lf 81373256351764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821469) (lf 1153042459476590672) (lf 17248821469) (lf 17248821469)) (lf 3440927))) (node (node (node (lf 1351813) (lf 3539303) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 129754385711212) (lf 125906229502117) (lf 125906229502117)) (node (lf 876611) (lf 693635711844433940) (lf 876611) (lf 876611)) (lf 9372026984762365821102)) (node (node (lf 97317584773257) (lf 1135002773273673774) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318390243469) (lf 12013142086) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 1153006175592775706) (lf 52232641470535) (lf 52232641470535)) (lf 17249018041)) (node (node (lf 10268876937) (lf 1144046257217454108) (lf 10268876937) (lf 10268876937)) (node (lf 3557072917) (lf 720650711867850760) (lf 3557072917) (lf 3557072917)) (node (lf 139103053717661) (lf 8707863092075386617892) (lf 139103053717661) (lf 139103053717661)) (lf 14167680481138641207360)) (node (node (lf 88521357615247) (lf 1135039059036438572) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900736126495391788) (lf 96766419058736) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15906676963) (lf 8781713149551467921500) (lf 15906676963) (lf 15906676963)) (lf 3375401))) (node (node (node (lf 9740205143286557491204) (lf 3506547) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 81368558493716) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 792714903646765076) (lf 15906480269) (lf 15906480269)) (lf 811091)) (node (node (lf 15944596496403) (lf 1135023663994601556) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040468655) (lf 135805658841168) (lf 16040468655) (lf 16040468655)) (node (lf 15101239449) (lf 87966299504672) (lf 15101239449) (lf 15101239449)) (lf 9372081034554964132026)) (node (node (lf 120407194837147) (lf 9298023791147809767454) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 8707655911099364409352) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 120958090969136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9482770506746634698944)) (node (node (lf 8191210140627843104910) (lf 9298023806540972556346) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 140746884644944) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 3195197)))) (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 123705863938193) (lf 806225706286743560) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695665) (lf 738668408912248846) (lf 141300197695665) (lf 141300197695665)) (lf 139104127639781)) (node (node (lf 918820095555379332) (lf 1134992876326379548) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716705222793) (lf 87968916832288) (lf 101716705222793) (lf 101716705222793)) (node (lf 184724396580942) (lf 122055723565076) (lf 184724396580942) (lf 184724396580942)) (lf 8121131061)) (node (node (lf 7822230220957683957892) (lf 8264852999531353325596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369129474381430824) (lf 9396355080) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967087323) (lf 9445732852826087604256) (lf 14967087323) (lf 14967087323)) (lf 70927023726687)) (node (node (lf 88521223397525) (lf 1080981569588084776) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526425) (lf 9445732839631948070920) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 1071978764487606342) (lf 70925010329633) (lf 70925010329633)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 98418102992944) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 9530114062) (lf 56630687899719) (lf 56630687899719)) (lf 13503584176538181550126)) (node (node (lf 927837190414786694) (lf 810734804009386014) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128655344124066) (lf 96761721282608) (lf 128655344124066) (lf 128655344124066)) (node (lf 121510330785941) (lf 96767358402586) (lf 121510330785941) (lf 121510330785941)) (lf 974935)) (node (node (lf 13745439023113) (lf 1080962877084827676) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 8117233999950018412552) (lf 434227) (lf 434227)) (node (lf 68725987057693) (lf 1153011673150832676) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 1302559) (lf 8412526040109193527340) (lf 1302559) (lf 1302559)) (node (lf 8389140539) (lf 84671791153178) (lf 8389140539) (lf 8389140539)) (node (lf 1153045214564941984) (lf 1153043558988234832) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277089))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 806234502782550030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695949) (lf 8781343814799604269076) (lf 1695949) (lf 1695949)) (lf 132507192107185)) (node (node (lf 792721505079378056) (lf 131953476108340) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1062946280693858444) (lf 2023494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553951382) (lf 129752707727386) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8523833435)) (node (node (lf 12416458905) (lf 6420241643651337650206) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296319140) (lf 8781370829800298774536) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811278492) (lf 8781713118765142343716) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358969585)) (node (node (lf 122606352326807) (lf 8264979113515059462196) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126092673052) (lf 9395896390) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 134706081079461) (lf 3211569))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503515783) (lf 98416223453204) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 990873288056553492) (lf 7449747535) (lf 7449747535)) (lf 2007267)) (node (node (lf 46732801155093) (lf 1135030261064368224) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221903) (lf 14765416540) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101141145) (lf 1062937480237989920) (lf 15101141145) (lf 15101141145)) (lf 8658067565)) (node (node (lf 120409073901723) (lf 1080958479843557416) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 999873890375745544) (lf 1368215) (lf 1368215)) (node (lf 122610245099679) (lf 129754184122416) (lf 122610245099679) (lf 122610245099679)) (lf 3195139)) (node (node (lf 18144022470681) (lf 1080987068756918336) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 15838838892) (lf 12819226783) (lf 12819226783)) (lf 13355992209000642732130) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 135798813409288) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620231119024) (lf 792711605111881742) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9298240007368016167116)) (node (node (lf 1171471) (lf 702645114417414168) (lf 1171471) (lf 1171471)) (node (lf 828759099802173576) (lf 10738393120) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430150867) (lf 720660607472500762) (lf 14430150867) (lf 14430150867)) (lf 16712114405)) (node (node (lf 5838725143) (lf 7822176177757792567324) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783057) (lf 6493893499862860808200) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967070931) (lf 792723699068698660) (lf 14967070931) (lf 14967070931)) (lf 141304358985967)) (node (node (lf 121506572230805) (lf 9371954888128416448552) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622809) (lf 8781713103371979554824) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 17180917830) (lf 70925010214945) (lf 70925010214945)) (lf 3293461))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 12013633616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821735768159698950) (lf 122055320911886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203907735727)) (node (node (lf 88520417992845) (lf 864783497096069160) (lf 88520417992845) (lf 88520417992845)) (node (lf 7315267629) (lf 135801497845808) (lf 7315267629) (lf 7315267629)) (node (lf 14832803989) (lf 1062934181703106586) (lf 14832803989) (lf 14832803989)) (lf 2023639)) (node (node (lf 10330428900450345598996) (lf 1080966175619760156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482931) (lf 8781316786604770230280) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861148) (lf 1062939679261327396) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808609)) (node (node (lf 34636831121423) (lf 9297996777246626889772) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389091373) (lf 87970326036512) (lf 8389091373) (lf 8389091373)) (node (lf 15504023779) (lf 1071986461069115472) (lf 15504023779) (lf 15504023779)) (lf 3457315))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 135799216144398) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 738671707447132180) (lf 1925327) (lf 1925327)) (lf 1153054011731837104)) (node (node (lf 1812127763) (lf 1008911879311720512) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060943) (lf 135805658841158) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101255881) (lf 8117306070738196004896) (lf 15101255881) (lf 15101255881)) (lf 16980599019)) (node (node (lf 50031738740763) (lf 8486276979910565527582) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123072213014) (lf 8191093033839028895752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001999) (lf 11811733552) (lf 53332690001999) (lf 53332690001999)) (lf 141304358772929)) (node (node (lf 122606218076311) (lf 9298023803242437673012) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 129751768203334) (lf 4228341791) (lf 4228341791)) (lf 1892455) (lf 3424565))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 12013699092) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181903) (lf 1071938082557181972) (lf 5302181903) (lf 5302181903)) (lf 2023651)) (node (node (lf 83418980732527781374738436) (lf 136355549151352) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 16577708126) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867253227672) (lf 999887084515360800) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224768221)) (node (node (lf 981886983952621714) (lf 1080962877890134056) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639465) (lf 1152996279988043784) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 122052099571782) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178761)) (node (node (lf 53330676293657) (lf 1144046259633373248) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592305) (lf 666610814874189838) (lf 4362592305) (lf 4362592305)) (lf 1941739) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 9127223304) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 581699) (lf 990869989521670158) (lf 581699) (lf 581699)) (lf 9298226494919463764140)) (node (node (lf 9961593105864873598986) (lf 810733704497758236) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15772016813) (lf 135800692539428) (lf 15772016813) (lf 15772016813)) (node (lf 981902380739747986) (lf 738675006653104154) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549813)) (node (node (lf 14429659287) (lf 9371702679952213475356) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833321) (lf 8190993954647226564616) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846119067) (lf 8707655926492527198244) (lf 16846119067) (lf 16846119067)) (lf 141304358756543)) (node (node (lf 121506840682637) (lf 1135039058768003112) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325083) (lf 78074721468430) (lf 12819325083) (lf 12819325083)) (node (lf 123710025212065) (lf 999920069864292432) (lf 123710025212065) (lf 123710025212065)) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044227608580) (lf 1146931) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646729) (lf 140747018862606) (lf 1646729) (lf 1646729)) (lf 140203773255855)) (node (node (lf 97317584773263) (lf 837764098355052588) (lf 97317584773263) (lf 97317584773263)) (node (lf 15906250925) (lf 16577331248) (lf 15906250925) (lf 15906250925)) (node (lf 14832803989) (lf 999883785980477466) (lf 14832803989) (lf 14832803989)) (lf 13872528070710259515448)) (node (node (lf 10805780631) (lf 1080987066340999196) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 693629114774667272) (lf 1482805) (lf 1482805)) (node (lf 121510733455517) (lf 120957285662756) (lf 121510733455517) (lf 121510733455517)) (lf 70926889590849)) (node (node (lf 52228882882575) (lf 1080981569856520236) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389140533) (lf 90169349292068) (lf 8389140533) (lf 8389140533)) (node (lf 1876069) (lf 9445732885811436437596) (lf 1876069) (lf 1876069)) (lf 3227941))) (node (node (node (lf 747680011046158471) (lf 3342703) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11342766243) (lf 1062947927880466446) (lf 11342766243) (lf 11342766243)) (node (lf 1941709) (lf 90169885884436) (lf 1941709) (lf 1941709)) (lf 140753663525040)) (node (node (lf 10403111059) (lf 1144019868133081152) (lf 10403111059) (lf 10403111059)) (node (lf 11142328850567594819598) (lf 135804584968272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430052505) (lf 8117360113933724549152) (lf 14430052505) (lf 14430052505)) (lf 17114816731)) (node (node (lf 85232590957988797898440714) (lf 1080962877219045406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515671) (lf 792708306576998408) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 999895880608383024) (lf 69825498701855) (lf 69825498701855)) (lf 141303956250849)) (node (node (lf 122608365592719) (lf 9371954894725486215220) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 122055186694224) (lf 8523341855) (lf 8523341855)) (lf 1108016365720846502) (lf 3522871))) (node (node (node (lf 122891) (lf 3441023) (lf 122891) (lf 122891)) (node (lf 31338833158153) (lf 98416626024474) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845519) (lf 9932767252) (lf 16040845519) (lf 16040845519)) (lf 2056371)) (node (node (lf 83418980840616371656237060) (lf 7084261376612771282968) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715618958) (lf 16577839214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 1153009474127659040) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 51129505521691) (lf 1080969474959999016) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825541145) (lf 1062924286098538504) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 140746078945350) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293449)) (node (node (lf 10625756967207516225560) (lf 1135039062526099552) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362477601) (lf 6051225688587089690638) (lf 4362477601) (lf 4362477601)) (lf 1925347) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 123705863954577) (lf 98415687041032) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744817) (lf 720654011073822734) (lf 141300197744817) (lf 141300197744817)) (lf 1639378441399517228)) (node (node (lf 95118293049477) (lf 16107307019) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121824393) (lf 1062947928685772826) (lf 97318121824393) (lf 97318121824393)) (node (lf 1513262256791076936) (lf 120956211920916) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2007157)) (node (node (lf 7822122132367603810436) (lf 6420178592157042720796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 76974941323272) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 9445723845626832846880) (lf 6376087579) (lf 6376087579)) (lf 1139548161054703836)) (node (node (lf 51129505521685) (lf 8265096200508301541416) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 8781641045777941495816) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 1153042459476590662) (lf 53332690051105) (lf 53332690051105)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 1112518859460280328) (lf 1351843) (lf 1351843)) (node (lf 125358017413252) (lf 1152999578522927118) (lf 125358017413252) (lf 125358017413252)) (lf 69826438291503)) (node (node (lf 113810124972175) (lf 756691608480841758) (lf 113810124972175) (lf 113810124972175)) (node (lf 128654538801314) (lf 16577232932) (lf 128654538801314) (lf 128654538801314)) (node (lf 1745107) (lf 792718201510559770) (lf 1745107) (lf 1745107)) (lf 991351)) (node (node (lf 14429642887) (lf 1080959578549895196) (lf 14429642887) (lf 14429642887)) (node (lf 7084346957107568115856) (lf 5682263782215928414216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 68725718605909) (lf 11006427172) (lf 68725718605909) (lf 68725718605909)) (lf 9445881521099733975230)) (node (node (lf 990879889489084556) (lf 6862999537914772619308) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362559541) (lf 9933258772) (lf 4362559541) (lf 4362559541)) (node (lf 15101304993) (lf 14898937936) (lf 15101304993) (lf 15101304993)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 130853897338990) (lf 125905692565637) (lf 125905692565637)) (node (lf 876635) (lf 8117261028144852451348) (lf 876635) (lf 876635)) (lf 9372026984762097385646)) (node (node (lf 720655664502898824) (lf 837768496401563700) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 130304007577765) (lf 16576544838) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856248672278) (lf 120956614574106) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058410315284664)) (node (node (lf 12416393365) (lf 9372062967922403770396) (lf 12416393365) (lf 12416393365)) (node (lf 93091568007182266614972436) (lf 720650712538939400) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9298167940976811344076) (lf 129753378816036) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304359002353)) (node (node (lf 105014166282395) (lf 1144046258291195948) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900736126495391772) (lf 96766419140656) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 130307497681061) (lf 129757271130206) (lf 130307497681061) (lf 130307497681061)) (lf 3359023))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503515811) (lf 81371846983700) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 8117360107336654782484) (lf 1695823) (lf 1695823)) (lf 111830139851395718072385586)) (node (node (lf 46730922074131) (lf 1008923973939626070) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403519221927) (lf 140749501890640) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711852233) (lf 990879885126320160) (lf 16711852233) (lf 16711852233)) (lf 2072701)) (node (node (lf 102814874558611) (lf 6641602578033813061672) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564839) (lf 8781442887394336833544) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 8707854091473201627184) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9482770504547611443392)) (node (node (lf 8191210140627843072142) (lf 9298167921729048674362) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 14765097052) (lf 12819325103) (lf 12819325103)) (lf 7315742819) (lf 3277117)))) (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 806229004821676040) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 738668409583337486) (lf 141300197695649) (lf 141300197695649)) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 1008905279020367883) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6789194545579406164104) (lf 135800424103968) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184724396580936) (lf 8707863083279293595668) (lf 184724396580936) (lf 184724396580936)) (lf 8389566549)) (node (node (lf 7822230220957885309060) (lf 1080950782456741916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369129474381414440) (lf 5460875831733246869512) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853203) (lf 129753110380576) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634747966)) (node (node (lf 88521223397517) (lf 9298122875837170237480) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 129751499767816) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 1153043558988234822) (lf 70925010313297) (lf 70925010313297)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 12013633606) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 1071934784022380558) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 140203907735787)) (node (node (lf 927837191354318991) (lf 837756401773658142) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1417261) (lf 96765009772592) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 84667764621338) (lf 14295916693) (lf 14295916693)) (lf 2040055)) (node (node (lf 18143619768329) (lf 9297969746852769595420) (lf 18143619768329) (lf 18143619768329)) (node (lf 483379) (lf 8191020976244990836744) (lf 483379) (lf 483379)) (node (lf 68725718556701) (lf 990882084149657636) (lf 68725718556701) (lf 68725718556701)) (lf 70927023841401)) (node (node (lf 18144022454287) (lf 1080962878158569516) (lf 18144022454287) (lf 18144022454287)) (node (lf 3959857197) (lf 84671791235098) (lf 3959857197) (lf 3959857197)) (node (lf 6913040483) (lf 15838576720) (lf 6913040483) (lf 6913040483)) (lf 3293473))) (node (node (node (lf 2617368583) (lf 3260781) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 806241099852414990) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794253) (lf 720657309608706068) (lf 1794253) (lf 1794253)) (lf 141303419363505)) (node (node (lf 792721505079361672) (lf 1135006071808557108) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1433647) (lf 129754385449030) (lf 1433647) (lf 1433647)) (node (lf 14430150857) (lf 130852219371546) (lf 14430150857) (lf 14430150857)) (lf 8523833403)) (node (node (lf 12416393353) (lf 6641602572536254922782) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319124) (lf 6493992579054663139336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298154428528259072156) (lf 96762392526896) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358969569)) (node (node (lf 105014166282383) (lf 9297996781644673400884) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 120955675050054) (lf 4362592287) (lf 4362592287)) (lf 15906676901) (lf 3244337))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 81371847065620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 999880487445512212) (lf 5436465167) (lf 5436465167)) (lf 2007251)) (node (node (lf 46731190509573) (lf 131956697333860) (lf 46731190509573) (lf 46731190509573)) (node (lf 11745419407) (lf 16577691740) (lf 11745419407) (lf 11745419407)) (node (lf 16711753881) (lf 1071944679626948640) (lf 16711753881) (lf 16711753881)) (lf 8658067549)) (node (node (lf 981871590655615122) (lf 9297933724652820332584) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023575) (lf 9127378952) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 130853695766576) (lf 140202699612319) (lf 140202699612319)) (lf 3227907)) (node (node (lf 53328528793629) (lf 9298167925027583557696) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 15973056622) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 74774777298952) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620231119008) (lf 8117360104038119899150) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 9298240007368016167084)) (node (node (lf 9961448981879698046982) (lf 774702708455473176) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 828759099802157192) (lf 16577200160) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14698586323) (lf 720660608143589402) (lf 14698586323) (lf 14698586323)) (lf 16712114357)) (node (node (lf 10268893331) (lf 8264898035527627112476) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 639585918575034376) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846151899) (lf 792723699739787300) (lf 16846151899) (lf 16846151899)) (lf 141304358985951)) (node (node (lf 121506572230797) (lf 1080990365681238056) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 738668413609869326) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 1071986461069115462) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 9396215888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9445732842930482954254) (lf 1646665) (lf 1646665)) (lf 132507191861423)) (node (node (lf 97316511015053) (lf 131952670801960) (lf 97316511015053) (lf 97316511015053)) (node (lf 7315234853) (lf 11811577904) (lf 7315234853) (lf 7315234853)) (node (lf 2007253) (lf 1071941381092065306) (lf 2007253) (lf 2007253)) (lf 2039929)) (node (node (lf 10330428896601853558792) (lf 8265006121918684200988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1532083) (lf 9445399573259522048008) (lf 1532083) (lf 1532083)) (node (lf 12839492372788973043740) (lf 1071946878650286116) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808577)) (node (node (lf 52229017165839) (lf 8265006130714777223212) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389091357) (lf 87970326118432) (lf 8389091357) (lf 8389091357)) (node (lf 15369789603) (lf 1153051255569743952) (lf 15369789603) (lf 15369789603)) (lf 3522851))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 6912548903) (lf 990890333842407438) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 738671708118220820) (lf 1925339) (lf 1925339)) (lf 132507124990128)) (node (node (lf 10134659219) (lf 1035933477075992640) (lf 10134659219) (lf 10134659219)) (node (lf 61026049777679) (lf 140749501890630) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950551) (lf 90170691190816) (lf 16711950551) (lf 16711950551)) (lf 16980599003)) (node (node (lf 85231410240267290920763402) (lf 1080958479172468766) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 90169080578056) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 1062946276331012144) (lf 69825498701911) (lf 69825498701911)) (lf 141304224751857)) (node (node (lf 122606218076303) (lf 9371810779537410097204) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 130851279847494) (lf 8523341883) (lf 8523341883)) (lf 61029808365639) (lf 3359031))) (node (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786663433) (lf 16577101844) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1153002877057810452) (lf 7449862223) (lf 7449862223)) (lf 2023635)) (node (node (lf 83418980840616371656237074) (lf 138554572406908) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16040452239) (lf 15839158380) (lf 16040452239) (lf 16040452239)) (node (lf 1117010369560772760) (lf 10738073632) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139105067180253)) (node (node (lf 1286173) (lf 7084387486198430908456) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 990866690986868744) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 655430) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211529)) (node (node (lf 10625612834976808796184) (lf 1144046260975550548) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592289) (lf 666610815545278478) (lf 4362592289) (lf 4362592289)) (lf 16040943843) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 12013600776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15369674953) (lf 999877188910628878) (lf 15369674953) (lf 15369674953)) (lf 9298240007367613317292)) (node (node (lf 81605370723245044522893318) (lf 864776900026302492) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12550774947) (lf 990882084149420068) (lf 12550774947) (lf 12550774947)) (node (lf 1744981) (lf 8117306067439661121562) (lf 1744981) (lf 1744981)) (lf 16443547861)) (node (node (lf 10671546515) (lf 6641602571436743295004) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766673) (lf 78074452492296) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675162) (lf 8781442902787499622436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204578824415)) (node (node (lf 121506572181645) (lf 1144046258022760488) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845889723) (lf 9530605582) (lf 16845889723) (lf 16845889723)) (node (lf 17248821471) (lf 14764703824) (lf 17248821471) (lf 17248821471)) (lf 3244315))) (node (node (node (lf 1155205) (lf 3424615) (lf 1155205) (lf 1155205)) (node (lf 99517413531813) (lf 1466508) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 6051225691885624573972) (lf 745551) (lf 745551)) (lf 9372026984762366017742)) (node (node (lf 88520417976457) (lf 864785696119324716) (lf 88520417976457) (lf 88520417976457)) (node (lf 11611185293) (lf 1062946276330856496) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206549) (lf 10335420442) (lf 134705007206549) (lf 134705007206549)) (lf 1693419988264583224)) (node (node (lf 10268893321) (lf 9298167905236374257692) (lf 10268893321) (lf 10268893321)) (node (lf 3825639445) (lf 84671522357256) (lf 3825639445) (lf 3825639445)) (node (lf 139103053766813) (lf 8707854084876131860516) (lf 139103053766813) (lf 139103053766813)) (lf 70926889394241)) (node (node (lf 86441664369572614550798358) (lf 1080987067414741036) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389140525) (lf 90169349373988) (lf 8389140525) (lf 8389140525)) (node (lf 64328745918501) (lf 129757136912476) (lf 64328745918501) (lf 64328745918501)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 11745435815) (lf 806229005626982420) (lf 11745435815) (lf 11745435815)) (node (lf 1679501) (lf 8707601874500905631764) (lf 1679501) (lf 1679501)) (lf 974965)) (node (node (lf 14161240211) (lf 1008916277358231624) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1466448) (lf 11879702695) (lf 11879702695)) (node (lf 16711868569) (lf 8191147090228696973344) (lf 16711868569) (lf 16711868569)) (lf 17114816699)) (node (node (lf 85232590957989897410068490) (lf 7084387480700872769566) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023609) (lf 8117360100739585015816) (lf 2023609) (lf 2023609)) (node (lf 52232909938719) (lf 11811815472) (lf 52232909938719) (lf 52232909938719)) (lf 141303419248833)) (node (node (lf 7010483411371519295630) (lf 1135039059573309492) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 1146960) (lf 12953575611) (lf 12953575611)) (lf 135255434215590) (lf 3227961))) (node (node (node (lf 221195) (lf 3211649) (lf 221195) (lf 221195)) (node (lf 31339370061833) (lf 98416626106394) (lf 31339370061833) (lf 31339370061833)) (node (lf 14966972559) (lf 1062930883168305172) (lf 14966972559) (lf 14966972559)) (lf 1859795)) (node (node (lf 99516339626131) (lf 1080956279746527256) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 1071986465699643500) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 8191345248612301635616) (lf 6376104027) (lf 6376104027)) (lf 139104664527069)) (node (node (lf 1946378261) (lf 9298023796645367906344) (lf 1946378261) (lf 1946378261)) (node (lf 8120639513) (lf 1071931485487497224) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 999920069864292422) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326217)) (node (node (lf 10625756967207516209176) (lf 1144046261780856928) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8657575985) (lf 693632412638461966) (lf 8657575985) (lf 8657575985)) (lf 2056427) (lf 3178833))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 106113677893785) (lf 135799082385416) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 87970459942926) (lf 141300197744801) (lf 141300197744801)) (lf 13429788191944845590572)) (node (node (lf 112711552966797) (lf 138548129792067) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121808009) (lf 87965628260384) (lf 97318121808009) (lf 97318121808009)) (node (lf 1513262256791076936) (lf 8707854076080038838292) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8121131109)) (node (node (lf 7822230220957885309074) (lf 7084261378811794538524) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369121227842879528) (lf 76974941405192) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107586587) (lf 122056528871456) (lf 6107586587) (lf 6107586587)) (lf 1153060609204256988)) (node (node (lf 6241394717) (lf 1080980470076440616) (lf 6241394717) (lf 6241394717)) (node (lf 16711622837) (lf 122054918258696) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 14898937926) (lf 70925010329681) (lf 70925010329681)) (lf 3293455))) (node (node (node (lf 89070240841860) (lf 3277151) (lf 89070240841860) (lf 89070240841860)) (node (lf 15235063971) (lf 1071955126732570632) (lf 15235063971) (lf 15235063971)) (node (lf 125358554284164) (lf 990869989521752078) (lf 125358554284164) (lf 125358554284164)) (lf 13503584176538450182222)) (node (node (lf 783713206245908614) (lf 774706006990356510) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344124076) (lf 1062947929356861476) (lf 128655344124076) (lf 128655344124076)) (node (lf 14295916693) (lf 792718202181648410) (lf 14295916693) (lf 14295916693)) (lf 1040503)) (node (node (lf 7895918115861830975622) (lf 7084360458003596869660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320616) (lf 6493920521460625080328) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725987057749) (lf 1062939679261245476) (lf 68725987057749) (lf 68725987057749)) (lf 9445881518900173848766)) (node (node (lf 990878240020267148) (lf 7084360466799689891884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362559533) (lf 720660612170121242) (lf 4362559533) (lf 4362559533)) (node (lf 141302345474209) (lf 1062971565098647632) (lf 141302345474209) (lf 141302345474209)) (lf 3211553))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 140746884644915) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745483) (lf 8191048004439824875540) (lf 745483) (lf 745483)) (lf 9372022478413690945710)) (node (node (lf 792713258540826760) (lf 864790094165835828) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 130304007577741) (lf 573491) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967038163) (lf 8707854079378573721626) (lf 14967038163) (lf 14967038163)) (lf 8523849851)) (node (node (lf 101715631349897) (lf 9372080982320913285148) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973625493) (lf 8191075019440519381000) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265136760400524181660) (lf 130852890460196) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304359002337)) (node (node (lf 122606352326811) (lf 8265006131814288850990) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658900736126495326236) (lf 999895883695505456) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 15369789605) (lf 140752387571806) (lf 15369789605) (lf 15369789605)) (lf 3440943))) (node (node (node (lf 9740205152083657170950) (lf 3375481) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419399) (lf 135799618715668) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 96766955749396) (lf 5436465223) (lf 5436465223)) (lf 2023669)) (node (node (lf 46731190509587) (lf 1035951069262037088) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015240155279) (lf 140754065293392) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711852185) (lf 999887084515278880) (lf 16711852185) (lf 16711852185)) (lf 8389615709)) (node (node (lf 120409073885339) (lf 7084324435803647606824) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564823) (lf 74772159971336) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 122057602613296) (lf 140202833862875) (lf 140202833862875)) (lf 9482761497348356702400)) (node (node (lf 8191210140077751713934) (lf 9298113881832055013440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 14899314782) (lf 12819325087) (lf 12819325087)) (lf 8255283307) (lf 3326269)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 106113677861009) (lf 806234502379896840) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197630113) (lf 8117306060842591354894) (lf 141300197630113) (lf 141300197630113)) (lf 132507057823917)) (node (node (lf 918828892453732493) (lf 138554572242955) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 828759099802173604) (lf 10737836064) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839167571) (lf 129752305074196) (lf 5839167571) (lf 5839167571)) (lf 7852564565)) (node (node (lf 2080579607) (lf 6641584557038233780252) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 5682236760618164142088) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846135515) (lf 130852622024736) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634616894)) (node (node (lf 121506840682651) (lf 1080987067146305576) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 130851011411976) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 15838576710) (lf 53332555735073) (lf 53332555735073)) (lf 3227925))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 16577036358) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 1152999578523009038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192058031)) (node (node (lf 927837191354310790) (lf 864777999537930270) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288703013) (lf 135801497763888) (lf 3288703013) (lf 3288703013)) (node (lf 1810645) (lf 999883785980395546) (lf 1810645) (lf 1810645)) (lf 2089207)) (node (node (lf 18143619751945) (lf 7084387479601361141788) (lf 18143619751945) (lf 18143619751945)) (node (lf 417827) (lf 81372987424776) (lf 417827) (lf 417827)) (node (lf 12839492374438441861204) (lf 999889283538616356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841377)) (node (node (lf 52229017165851) (lf 9297969755648862617644) (lf 52229017165851) (lf 52229017165851)) (node (lf 3959857181) (lf 990876589812842522) (lf 3959857181) (lf 3959857181)) (node (lf 7181492323) (lf 15972810832) (lf 7181492323) (lf 7181492323)) (lf 3326241))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 135799216062478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925325) (lf 87970862596116) (lf 1925325) (lf 1925325)) (lf 141303419347121)) (node (node (lf 1204243) (lf 864793392700719162) (lf 1204243) (lf 1204243)) (node (lf 26941189316623) (lf 135805524607046) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711868629) (lf 738678304516898848) (lf 16711868629) (lf 16711868629)) (lf 8255266875)) (node (node (lf 6789122479188201341064) (lf 7084324430306089467934) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002839869819446395028) (lf 738665111048454152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298167940976408625308) (lf 990888681219342384) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358969537)) (node (node (lf 122606352326799) (lf 7896071253637961613364) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 122055186694214) (lf 8523358271) (lf 8523358271)) (lf 16443547813) (lf 3309873))) (node (node (node (lf 6198790635083801870468) (lf 3506553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 135799618797588) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 9932685332) (lf 6375989319) (lf 6375989319)) (lf 2007219)) (node (node (lf 46732801187861) (lf 1135032460087623780) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 1062970470351863900) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867253227720) (lf 1153009474127577120) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8389501021)) (node (node (lf 981886983952629915) (lf 8264925063722461151272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 1062924286098456584) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122609976598687) (lf 140749300564016) (lf 122609976598687) (lf 122609976598687)) (lf 3326211)) (node (node (lf 35736342749209) (lf 1117024661869101120) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 17181016192) (lf 17114325151) (lf 17114325151)) (lf 15906726115) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3539287) (lf 548899) (lf 548899)) (node (lf 8265006124671624773784) (lf 135798813491208) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231053472) (lf 96766553096206) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8855504637150434525356)) (node (node (lf 9961593097067773902854) (lf 1134990678645768216) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11745468579) (lf 98417297113124) (lf 11745468579) (lf 11745468579)) (node (lf 14295916691) (lf 87971265249306) (lf 14295916691) (lf 14295916691)) (lf 16980549861)) (node (node (lf 10671562903) (lf 1080956280014962716) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849681) (lf 639585919246123016) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967070875) (lf 8117360116132747804708) (lf 14967070875) (lf 14967070875)) (lf 141304358887647)) (node (node (lf 88521223348365) (lf 9298194933431208296488) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341787) (lf 792711609138413582) (lf 4228341787) (lf 4228341787)) (node (lf 15101321437) (lf 1153051255569743942) (lf 15101321437) (lf 15101321437)) (lf 3424537))) (node (node (node (lf 1122437) (lf 3539301) (lf 1122437) (lf 1122437)) (node (lf 88255274414891845003001860) (lf 16577036368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 129751902421006) (lf 44535120453641) (lf 44535120453641)) (lf 140203773485231)) (node (node (lf 88520417992841) (lf 1134999474738790440) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879686309) (lf 12013928496) (lf 11879686309) (lf 11879686309)) (node (lf 1745045) (lf 1153006175592693786) (lf 1745045) (lf 1745045)) (lf 1693423836756623476)) (node (node (lf 10268893333) (lf 1080969474154692636) (lf 10268893333) (lf 10268893333)) (node (lf 1466531) (lf 6051225685288554807304) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441811996) (lf 1153011673150914596) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023611969)) (node (node (lf 17044242358287) (lf 1080969475228434476) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362510381) (lf 990879888347725856) (lf 4362510381) (lf 4362510381)) (node (lf 15504007331) (lf 1153052355081388112) (lf 15504007331) (lf 15504007331)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 6912532515) (lf 12013649934) (lf 6912532515) (lf 6912532515)) (node (lf 128657491869900) (lf 8117306064141126238228) (lf 128657491869900) (lf 128657491869900)) (lf 1153054011731837104)) (node (node (lf 10403094675) (lf 131954281414720) (lf 10403094675) (lf 10403094675)) (node (lf 61027123585039) (lf 140754065293382) (lf 61027123585039) (lf 61027123585039)) (node (lf 15101255833) (lf 792721500045443104) (lf 15101255833) (lf 15101255833)) (lf 16980598971)) (node (node (lf 85232590831888008332066826) (lf 9371720695450234617886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 8707601867903835865096) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 1071953475719970864) (lf 53332690001951) (lf 53332690001951)) (lf 141304224751809)) (node (node (lf 122608365592731) (lf 1080987067951611956) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 140746884644934) (lf 4228243487) (lf 4228243487)) (lf 13208400242012121219110) (lf 3424567))) (node (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339370061861) (lf 1062947928283119636) (lf 31339370061861) (lf 31339370061861)) (node (lf 6375989263) (lf 990873288056635412) (lf 6375989263) (lf 6375989263)) (lf 2056419)) (node (node (lf 83418980840614172431630340) (lf 139654084034686) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403384938639) (lf 16577822828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867253129368) (lf 1062937480238071840) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224719085)) (node (node (lf 18143888236565) (lf 1080966176425066536) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543145) (lf 999873890375827464) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 129749620490310) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227913)) (node (node (lf 10625756950164884652056) (lf 9150621006130030886998) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362543153) (lf 8117234003248553295886) (lf 4362543153) (lf 4362543153)) (lf 16846282987) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 9127780360) (lf 1335331) (lf 1335331)) (node (lf 15369576581) (lf 9530032142) (lf 15369576581) (lf 15369576581)) (lf 1957999)) (node (node (lf 87420906365063) (lf 1008892088102420508) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550791331) (lf 11006271524) (lf 12550791331) (lf 12550791331)) (node (lf 12544308438262509879316) (lf 90170288537626) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443547829)) (node (node (lf 14429642899) (lf 7084324429206577840156) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833297) (lf 8707502788712033533960) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810525) (lf 90165322760228) (lf 1810525) (lf 1810525)) (lf 140203773386943)) (node (node (lf 720662262378037388) (lf 9372080988917983051816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138001528610971) (lf 792714907673296916) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101321377) (lf 1062970465587003472) (lf 15101321377) (lf 15101321377)) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 1146999) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 6493947549655459119124) (lf 876623) (lf 876623)) (lf 9372026984762366017710)) (node (node (lf 97316510998665) (lf 131952939237420) (lf 97316510998665) (lf 97316510998665)) (node (lf 15906218149) (lf 1062947930162167856) (lf 15906218149) (lf 15906218149)) (node (lf 16443416725) (lf 1062934181703188506) (lf 16443416725) (lf 16443416725)) (lf 1693423836756623416)) (node (node (lf 88520954912905) (lf 1117024659453181980) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638464533) (lf 8781343808202534502408) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890928797) (lf 8781641061171104284708) (lf 123709890928797) (lf 123709890928797)) (lf 70926620958785)) (node (node (lf 86441664369572614550765582) (lf 9150593961442522431532) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389042221) (lf 990882087370981412) (lf 8389042221) (lf 8389042221)) (node (lf 1603345246266892386) (lf 130856648556636) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766215) (lf 738671706172063764) (lf 11342766215) (lf 11342766215)) (node (lf 15906611405) (lf 8781388850795878055956) (lf 15906611405) (lf 15906611405)) (lf 1007733)) (node (node (lf 7748434236364146507923) (lf 131954818285640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 2023504) (lf 12819243183) (lf 12819243183)) (node (lf 15101239497) (lf 96767761055776) (lf 15101239497) (lf 15101239497)) (lf 16846250171)) (node (node (lf 87421711769747) (lf 8265006123018195828766) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 8191147077034557440008) (lf 1564851) (lf 1564851)) (node (lf 69825364451359) (lf 1062946276331094064) (lf 69825364451359) (lf 69825364451359)) (lf 9482770506747171700960)) (node (node (lf 8191075032088930599054) (lf 1144046258828066868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 129751768203344) (lf 12953575599) (lf 12953575599)) (lf 135255904018598) (lf 3440955))) (node (node (node (lf 95117487743109) (lf 3309953) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920724719606218145828) (lf 135800021450778) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040714383) (lf 1071938082557263892) (lf 16040714383) (lf 16040714383)) (lf 1859763)) (node (node (lf 117108525670547) (lf 9298023787849274884120) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189365801) (lf 639588122027474952) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869907) (lf 120957017227296) (lf 6241869907) (lf 6241869907)) (lf 1153060609606975724)) (node (node (lf 51129237069845) (lf 9371810772940340330536) (lf 51129237069845) (lf 51129237069845)) (node (lf 94300641436780481642561560) (lf 1152996279988125704) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1843297) (lf 14764703814) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 88521357631633) (lf 1135043461646352504) (lf 88521357631633) (lf 88521357631633)) (node (lf 8657575969) (lf 693632413309550606) (lf 8657575969) (lf 8657575969)) (lf 1941613) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p28736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab415782b31a4e365426bc2f50bf225d2041cc031766258c5a1405f887e020c302872b08d211ac23682fd08ca1c7c02f8c23183a0ff435a8b150e86300c05e880f18361c0c26b480f8b36234a3a1c46d08d230744268857103e2124439887d08ca10f42c987410e121d0c49a8c1a8e87142c75546b588da11a460e846b1846213442b881f109221cc43e87ff0e56119421e805d101e167c4698c1b0e061634297848d0e8623ac4f6849d086a1ad410784f891a711840cd850b0af2151c2a5871d0d321bfa407c72b1806105c065859311b2234c2cb870280bf1c7c21f80830c0a213442b881f109221cc3e5872b05fa119402f83fd06120b3405680b3082e203a4b1c051016202a2407c7cb05fa119421e83fd06120b3405680af016200845a18593101e2da449ac1870a65203e5a1859308d22dac39584650b2e24d202fc71f087e020c302884910e61f2c232805f01663b2226bc59f0b1a23aa02fc2fd0e56105c21f80830c0a212443987ff0e3e21f43e5846908ca0ff4186830904fa0b34057801b1ca61c0c4b18ec1091a1d0c4f6805f11fe138c26b89e713d2044c4074ec18b2616346724e538ffe1184760848d086a394a49ac461136a020449a87071d8e339c0bc8cae9d83164c674471f88da2e6421f80830c0a212443987cb08ca1c7c7608ecb16093b3e06b87069d97014405b80a89d833b2c0288ec1015d1c7e21f80830c0a213442b87e5109221cc3e5846908d6119402e8ecb17aa2f3c1fe8309059a02bc010801b0046016402b8ec502ea1c7c5e681811d7a2eaa38fc1750b3e28bc516850b0e0e15e45d5871f02fa0dbc5d0814b1d9b12cc0824ecb85fa0334764c0ad1d830b341fe8308810711b42328c2107fa2f4c04180b30152006c75c8d810b1a213a041c3fd08ca2f4c76084691b121cac17e841719d6164c42788d3136a36040418ec78a163ac2762c3c7072a3b0e2fc82aa9d830ff42348d890afe213c2cb8d80909f11a46c4884f02ea06040c48cb318e23afe06b8ebd8a2e05b2427cbd308da3084232843d0a66208440f881b1052215c439884f0f9e200c3d38309061a123416680ad016202cc5b78eb500be07f275dc9b901022362759c43f1d66362275cc46101663ade0cd808a9d6b10fc6758eb385661812758c57913d618b631686569d5f212421f860517a53ab6246830d1d022012755c5970af13aa635986af0af93a9e226844b1d4b1acc35785729d47076c1f680ae9d4302ec74fc2eb01553a260e78e889927073c0ea8c928f3f215c3cf4e03844a0b2a0dfc64d0c8504460ac815b0222380c0df4e9d844a0aaa74dc7170af13a6601b80749d2f08941254e9588d2361a749c4b702093a460a084b701ae01040824e8f9ce62082203c407081a0dba746c339066e009a745c6ef0a693a2617a80ae9d0f1b943024e858ece18cc3b04e8385ea02aa740c8290f9d39fe0e1816c9cfb10343b34e7b839e15d273cc463012139de02084590976108a6fac45f1be9372e0e481cd06dd095612a8dca9ceb163c2464e739052213a2bdc45d012115de2bd84510aed18c622984550ae918b6318862d08ad38ae35783e91c551c9635787249ce31b5c37f4e6f806e10ec213477f8efe21c43b94e6d86b60d5c0f34e6b8b36152a3fdc7fb089139a61f184129ccf21943bb4e658f02398e43988489cc312cc0cf4e5f86b60d5c0ee4e5d90f221da362c6ad07221b1272dc5050372055a72cc20d082d395e10484169cab03440ab4e53895e108a728c36b03b9393e3f888650f0539363548dca9c97050c0384e498d5a1b12723c14900e138a63568e288947128c3414e4387da190271dc6971c75203e35286891ba61af4721880e9c070d4c70187a29c8b1abc3688720901721d44054e2d8d6238b2721c87910cd3906436886a9c7f1a5c380435186660d4271ec33307020d3271dc60d0dfd078e259810a83bf077c1b381e29c730c7c32d4e3790e61e9a71ac69b0e011e5e43687969c67204c41fc85d107d38c635686931c5a0d643624e2f8d5a1a541c386c490bf1e5409947718ee2217c3324e2d8b661772715c6dd0e491f563b887d506a520e643c88389c531a44362434b86660d2a1a7c333069d389e0a180749c4b1b443914e238be625d2710c5a50282066410e4975844a0a92383c51102d90d2619983488e071c1c334870292e324444b883af12e9387e34b87051c3b19dc2e84e1b8d321c1220cc6b104ca16dc2ed441788320d5c20b4a0193de27fc3988a009c33066470bc4bb0a8d38560e38e1381ae05b2708c19b1c1f00f40454e0d832e102e01c808a880b102c202836e9c170b24231803b011938261b284129c0f118401c819d0115373601e8dcc9c0b1f1c701c86d0fad380601e845d011937fe1c4838f043537f6161808c852b09842ef429185220d6414a4dfb85c619026fcc857103d37de24a86829beb17cc22b4df38bda115a6f8c22b0d0537be16086168f7f20a43df4ded8a261a0a6f5c2d3013137a628b84569bcf0124032409980f602626f2c2e10155378e1c7828e8fdb21c43f64de18f7221cc3ba4ddf809e02626eec8710efd376e09c836e9bb321c43cc4dd78f3621cc3c04dd590ca1eea6e9c48f098937461f486dd0745373e23f80ae9b9b1174212411b8996046c27c49f78d521aac4fb4dcb8b5a175a35bc6a50d6d) (ReplayFast.packedGroup 6 0x31cc65a812f01a200ac079878f0f22219442b87cd0f521de418481fd059a120c057804500c52f5e02f8bd71ddd3bc66bb86ef1ae13bbe5e986ef179939861fd81f897af017c7308bd71aea11a45e74eed8966153a775c465088210f40688e5502b606ac1ca83ab06120b34774c2ab1dcf008c0574bd7979611b45cc846b17ae1bac5e94bd788ca073c2858bd69d2b133c3b04bd797ae3a6c5ea4e619cc23a52772c03708761092730cd7517a611b4285845900be1b943758e61184a1664771c4af0a893986235805f0dca11942858bd717aa166438f854b0a8a07547304e959d2a35d2770cee11af211d46b94ee188d611a46c54edf81a203c276ec5150bee115a02fc05f1ae93b6e1ca82a882df145c0b74ed984560aaa74dc5a11d35386622c8e18976700ec5d94ed78bf23b4a76ac50b1d91349e094806096df2dbc6ca82790bf2349c769c2bd12e93ad60c68eb501151f8e43987e29da30e2c2084ecd8b0614ca762c38908253ad6226816c9cab110421e8e54999f21c43cc8ccf02b13ace1f883089ca7006c7414b1599c605e46564797893a14d226ec03b044a3b1a0fdc2bd0545020e42b87e480bf10fc236846b0d6a017c26e8c210c0a213442b881f109221cc3ba884710e21e642368469183a020c60181c717fa2e640fd818102fa306c5f9859b0a16118470c41fb88da11a460e81c717fa11ac61181ab08ca110421e8157019e000c00480d117e617e40cb80390f2e306c29a81fb093a2c5409f81048f2f142c230845683f710f429a8533093a120c082812900c5020e4268857103e1f9442488730f4e11b42348c1d03560fec0418c1b0a162e643cb817502f2060c5fe8bf301ae00e45098171184a0e542c983c303f60cec09481028f2f11b44268857103e020c60d8b9908c211a460e850b07f6212443987a7035607d40fc857f0b2630945098bf3025e1e5c5fe81951c0712bc2a344dd80be06ac234846b09ba073c0e18d8b1d6632bc42388710f322f3c2328441087a02cc6678159030205f46be8e0718d9333e1ca82f50bf20aac01180aa9427142c230819d0b32385a26ec46d08d61ad4234846509ba339c75983fb109221cc3e58309059a284c5b58051015602c45e74a1389ba11a46738eb3109a215c40f80831afa0fec236846b0d6a212443987cb061a1f943d3805f035609e45e78d2308c200ec509817517670af40484a1383ea0f2c094812f067631b40ce84b30219137650984dc8f57215c3d54b398a162b4e2308ec889bb11b423586b500be06ac0ea84dd15a60fec5d98b3902f2333a59cc465087e32cc59c860500a202c442480ab10e60b346c1c7cb0611333e232843f0f2e18145b7805101623a0a3cbc3fb08d611b4220843d108e2124426887110e6215c3cc87a70f961f940ac815703ea0c2418683cb072e0344069825306e60b6c09a87970f8d2ece02f81ab08da11ac35a82fd087e333c5e9860517662eaa667c17917552ece220843d108e21c43cc815905ea0e54582c5f90556380c1534ad388da11ac35a805f0356075426e84651686014417a80ab01622eca509ca13160a11b423586b5087e3b545694c9390e6206a582c46d08d61ad402f81ab03aa1374220843d1d6a324c6728847109221340c0887110e6215c3cc8775103e05640ab82f50a660e540018009090601942fc82ab04f208946674a1380be0754509846d08d61ad40d5865d09b92b4e3028d8e8fa717e4321465d88c22b4a1a2c34510da1f1c16d43458fae1f4c1a9865d06892b4e2858ad188ca3b22509c05d08da11ac35a805f0356137417e80cd17a6119421f8605109a2ecc5d5885707f605e43f282f50156008c76244dd88d6110421f843d1b2a33b46c18cb50c0a0fec0bc884710922f5443888730f321e9c0ab81f5019e03440948c73033a00e4766405f88da017c60f4083887a3b4a02fc46d08d61ad402f846908ca020c7658ad116d62dc45088a1316e6234c2d087170af215dc28a8b05016602a4056805900ae0be420384dc95a3020c235846908ca2b4c5688d8b179e02cc694c2f501592b4e235846908da1ad402f8d2905fa1c0c5eb80b30cb623d2568c46b08da1ad404184650b422f4405980a9015a016402b82cd05ea2b4226ec6b3043613740a5876106de19bc3824ad1888210fc21e8ad31b2a2b442038605043608644238849109604a40ba8197031a21c4439886518e632d43cc87cb0f1e034401580f106120e940ad4d2988ca2da45ea8bd70e3e2f3a5b4c0b31d72213e00d80a8810711b423586b500be11a4232843f087a394c4b1884f01062dbc46986051da22da2427c4691b0e33a4694843f08da11ac35a83fb109e3b54302484f9b02163c4274ed5887a213442b881f1afe3b4e2c78934909f11b423586b5109e36026c1c46b087e10f46ca8d830c0a3b462c78187109a37e42994d2999d211b423586b500be394c23284610a1634a46cc8ec98bf2115a694c4650a163aa41fd843f0e861c5c38d8d9515a21814424884d10e6215c3e587e506120c34166826f04f202bc694801b0046016402b836f1d8e0cec1a383cb030631ca763c2bd048d3b062ce85789d5f142c2bc4e5385fa11945d983fb1d5e21cc3e58309059a27a605680af13cf014406648d396d62dc45b9871f8a161c5c38f47438a161c7e2cc85788d6b1ad41598c208d6b)) (q (ReplayFast.packedGroup 6 0x5d40bc8707197518b61e5833b1d8d07b631981ed0c59197615682af09ae34ca316c46708e219746d941ed8a1618cc23082fd082e119c232843f0566284c1fd87ad0c0a212443987cb03da075431681751c2e2542528c47108ce330472a8c7e8c5b0fec23082fd0c5a2b4432b462d94a2235a0f6c2fd183215e40568eb10c5a07b2528cef5136d1eb6230847108ce119437286eb15ce36dc57287ac9427119c67a463388e6119c7768b9b08ce142c5da8bdf07f6119c21f82b30c6606ac0ea8be30dd618144238849109a21c443988570f321f2c3f2830d061228d45d6817905b7094c2388473088210f41e383cb065a0dcc1e8815701a60b6a319c2b307f60bf4238846708ca10fc4f48579059a18cc3758605109221cc6c14633882e36dc572863316291d0e02f847108de119c23287431b4e36cc2858ad317bd0b6e1a98e0505b51d0e02f847108e611bc2338465087e0acc7708605108e213443888570f321f945eb84610e86294c5288c29185a3014285871f07f606ac5098bf5030639541e38bff072a06540b8854b01ba1be477747438e863baa771c5530d053b1e1fd896316ee0c2418682cd04de09e40578d2f0036008c763474388c210fc1598605109a215c3f2884910e61f2c3d3884710e21e6423884670a163b8c7798ad10e8525460bc818318851d0e1fd8465088210f4184830d059a36345be82791a6a00ec3a181ab03aa33040bc895102ae0f2c0fa8c7f019e0cec094819d02051d0e3a180ad0e8a1d244f581ed92c226dc0f68ef5810224da779c47108ce119467c871f0356075464a8a13189a05f472a4bd780be11cc2338eed17ae2e6a776c46f08ce2f6a5ebc05f056610fc77086051dda212443987cb08ce0bf42328bd70e3e1bcc0ed81d5176a0fec1848a33059a0e8c5824ef1888210f45d681791caa055c1e581f51746033c19d8129020d3bb6238846717c12f5e02f847108ce11645eb4ee19dc21b9402f8ee31dd711bc2338da49dcf05d40bc854b0a2232ea771c4610a163b8a770c05f08e6119c615805f08b21b94238846f08ce36945ebc2fd08ca2f5c5f04ec18a623a5664987fe9cd7068c0454d7b83aa3afa677c84910e61ffa60cc2cd06112f5e38f81db1de52c564db82cb05ea17e411282ab13d2190c0ea8dd0958b11643d6478d8eea01a6439878c80cf01a40008066958704a410d495786ce1042408c30d0eef1ddc43287cc8f9f361c23b8c1e8f5b1eb42a244a9897212a446947ad897212a4777478f90ca1e3a3d4c86d10211566112824c8aa717ec22b44838bfa17ec341405f80be1b942328bd7090635dc77882b30dd635ec3d48ee11ae611dc60c87911ae63b8423086e50aa633bc0d58ce307f611dc60c846108ca2c5465682f51b1a2d9c4a88c69033a3bb42bf8e610f5a20a43e7830d04f215624a8c12f1caa242e0fa89098f3221c43d2455388c233bc2328d7308ee30644b18b6719c60fec7708461158a2c5465681af05ea02b405780570aa615fc73087a70f5a21cc414879b0f9e39541868c6904f206742accbb31a3d154e23085590102152c485850d0aa6132c4844559929e25444aa85590ea2255a3d4cd7b08c2142c2cc85450a96066c0ca8ac30b32142c2328c1908f235e438f87170f5215ca561cd7b0b321184285854b0336338c1fd8195195a067463481750a8a12742328ac3035639543cc88710f921e9418481f5059a04bc6c68b6695870654656819d18d203440cd8ce302ea2b0c4b1874316ce3744097802b01e61e3c43287cd06120b3405680af0102008c1514d8d80a202c4055448380be120c6c68d8e9ca70bd43e94d8d8dde35fa56ac7171d81120e234846d17ae017c372846508c2120c0cd86b51dc230743c8ceb90166394a35ac50b1cd5120e5eb846108da11ac35a846900be1b942418ce71b121bac6c68ad503561e4474a4c258162381a5b5c051006202c4039479187f611b42348c1d08c205e46128e550f3221c43e487a5061a07d41378129025e1e445b54ad588d21bac6c68ce708c21b9456a8e95995e33be0ca8511196f168c2a54ad588d211b460e86eb1b1a3b8423086e515aa3096636819d0b463bb25b7c1fd15af201c3d7c7e90f5d2b560bc846512c62dac1fd8441087e10f4068812f00562b54432878f01e20cec1d8834302b6348c3cc803b10e2211c3e4860306120c342dd82cd04de3b9c1264ad58f9a1e742fc8eea89072f5c230846b08da017c37284650a16120c6108c230dd630942cc871f0e2e152c2a28573032a1ea609181dd07c23a52241c46d08d61ad45eb805f0dca120c0d581db03aa1ea437583fd19d63654659859302f20bd473087a70f5a21cc414879b0f9e39541868c711c0e02c45b747a98a16118417e84650f523bcc6778ad515ae32dc1fd81791dea31d40ce854d097a12ac7774ef59caa1e6443887c90f4a0c340fa826f025204bc3c88b729de7142c2cc87170a8a15cc3598493099e12c43b0841106aa3bbe46984569b330bd432348d38bee17d434147a98a1611846cc8ced196a16641fd81790a9606746398e550f3221c43e487a5061a07d41378129025e2dc43c8c051006202c4037448380be1b945eb846d08d61ad424186eb0cba3652241c50b09061184568448388ca11ac234896311a6142c2308d9919da16641fd854b0a8a05d40ce8195093a) (ReplayFast.packedGroup 6 0x14ca124c251003e092217bc05905ee02aa59cc6970e09125624a851c962b14343414ae39ba2394a3a1c74317691f6e1a987eb0fb51e6e439879a95a70af426b4ad18bf63b62529c36f00b20bb4057481b9c6e206a4f4c51703aa27a2528c23f05212856021842494270cd46e849e982da255e01080a8928f1b6c39249458dde181243bc29b08ad21ae178836e90c30e2c4ab814e87470cd41f383a290930f84208835b03c1207e40f8179030e2eba41ec2f51b9d207e5db8181174d203e37788d88bef19dc2fb85dd0c8d1f962c885328fa30cd41d147bb85ea17e41524799867604223c8c7ab03e91c463cc80f310e21e2a316c3fb061104462fe868280bf017c088862c8c670af4700462d88ce11cc6154465857a110611282a8887f1c7c40741118222017c238846f08ce1194319843f0882073c0e18da919761e440c08d9a8883119402f8467022218cc0598b6908e210fc054801b00423ad46948da10302330221fc1110c6602cc02f847108de119c2328441087e10f438881ab039e070c6d48da719761e443168d9b0dde181466788468e23044431980b300be11c42338465015a0bd438847ad90da20f2388c465016602a405682cd00ae01645b4843f087a36cc5708ae31b420acc37786051092213443988570f96207c299857f05e20dbc759814b04351aee2fc82a68cbb1fa43e8463380be119c5ee462d856619721fbc5971c2d0fce2cb854a878f1b0c3b0434585960bd416dc5f91d3907b643086648223017c238847308de119c232843f087a07b431681111b3636a46d38c2919e61bbc0c382b307f618144238849109a21c443988570f321e9c3e587e5103e0f2c1e38535067612741f981ab05b60f443198c7885b711bc233847305b630a2088c05f02220d121b9cebb12710d162338dac822318b40f6805f08e211cc233843f087a0acc08883fb07ee06ac1a28c27185a1bbc0c38605108e2124426887110e6215c3cc87a70fca207c1e583c70a6a14cc19d849d0b2230bc38b837307a22fd4319c0eb03e90f4601c819101ae042a1b9c39508e211cc2338c2d14a606ac2328441087a2ffc0ab8e55019e2fd401c85f902121c4408b83eb03b90d161fb846703aa0d140bc818719710d161fb81d503560fec159846708ca10fc21e86330d7618144238849109a21c443988570f321e9c3e587e5103e0f1c3d6853505b70fec1e583c708e211cc233846506120c340fa82cd01d636341a28a1505b62cea1a2c37307a2094c195812d04f20d123d6c39507f60bd42fc82a71b1a0af45ba8d2d0f2f09e4186463387f60acc2388467088210fc21e8da119821bbc302884710922134438887310ae1e643d387e5103e29440ab83cb0a6a00e4067833b093a042409481f487ef0fec159847108e6119c232843f087a18cc1fb8a53184e30b437786051092213443988570f961f9440f83c70a660e542bf8591185e1c5c2bc845518321c4632382ab045608a42ee463382ea05e40c1818719723afc63b43f788ca0fec159847108ce10fc31983f708ce1aee3778d9c8c6711944b183fb056610fc6d08b7d0dde1814424884d10e6215c3e587e506120c341e382cd04f20e540578d35004607ea1fbc605109a215c3f283f684eb008c1254111856618b40f6805f08e211cc2338465088210fc21e8cf1180a33e43778605108e2124425884d10e221cc43288570f321dd43dd87e5103e04440d581d5192a060472a815902ae14d46268395019e004c001849d00720bd42fc82a70556363415e8023168a33440558279010208c419d810a8223017c233847119f211cc60281ed19e2119413a811107ef0f1c1f9c39507930bd42fc8ee884eb05d40c08189192a3afc626411180be119c2388cf907fa33ec38b83f307ee2a2c0f68cf10c5a11bc232843d0a6a14cc24e857f0af2115428b851502221654417882d10da21e443588770e22251c4a187550e0a251434286ba8223119c64a83f307ee11942398c0512c62d14024847119f22a24545846f088210f40d180390c660f24088815b067609d406780031a4e0422319c39505ea0a9c04080ac8c5b017c237846717b6017c23984671736017c2338bdf00be119c0f68bb50c5a0fec21f843d056618cc0d581d5034a2f643778605108e2124426887110e6215c3cc87a70fca207c3cb8ef08c67017c233847117c20bf423282f513d118b60c38bd883db017c239846f08ce119421f81ed0afe18cc23087ad142636ac6d38c2919e61bac1fe82b30c0a2124426887310ae1e9c3e587e50c5a06ac0fc817502f2060c65d8c790a22035c01c84b302e21534085869b1ce1284e2cb81ec8f5b168c0f6463388e6119c5cd846717be119c238857f1dda16645da83fb05fa119421f82b30c6606ac0ea8be30dd6181442488730f4e39843a1c179175918ce20b89e90c6605d40bc8183175a3b3c5d1463385ea36dc32b86eb126e15044f841ed80be11c4239846f08ce11943a1863303da30a459c8c2c83db18cc23082fd082e11bc2338465087e07b46d58da719e61bac1fe82b30c0a211c424884d10e221cc42b87990f961f9431681ab0f5a05d40bc81831dce32ec63c851101ae151c0b886991ce11eb6237847108ce36a42328441087a0f2c19d8ad30a2232ec72a815718f2033c01c819d021614e449c462d86120b3405780210c5a))) (q (q (ReplayFast.packedGroup 6 0x3d062e68f409f6b011c0314fb3825e018a7d8c5f91bd13ebe15282a904ba0f9417d4fad807a3eae160857a9f5300c405e808a9f4f118c164803b01213e9623180c1058e023a7d1c22b0b713e8616e82a49f3f11dc0dc809a9f3b040c35081049f371b5c1d14f99839e11f47654e8388fe3a0a7cbc4b3020d3a8623f8ea09f2b17c47c9c5ef0d053e4608181051f1f1a841a54f8d8d3e0d427c5c2470496172c1a64f8988620b342e98640828f030c01b845b0b9a0b1414384290492092c350802300de04fc0a3834c9f0f17c42f78f389f0b2c5434185f108ad3e0e17a82aa9f03116c22b4f7f9c5a19027bec51b074205c27bdc26f00c93a4e0208e929ef30aec30b4a1588b628527b1c4771ec53dde06c849a9eeb00941254f339e66026250ac5cd14293dce6ee8f331bbd3dc6218810d9c9e377a083c10d003a041a7b7c2bf04953db62f982bb05493dae0a5821c9ecb117c2e585c51ec9182e22d85c30b92107458a854d0c16115a7b4c5190d053d9e17a8e229def070c77b4f65962a152c2a386f509453d062f682c51e813d8e0dc80969d6f010c2e68eb69ec3118c01880bd1ebf0b040464f5d88fe258a7adc5150d053d661c8828e82030afc0804f578df6184a7aac38306993d4e2148f5187061a841a64f4f81823d361638e009e97010c2e684289e9302ac0ff80ae8e530fa436e8728907f112c229861686a720fc1a94f478152015c1b74f45896e10a27a1c5ed1e83192c30b4ef988f23be279fc47d0af13cf61708e229e7714143fd87a102ad0406021845b0b9a10a42f982251e5e093c125838302013ce625284b50d053cde27e85309bb7051c6ed4f35843e0aa2799c2cd1c453cc61f287d09be3059c28c851b1be20aa2797c45b0b92186c34c8428820304041a64f2d806e12dc71b4f2b8d321c02794c61b0a8610a2793c0390215125e24b80de9e4b1c5c2b94f2381a205fc0ab4f218dc20e8a78fc11d0242009a78ecddd012d3c6e3cf8785012d3c6606881569e2f1e0404b4f158dd21822789c02100e13c4615c8b689e1f0a444874de988f637a2786c4b708453c2e2118f098d3a1742783c02f047603e4782c5bb093a10a276dc28f00dd1e7637486048edb0344281807b02b60b3404c87810f36006443f821f1db5056e15282a7043e0e543b6879d02b52b0e1f88ac29e07041434f8243070a0d2a21fc47b087d3c060a480769dff030477d4efd85720222707c45d1c1d3bee15c8e009df3011c6f54ef78316384a77ac59f0ae910ce32385770ba613042194ef38a060562778c04108513bbe3028e9b888a14ca72dc18b10c9394e00f82a49c2f171c2e78682902b145c40a4dd3802608d209cc139106127a63d9887a90ff140c068815a90f3100c70b487588b2010425d842890e7011c04b487181760bac23f80ac90db114c152486581ae0412431c50d0a1e171c341485d85a6377a42bc1b90d56214e0048096908b178c1698628906b166c285847b0af120c6142828b06dd20a623f83c88bef19c42fb411b8d66046a03cc46700f1209615b8856902b11ec74d46ab80fa396a12ac6a904a9175e35485d687330cb41cc44c58d56131235fc6ab1ba51a9635286be8d731a9435c46bd8d4a1af2387c6a70e1d1c36353870c8867106c219415d80fa05720aac07d02a9056e03e815a82b301f40ac442d883610b2218c41b0861055e03e8156813701ec04d409580f6025204ec07b0139025e03d8096885f106c21747eb88fe394a3f4c47d13d11c7e23d871e8f631fac3d847b390da1eca3b7c7e90edd1f9e3f487e68f831fa43e047a18fd21e823c4c7e90f1111264398448803321cc00c47b990e61ee2406c83110291fe6418880c8fe720c43f9422390ba088a0f6c87503d91dae43a876a8fef21d441a47c590f21f123fac82910fd0dfe432837e8edb21943b647f190ca1fc23dac8710f691da643887688fbb21c442947d990e22092332c8630cc917ae42285ea88931fdc22447d78ff211223dac7f508910dfe3ee837e86a71f641a947b38fae0d4a111c7b304451ec63da82228ed71ec411140198ed600623b7c76f00311db63b680188ed31da400c4ddf88e601ec6ef4eed806e1092712c6af1c490a5635882948e431abc39047298d5e1ca2391c6af0e451c9e357872681bf0ce406f434d86660d322eec6b10bb9176635885d88bb71ac42ed45df8d62177a265c6b309950bde23f82f69c470afc71149f78d4a27da42bc0bb05c2070c056845312e9209e42b88269dd7009414e81709dd30adc4ba4ee7856e092a770c2470d3e38f276cc5111d7d3b1e02184590972173c2144ebf8b4a380a58ac50f1629380e22c8e029d77112c228854690b320a442c4eb788b23ace25784289d630adc1708225054625d422985fd074602b274fc70b0c5139ee23e850b0b3639ea74ec47f1d3d39c601b8459095e38de21d84229c0b03042308e049c2f10246e84e118dae0aa26e8c0531ba1381615c808e985b02f46164dd180aa0dba6dbc0c108c23ada6c1c6e51a5316ec3044d2788b203047084ccf86a61f5c43687c705b1325623d850b0b3615d2616c4610336309e018808a97af12745eb477d8fd21df260cc4591c212f5e260812909e12ede0c7870680f310dc244407780ee006c03c4baf8d2e1bfa5d3c459095e010c2114b698bf20b8c15242518dde) (ReplayFast.packedGroup 6 0x18ba03fc50b021a144400f90ab03ce0db41b1845508a201fc1228539162a16cc31e862f8c92193410ec21d007a00dc063421d843a103c60c82ca8a731be434e854880ff04342858511003e42ac0f3812308aa1134228862f0c8640d417190a10a7201fc856509d976242740688ba4a15b08743ab84f2a1570fac1f38ec28c5f1934324801f021a144428584551e4201fc761821d05e618bc3ac81e71f4615241b1836d1ffb12c458a4bc79cba20b203fc07f059600d40634ba986d20fac10a493d88da026a498c92912620ec449e4559806a01b42ac4b9f88aa113432486128d171a2c7fe4b9797522e5c5cf80d1178d42765d28bb1173a42745f350a988aa1144853c6b10d5e18f2578c02d1503011c0324a739502295c578909f14e52f1e5e3909d173d42961b190a380b63a3280ec30900be3a0480e410d821a42862578548a13f034484ec17d14b524ce18490171bbd24ae4a0892b076224ca52dcf9f0d57375c35542159d862b4419b8b14821b085c288850f20d2085422a84510a721be43ab87490eb218f432182cd021a13ca216ca5b1bbe2b32093cdd100e9046e00e801b024d043635885d30a1a142c22a84c109960d8c092811f162a08ac1548027023601fc21a8be7173a2f4423b810d0859426e2878511089a114417a905707923c845828ec3003e3ae21e4c21720d20f2284ccb55212f10dc69250958bc611ac3da509388ba2f02848c85302ad423e01880bd00e142362988df92117200c245508989fa11a422450879a62119c69247c585b21f143e1454f809e10c22a4c549089a153a7f3c1771fcd421622a816b0555420e36b83a2a10301c4039825d1bc541fe038807304ba053236ac0310da941f63858564a0f7013c21750798836349283bc3b10a693c8e2818f22a0eb0b04839c5f305513b2e23f8ecaa0e301242174e55825e05dc06880f30f1637746ec8e549ff301c4039811710611b562318ff88d0f11fc6c6461d8d0e1ada30ac615089e1872131c0271d1a098c1b746d38da61b5422b470d87b21c3217cc2f9039a02b2837c45908ad41b6230819b0a8d41ae2fc8ee88d7b1a2c35e506987ba1f42833c20d0829419634d86d70fa20d5c1f28e2306950e8e0b083a2a0c711b42449031013141862f68618a0bf1b443924ecd89fa3b32809c07b037214148098096a0bb0304047505b8a1611ec22b50598b02121282bc2e10bf211fc750887108ae008c0e18f211d853ac64128eb0a0ab16940c785451426114432347f18fe201e2829c2b7044a1154288850f12ea0aa416f87d0a0a30b0c04850258b464092827c6e50a8941362f086e50c31213e046847d039e213a825c7b5108e18126fec03b1bf941263d687a90bae198c262463188a618c42b983ef0e4523964728e12a08f02ec0e7821aa08b142c80f50438a22151a820c4550a8d16662cc8f1ca07f00e40ce80909f6700ac7d9503d8a2e40ee0c88e12a0731df42434fa583363e92792c14b02760dba78ec47b1e49385678e87728317062c70a4f938c3a185c3698f92a06f11f40e780a8a06b1bec2d3854b08aa184a2f8c5f10bde12e625c84a2a067163c0d6846d2056121a818c789100d40be3da87fca05b0304706502b8ffa37744394f1781a23c5a814c1ad012d409e2c784868f831f04428477d8efa201a3ccc49b1fe1033e3dc8019046e033c3cc50258df61512811cf870c2d1fc63f888009eff17b432582eb08fe0bdc7bf8616a0433a5429b501f88fa15d280ec8050911406e28184489e77034479d5019839e21c279fc1cf1e7d405e6ee87c8a02b008403a42438486041a809c7890ff53c0e01e8f02a00b1a7c8024f838bf23e0a808c6d70fa137866f082349ebf118c7af500f816a0ae480741d983b202a2807c2e1011a02ac2278023054940362d986829fd714547f5500b8a2a144c7f850099ce61f5a7c8c2251f21401e0278473012d0fde285819d07ed3c0e06b83d11e0615ea802c2430695258e4b183eb1b19400e169809a9fbb00c47ee4deb88f237aa800c461032a022a7ffc6e90b2214da7fec3750d71239e06887f887d31b741f4872291cb0f9c0b848dd91ba239421588e69ff711f40ea89629ff302fc7fbc2c701193fd61d086e29f8706d42c28fc28a33146c28c8ff09fe717d479c4ff18b8617243414fef9e6e3ef47f6c78910453fae2fe84569fd30ae40654e55808e39527f3c02b008e3ecc3ba87730f36377472a4fe5835a21ca7f1c45d17653f8615c80909fbf00f422e8fdd817e0ae40464f1780fa106c02781ad00323c5a7edc5970a8937960288de49fa300dc22d8eed0846170c7c38fd11e7105360a6813d06dd3f6634b85d09faf142c6fa4fd588ea1ed27b7c2251edd21ae176886a9fa7127479bc5851e6d3f4628d84569f9f0c0c4b44de5817237927a0c0d702e1042e067801302160cec11c47f9835e14140ab46658b461512284c45b1e81127e2838509093e1fe43324fcd9f2a115a7e5c45b1e593c36020845b1e193f263ed8817098a1afc27f8530921324240fb4fc79c2e3bb27e2c503035a3c6c0ab414591a637a209bc145026e0dba7e1cfbd1f8307dc7dfc7ab0f09389e0198e2690cb064c4324fbd88ee3ef272ac1ad1caa025a7dec1b5012d3eee263849a9f73178c3014ee7844a3b9a25ec45f0dfa12f42a64fb78bda37a27bbcf770d05)) (q (ReplayFast.packedGroup 6 0x14440c78ebea1df0b0470047598a6211a46fc8758a05717cc1524f4b88b63d2a790c46d2056409a5cfc461173d05ae0b58f20a1db09e485650eb8b12121a874c03d095e2ea22b1c1b508ee161427e8562a1cf11b481350e588ee025a7eac4fd1fa9438e02880b91d39438627d8ec88c8b17dc3e8463f8c8a114c31f463b899215d231bc6370c76115a835c2e320d50df62ab86be843b0df410e50df8702437634d834a8e1f0fb439346c78d8e1c3a04ac17b012918a623c86288d9b1b3438750db809601343d94eb587c210521c3c387069939a61c386950695394e2398e528e9f0e343a78e689c97070c0c68eb50116008422580a8905700cc72546c58d261b122b1c82b0ac543661c7836ea1af026c80b8308a1ab0ff43768740a1a70bd434350d1860e0ddc18450cf855e18b2866c1950121432e0c8840aa1930abc81c50c7859a3b5a862cef905a6430a276c47709d9430e80b8306a183163c2454b6f825e2dba85fc77d091942a60248437215201e285ec5f90c8d18a63148098a177030c78050b987360a8a85bc39508c93a5674a8532a05f40bc24250b5857221b2859c04b0362025a70ace1500c509d600d82748c531e1c42c86289dcf00d477350b18b661762415c82b0f12025a857c343119942b62368047091242a63be8064a13b014414582852137372c053443d88c206546134095835a07e43d387a50f36377404d8095087a41fe00481568383036c0e0816c86930e0c1a4507b830e398256ac47b15a9415e2c0905588d2122a213c037084d0f4e19683d30fb5414e0da81e2a08706cc439500f88d6122a7c4c5cb0b8a2c52220c2bf088121ee43d870e9ca7013c6ee87ed1f120262436c0b505c2394c046801b003e21b40554e5385c2112c2278e53201d40e61fd830ca06b140c0bd81569c6f00c422e8e36a04b061c2c284fd04a13e8e67786029b1b36344b1907e886301242184f498dca1802203c0a90436015c02c84069e4f037424d4ec58a163a1622f90248d7f044c35f4ba988ba108a5cfc19520850dae1b58292972f07540b94b058dfa1a6434b845913722faa539c343055e2472190c3211d8926e601e84289367011c23689b1a072018a4d2c14309f11d9e238842e8eb3200c24347558efa019a360c38b08291ae623584888cd71164214431d863a105a31cc1ad02a918be1d388c689df11cc83d44ed837221ca20fc2bd01190bbe22c8420848b11840cd808e843b1a2435c421987de1c9a10ace1703cf010c21441e3808e3854032412186660ce40f14115822a26e44d783a51365045608a89b10762269a08ac3ab07762692086ca130c8501fe257807f0a92066c20f407f843a01fc22686fb0a7a1be40868bb3007a10a42e88673045616cc08a81210a2211542288215037f284c323411582320454013412182960bba086c21d0df214f437d82450a1a143c288850b08aa11342288121085213b48298e1706da0da4854810d0eb20bd406381e70431048637c86fb0a1e144422a8451003e010c09086b109de08541528a13037e0b2a277c2e305e60b2c3e882a889db174411585b3024313b431e864114260482276c64d0e8a0b2c32382a905e61f4220fc4ed00fe143c28885490c5e18e410387671d0a19245824245829201fa10ec07f029219bc19a824505ea0b8c19b845505520d841b184ed0a1a142c26590a5008600f416584af043a107c277455988da026229dc33306723c9a276c07f02821ab4360807f0726144422a8451027613b4273853b162a0bbc5688a130c861d545688455089a152482a85b308410bbe17782f306dd14ee36083350a16144412282f5059a29ca10ec6fb173d048615482e3059501fe33582fd0ab20874228844d08aa1444287807f0332066c090853d0a76142c76382cb172e2c141528639003e1a4c2144b97859a4272571c7fd091119ae10e86c10cd5215e6ec8ddd08ee215a3b1c79f10051a8e3ff84888cd719ac2ac821d0a22143c03f8199033614f429d86a30c5e18e45828e85081a3b1c1a4466b8ab20874228844d08aa1444287807f0332066c090853d0a161a4c3178639160a0b345cb4639942641a43b0462f881e19343b34559843a19bc333850f00fe14f42868ff1173d14e6324906087930d0c11c43678d661ab4279411f823e009a10ec21d048a01fc0cd845503320b34228844d0a22143c09085110a164272126c33704562c52122c10d04290876228844d08aa1444287807f0332066c090853d0a76143428583350746284c3e890690ec60d9c1b4835705e6086c324864d162a0d3432380c7045616cc15284cb05961564278412185ea3d2482b801b0046014402c82a51d860cd450987d115c6191c1ab86491c5a0b2c2ee8293049a19ac1a6407f8a1e1444228807f05ea043484d83c90df62e7c79085390429043622a84510d621abc323407f821a1444285807f043a04841f3829d1e3e079a090c21d00fe043412285110a162ea40f3836d0242047410a8297004d087608685110a16115479082a9054e0cdc11582f303ce0db4317407f8a22043422a801f00fe3c84154407f843a01fc086850b0a22007c85581e706da0d8c22a8f211d8618e47d1862f962a091637c84b10a910876285810d0a22007c85581e706da0d8c29c8b150b661144286850f08aa18bc32082e31fe2091410e462f848a) (ReplayFast.packedGroup 6 0x174c8c3437d8a9e13bc8038ddf04b23934719837ca3c7292c6ef8a9685cb0b948f151b9867246e28f5c333066e091a8f4c47d03aa02a28f3c1ab200d37ee2fc8dfaa3cb127424d51e385d20dba823c2e31d853c962ce8f1c9b9719343e9c7170ca30b8c3e9440f864a103c32842e7817644a4173859f039e469c81b805908fa3c946e58409208d47861708ee8a3bf02ec8eec2e12251476e23b87b4a3b31ba48b951d78046007c0384ee7850e3b9a8eaca21143a0dba8e9c9370e7624fa8e8c5e30c01473e0cc85249c2b011c70a51cd8d5e18fa8a9d1530d71472e222852ea33305040cc84b3233214928e4c6eb11e9471e15b82a8a38b1ffc73191729e0310d406182871e01453e6ef8d248ecb1ab435787649ed33da40b9471985d21c6431f47e58dd21f92313c6a70d52189a568c193229d04461558ad10221470e2c29106a3830b3486745258b4a12cc2a4449f8a4a127a111c257044546fe0a085a50332152410b90df020d03960728062a37b11bc89b51bb844e009a8dcc3330211046e264811aa36f07540cf45fd8bfa0a928dac5930919442e19a83371d851af688586bca36711d489b50b7a16e21fa8d8c47d039e02ba8d7ce8f0c1146b66fc880320b1442e00d801d0166070c0c6910aa3570acc03e91a98a061fe2322cec3142619128d3c6b30d5e15da8d2c2b30dde18228d1c0b305ea44a28d0c58d0919462e17a82252315467e15686049d1311f4744519d87be104a8cdc6ad09ed466686e81069dbf05e409783431dbd465e1fe8cfa921706bc48588e6a32b060c07950b78bc242da8c9c5e308e21ed28c8c5e308e211228c7c2b30ff31bbc3fc518d87c61c9a8c2c4a72309462e0df8ec2a3130ec43025187859a18fa8c2c0d91f75151e0ce8546a2df324c731916ea2db09e48644e87a07e45b41568e86a307458464f5181889e3b4a81cc2b3207145fe11385b8a2fb131c78e517b8dda27c237cc6f90a893cee03e8f3aa2f310043858740a2ef0acc8bac6ef22e7178c3024e9780760af474b51718bc23b4a7edc50b0dca3f6a8b7c2b30dde3bbe0c38eeea2db11840ce854c81cb03943b44f4183223d0287ac2b321e909560f6883b04a945ae1fd865511ad45a623f86af0d6242f617a90bca2cf1c243234f3b8a0642521a4c07d1e75036e06d8026847b08f41a451658e2e16743b2428980a220f2141c28905060dba4b7c47d01550f0e1fe86eb07850c16182830112dd0a063ea87c3050118b6159862c81ab009c06a886aa2c702ac229847d004e0aac0538169823a05a28b0c1af22b9453601a82892299457e0128246a2bb05e4730504b856625124abc47d03aa255c0b94f1982ee3c62383c5030e0d206e0fe881b0a6d1fe62f1904a82171e6c3dc810b0ff13ff68a586088e0f05ec29846f3804211840ca8707013e022a251cffd0b461bcc37c84a3173d456e2599104a2b3118486651578802162c0fc463b86860f2a1d1c50b07ee11842cb847d0076089415e8bb3011a0e8c82285790c76131c50980df0546028401343a3857a08940518ed3054617f41d1515580fa140c8609153a12a1ff28a8c461032a453e288854ca29b0d1c1234711825e239c0bb80d10e2100466ea80110469452e1868e630f95452606b819102093ff623081950b463ff289bc07d226d3d1e28b8f46a28f0f84208416987ce05a40f04d8d80a202c40188d8ca28b061c2c29025103639827fec54b1ffa15228a1c5911ef70ffc0fc4f75803a3dd213ac0451ef609d28a0c1a91e8e06920ecc05703b144fe22684550c31073605d82e7039a029a7bcc5f31ef144f6235846719d9342e2c0858d1a153e1622f8f84a277117c30984550a89449e2259126a27311c483851378a0a1ed289ac50309fa32ea899c5f305c20a9a0b8c339066a05c26ddc5890b2636ea7b4c51b1ed144c632c86189e630aa479882a4a25f093c832861aa0ab162482a512d889a115430d512b8ffe415a894c47d039e02b27a3c0d702e50d2e34f834a9b97372c7a350f38d66048c1b74e9f88ea3a7a852d0f30ff9014e0618052a13b02dc84e501388ee404a78bc4731e2d3f160bd8fc49be311546f8505388ee414a781cf03137139560158e54a0cf0d84852407f8b4e01fa758c0bb1d61392e1c090668f630cbc3d84223865e088a3b5c32f0ed51b3623f8ec88d7b02cc725454f88e6153a1eac3d50d990dd61ba86bc85f311fc17c4fbb8a263eea1fbc46107ed20560e3881490ff05fc43f4ea388fa3a8a81fc461207d11062f98440975300f45d449b988ba26e2893c4530c3144963b4877300c9448e1ef82faa0fb160c83e5121806604fc72d4e439c8618f288fc59b0a8d44762c6848aa23702fc88cc45d1bf915ee01e857aa22f04bc0784ecf83263b3a88ac50f1fe1444e2338437086104e62858fda80a7014c038813900e5014e02a80531bb620c403b511185960a92723c051016e391a887d0eb0ec6239a886c031057202fc044510b82da1144054505988d24162875c46921d544260238fbca20f13f4299510588c240fc0ce803901ae14441e881050a9a1a6c1c282bd0695239e0bb88e6a2070b2430d4e9d816a3a72880c1911af543fe0248fb29f473e8c03c50fd805a43ee13c90a8a1f3431c6ef50f7801608d287ac5bb1f7143ce20d84fd08de1ed27a2c0411e89062e28b818aa1e3)))) (q (q (q (ReplayFast.packedGroup 6 0x22cc0a98121144609e45534153944e09e4554412185de0fec156835506c20bf414688b30242032c46082d3141209e4525412187f60bf433f8361066a0ccc2ed81211182231c46788d711aa0ec432b862511b21d1446d412187f60ab41aa836105fa0a344598a711422106c23583350672027c04081730242283c53c807900fa05e43ff892f02a6241a090c46b07f60ccc13c8a0d02f245544938a19068604845054a11942209e454b40a194e20cdc19a8e0105460284065497192ce0bbc5488337066a0aac15482ad08ca0b344b8501d954e478c80bd0170c5925c61fd897094ab433c02f87c91d0237744028099218229524b8c67f0cde174480e84351b99259e19b833520e922ce19a833312ce25c404088b2a06b032c3194e55807a0b24917492d868606244964a7b888a14d2177cab724422a4491a82ee94ab39c452a4a71807a3a32177c2ef14ad0f9e25b8ba885df28f41778a7b1caa29c402283e694e311b46ee8097035640d45385047858647aa81ac335067205cc2268fdc9cab28f41b0836315d700f48514a7b85de1ff45228aea879300bc1e44a71817e297622e8e0f11333cb40d142ef947a0bbc0b8812114ba22645068a7b114f10dc89d489988c23f72177c2ef147a0d7c1b1815103ba06b423688a701a2226481a879f1006430244cc17701c206b40a88961143202fc0d1889892c33f9c72a88ad886a44ca453c1ad0cf619bc19a833312c202fc45688ab0e0a229a522c46d218125864b08a7112b6282a4b0c1ad08da00e44b08a190b1e05ec28192330f4a20640fb8531025212748dc496195d6256e23681ad10e622c66ee87fd2181229e1d888b085df0d7c1b1815103ba229c177412180720482453c1ad114e0cdc19a833305720a8c189831712aa25841db895a914f0cd419988ad11560eb415c88a685df0d7c1b1815103ba290c0d68a39148a0bbc8038a2c85df37741778a498ffa403a51cc337066a411a177cddd0ffa1e0473185930b12292451c871f148a178c17786b8a46b48ac55b52339bba37644295231886a3c32917c337066617341274121833a0482916c6ef215d48ae19b8335057641ca914c2cd1d8547ae14391eaa44348845485227896e46e23b1c7631de5054e0a98448a4432adc85a8a2d216a106419b8335244148961dd81fca4470bac23f85ed0c961902910ca4505d63b0a8eac36106be0d541b191d482e306540b8453b833a14ea4abc51712ad487e02883e6a43b0ffc37689d2a43703447e241718a2205c27edce631fb61802003c007001a425234dc1870d350bbe21a82ee9e9344e45e842ef88b212bc09c8f4905dd481e3b88809094136ae6d185851b553aae0d58eaaa27342d489c52018b9a3d1289cc41917713a963778e47a2e639cc4028078883342d420c44719e761ff220cc4711bb50a5614a90b10832092a238d0b508e120ce2f18fa288e32f7421b80491c8e11c4419845b1e8a17347528bc1005a28f45208be5204e1ff440087ed1cce44e403184c1025212dc13692090576009474981a50f3317246f883a10f313a9622d8f450b92170c2e68041086e012425d8bc1005a28f45208b1524022fbc2c991b50ffa200440387ed1cce1ebc89c8063098204a425e886502ea2ec47528be7035e3dea752c47d1d49458e649909c90672f7421b8e4708e2486c35c87ff0ffa324c73187ed22261aa42ea8beb14762f9490385e3030e1bbc8b185330c0214dc15a84ff0a021a3c419521b90ea16ec25d8beb086e178c35c8fa30ffe0ad47318a3d14822f04300904f0dd6168c5f752198bc60ad47d1521788a215328e2c5cd08b63d12752c50b0b2e3a94285845f0966461409c86fd1f99458e2c786ef238a121289dc04900f21df47d95133893a2ea2723d0b51c8e2f7288ac435174d407e28b81d5203d391e05c8bb91c8e2c2a871c0dd1f75413e22c8ec7008619ac2dd85c70c022c5482748338ee220cc2e0509d8dca14da309c5a30df6117c89d85f10c253d262dd8f489fef143488a4e47886e012435c88011cce3ecc5d24de588fa3f5a6edc0b9161527a62318ff68fcb140c0bd87e492df06a43f4469b8dde14da06fc69b06a102e606f8eb1017120ae166896e87f30fe44f440b981be00d402880b905c208948b145d9806e10ec72340dfa16a290406f41c9908e3ee206fc05107ce02e402881c901bd07363e0860281bf037c05c8051006e0b848b1822b087607321f3c0371d1909b615d9132839b379422582e1084a108c1f38f08839310ec4154053806e10ec02940df817200dc02881cd21c60b84053909d0392070c0378ddb0452009c13680df0cfa176290ac64f1ef1484e2c9848aa42300dc21d814d00e1483e21a85bb1dd948360178183068603c2905ccef1f71076623e81d8a4130b847b651eb806a47aa903cbb90b1e2f92902c1791771480e29e861aa40312cc7424ff9822e07821f3c0510172029c15d913320560f9c00f8ff8a3ff004c11c4dbb8b1e36ea255c5911b35036625580d9020947f60238fb29dc30a1c01a82251dc23b9a85cc2df2171214e0d688532069098e131826706dd47ee7dd86829c2338447984f778d221c0225ec45f097a153437a8f76a3f31ee411851f78576186288fc50b0332447a8fac6ed1d9947ce3768536a3e311dc70a51ef835a40d28f6c6f10d05461e0da90069c67) (ReplayFast.packedGroup 6 0x2d436a8c1116aa48c481943079a62163c0259087060e30440588b550aea1ffc9188486860f06b48ae87a70f4a0a6e3cd8ddd10a50a6602891e8850312b424d41d98976447a025c04b1781055684b8d30811717cc042c5fb0ba1012e0258e071a76424c2058191193e140c03e8039011a0ab40428d47210e349420d82c10ff23512025c03d21260234045804b182234ec0428d47210e42d41608d191a8a178c8258e7302aa327c03e850320f21f5a0aac47d03aa255c14c80ac809734ec0428d472126012c731803d011a0ae41608d1922ee3512025c0851a8e1e040aa88550f96421c8498a9f1546076404c804d008e012c5aa80311fba023468c82ad0582351442290d1060e0f6c14041d9810a351c1698efb1a31055684390930136025c16980471a323f745aa408b810a351c849850b183233540459001032a1fa400e808f182205b40d581548117316c60c8cd5010a351c8498c9f0d0a06ac0458c1102aa00f40464155855a421c15c8d1905a6236a045cc1919aa424c5528aa108fa0764045808d003600c40558b55025e42d47eb886b1a3235141fd82b3117a0e2c44a408b88fa022c60c850b02aa11f4055850b053641ba0aac2ad0356327c0688cd52126014422b8b550bc200ac09790b5058234646a283fb03ea1e9c73180690f36445c8c481548d0b316c2859093007a02343428c1108fa21dc05646859832335434287d3886a43a2342cfe7159910fe6ee87fd0d71022e849817502fa060c0458c9f19aa00743424085a12602140ba843f1a762f04045840b003a316c0be8183193e3354342c1c7176d10fe0428bc102ea424c20583d38312316a042cd311782021468c847b21262a94550843f1a8a17b4163864b1e860f4c830443f810a346423d843f1b96352221fc47b087e1a1469d443f9a4a17fc5e0847b0a161bac57588050ffa201c3fa8ddd0f5e10fc66a83ff0b261d040fc87091d5510fe0428d19141210fc8f38c108d0b421c84986e90b1a122c3ff8c9321c214ca2e0c1d50af10f4e34b845713ce1b4c29c8700867b17b423d884e852f11ec3e940859782383c57784550a2a145c5e08abf19aa2bf464f90931c1a316c28984fb02ea2a9c69d8af9058235143778085052e211c40c8535093a0a7669489b8852f37746ec887f1e460e540d5882915ea3b0a042cd3b0582351437780852126383462d807d02ea421c5528aa31542008c14e8297045640dc3418c110d0a373c44388d111860b3c44b849d0d3a1a8429a88ef119a206419e8dd90f6a3c8c2f281b707a620dc2e048979372238c34f88cd074a03ac46c8207112d373e70f8e1b08512bf684982ad15f3023400f8f3095eb3044166914e8def421c3248d31223a352229cc5130a2a115423d87170c9214e430b863d0dee4032577c47b21263b2255fcaa7157e34ea553c47b154d12a62548a8495d734c484384891a4a10dc566ce7116a92afe5e08d310a3e07a4843909315523514160808f011a00e47d881a29553163c860916f0ffd2a9e8498ed48aeb34c45e08a9f1546349421b84670aea351c8d18cd5204e01f42338503083611243fe87ed222616bc21b90711002399c0248c930b1e3ecc0bd85330a621b2454bc48f0d1a481a2bac07d1a6234942338503083611242f08437009211f48498aa5154246446a28a910ffa20042ba8e6719aa3ecc62d8f45109f402c7c0457588d610dc3f690710982106c23e9093039e167c2ba8517193e3cec6a28bc101660b044274a9180f234922dbc1f90756470a2d6c919010222da132c2650b6e177224bc1ad200d095674d860682bf065c08e40d5844a035208ec0bd1c1d046635485ad04a902a608b8119015103fe08e815f01fe125a542c45920b529e605583eb015129de5dc8be514ab06145d245698ad2159c22b42838b9a010c12540db806a092c1c182831ba2036a525c45f0df614e2521c197019528b601d9050945706547024a2985724172511c04721c91fc63f8911294330cdc19a82b7054528460cc81411f2d055e3cd8156941b11747064a0b86c20d54149824694130bac89449e78bda416a482c46301663832123c337066600ec1648246885b17b422f905a827f0d841b18a090126282c5088a0b085a04fc53b442d9412282c5068abf120a11b403d80930142279c5778a191446290c19a80bd08ba309c5078175159a10b4542841b0f020344281844900d217842328aa7068600bc07c8a27893a38da50cca0b1412024c1b0836300ba28465758a4293cf282404989e720ce282c0508c2d1485241616682d31209283e22e818d184d28361b083631412024c4f383370672009c02d8a0b1fbe290a09fc9e7014204fc9134a0b92ce28f2504ca0914ae2bd44b38a0b066a11045144a0ba43e259c5028a2d21fa28aa504d22b15e9279e01e8a3c92e30b34885492f86862592050c0a11479241e19b83351f05241619b83351d862bf246dc3fb21ad235623f8dcf13ce02b2463c2ad11670cdc19a90729153013c90d4625857a054a2edc08d089e1192177c905010222a20a9c36106be0cdc19a82a3055217e417d4121886e3eca050c96705de2a4417e835f06aa1044538804506c20cdc19a89710bf2028402882fb05460af457c8121203a0b4c525412194aa0b4c52b40a185de0fec2fc84550bc20bf41b0835501420ab415e829b051a)) (q (ReplayFast.packedGroup 6 0x2a860c88f02908b11e442249db8b36276a507c0bd141d239606b88e4953f08948e342238b62088a379c01b0de51db60bf876c82b701f40ad443388f610ca548c6d908ad289e068817f14b522c623388b110b9282628b81d515a9279e0208141096e396a4edc50b20d90df66ee87ed06f9275e060819700723bf24d8c04f0e2e11ec321863d059a174c7b8490988ee01ec6ee87b5001a3ef2477c8e70b1205dc097890891c710347b548db8836464a468c46d1e65233621d8a1485371ffc14d87fc918700b413c8064912f118c90048958582186a446c7a30379222613c8af0910f163c015812f10d521de244877d1f6921be0168de11501202623f880890d7119c21b89b090ab178c8048fb88cfb19f42e848539f72399442e484f8b8e3ce241bc3950881202674185f905ea008c22b80ad02d63b0a401c47920051e463c887848ff318347ec47f3806e10ec03847e9803a3c4a3ebce4f09dd1dc61f687228e5b280439687358e6a1dc2396c72d13e11dc639d8a02861f0c3c1c4919c8e971fcc43746b5a18602621e9c46307a500a60148d308c4306147e14613809e3fba298c1b91e46375c80344bd962a12f2292c0b31831126e0ca82c7007a0242075c6fb196d00a60758b551ce203ac5aa90931e5a00a214ec58109fa10c2014c0291a8234ec2c084fd01d62d5462d8bc1144e0a74218c5311bf2200c82b43d3831a3ea214ed09302ea06147d48cd482ab38840cc8a1121be1492075c0291a82421c54887fd1bba1fb43ec80eb1a8a055466a8589053a327c03e8505035e3f942b28c110e12349420d8437086246f48c985d30bc2351c23f8d98853b055466a80eb1522200473387ff19262f0414e8d3b21d212bc21a91051a4a43fc62d429d9a8a00a48128d4082ab03ac6a28a910ffe398c64980291a82055464f8bc1031a094468c82b31db234ec2c086ef07a60a721f9c5bb137109460c680c11c1d05560758d4515221ff46ee87ff192600a46a08505178213b460880b31c1e30640ba8d3b0b020942075cbc11522201c3d787fd1bba00a46a09093154a2a840aa8d1901d634ec25789b90b92170c58a8e851a92161c1c5819b032a460c66a438b937215ec308854c81d72a443ff8c93005235042c083d3005235042c084fd007a2a443ff8c93175226e421a85c91a4a0e2c29880291a8213f454887ff19261604299868d0dca421c3fe87ed20e2130c26084310092106c8498a9f154647d43738d4901d6128440487710baa16bc6a390890c9241844448081110903ae0148d410b022a444008e670ffe03840158fb306a2018c66a812901d616a44eb84f3111a19243a590891a8e18844ed40e5805603921c5c1870312060466a838b18b50f4e0148d4109fa127425b83d30a610e2e64f81411cb5055616380291a823d3c7008cd5016a4424608404b895e184c2e485c3162a3a12014c0291a32012c0aa8c11016a2f020aacd310716055469d80291a32012c84383f316aa011c5e080c119aa256c7909027193e06ac40085172076399c24d43f38052346402580bf17810e2e5e08d310052346402580bf213105565e083f718b61f4c0148d19009602fc5aa802b018233540978d31210e3ed44d98e151cce164c0d588011a921ae438f8d46810b00dc77684230d3a0212014c02916aa0fcc7388d3a805300a40248d24805300a46a28d3107e634ec2858bc10096055423e80b319aa0e2c83787ff100217847318e67212e3ecc62d84bb1d0d055602e8d3107e634ec2858bc105fa012c60880cb02aa418c1698d4708f617e483743f38052012c5e083f319aa34c484380bd16aa02cc608804705fa1ad477c80991a8e0b342fc86f70ba61fc469246f788f6191c32087170cb5055602580bd02aa2d5235ac04b17820fcc66a8d31017a2d546ee87fd15210fce1f98d3089373ecc62d43f3805235148438aa887172f04025908701622d54698909709110c1e05d9138821b45040b7402997820fcc08680290096424c048830719aa02f40cb86b4860f04341c58d3b0006000402590870936327c7e28c11016a02c468c8b5500560c1c62d449b821a00a484983f301220e2c69d819118b600ac698849b16a91ad65aa802b18b50e2e1c583f385822f021c5c10d178240fc62d802b159904360259093021a34ec5e0838b016603040cd8c2d0d6a304468c8b550df635244f383fd1a8e0b4c77c87871d020c24156857a871734c466a838b00960fcc0ca819d193e316c37b8d49095e3b1237bd0870b260ffc37b87ab21151bde0fc81fd035a04bc60880b116a90fce66a8d31210e424c1f986fb1a921bdc2c983ff207e024462d803124262dbc5aa43f38a16424c1f946f799aa35241ff804b21260b1c18e89e70cb224da1c5c1750306316c0e3c0391f5504365e0838b19aa071c02580bd16aa02cc60880c11a32043462d86858072065c7d5410d993e011c84385f305821a143c087ff1df202646a382cd08f61bdc08686ba8d0b0344023807b0f3621fc1ca82a9043e41e400c41c78a2e071c0c6816d003a3eaa1c5c2c10af6061c698858f03d2147c02590870716316c0d1849b16aa04bc84b84871366201c60887af016a07f42bac3fb1a31126e02580bf1a3202c4608908721262a945508d25009e38dc7c38de91a8e22c46f5438b9a62012c84980390122064464f83071a32) (ReplayFast.packedGroup 6 0x1702861c3e107be02b21e6c10f079a1f5251cc2530fa91d5e3ab8a389673184459c50a38a86386a18cc3890632104a84cc2071da1425e1c483190821397e72f914684d318f41348642a12b116c2e686169dc73fac771509388b6108a845c46d0536122a416c59123e50f561ea882ca10f1acc8cd4ee98b1a3ba478a50798a06060415a91af0a6538662f6845f08fe429c58a81d090c721d470c8ec710c541d628786d30a9927e64fc89fb0e7627aa839cddd0bc61ed40068dea9fef3fdc896454b80fe152a837c64b20c10e461ad835703c90e3e1c7839109ed3b3615e82251d9a3a5a836c4450c0141a611482ed2055419e16085f308fe0bd481582a7004602bc0b58fd68eff09e4016877ea0a3118c01c8191219640dc065504d88ce10dc813504784a60c0c13f5041992611248268532a06f0b1c73c41bf84ca06fa810c58109fa40ba80ec43b0237167c08d47598b0213f43ac500d858621b2804ce110c31400e0c881c69faf17cc23184569f9b1aac276415789da06e428280d102ae1e02232c3a108c93dc621d80ca9eab009411591fa9d9b3d541274ec199263b32427cdcd109e2ea2757c5f308b6110411285cd008644ba6c6c43b08fa3632667cec109092e5e1668ac9858240aa55bc2bd1b9d2ac623182c11b9d1dfe0238a810efe37aa003c2d3108e214473980070fba1974402884506121cdc8074a57817e295a538d0ad20c61224294827304f61ff46ee809707ae043c6674a578346383a526c07b23b5035601f80d494730e3472449718dc2059c8344695806e096c74c4387810206a2092c695070d047e092811e918f1b64722861890f711ac88e47fb816a37f2365cfa708c217347a585f10a86440a1f9c49d07e519fe2f184790ff519be24e8e6e8c4b0cdc55b4339866a0ce428b8b9686c708244f84337866e28cc85a8a7108ba0d841b18fdd00b50cde31280a082a719fc19b866f055a054c32a467f918e0cda337c337147a2b7415680a101823802313c47d0b36073c757433795ba028419b86259dfe28f21e7d1b7015d001e23585e3108e1f7431388510cba377416988451bd6026c18490d1079e001c2af90db0d9621ea19bc33715ba04fc2ff86548bb7013c23982d30d690cde51c8625147a0d841aa8337066a0a4c55b8a1d15ba02842ed80b314ae011c236866f1f9a3dc2337c33309b9176e19a85db143a3f34014802d21522b22312c625147a3f5c90f8ac90cde28e4526466f866a0cdc23992290cfe19bc6ef8ddd0ffa25c42448435156e373482385d092e328e45584625947a400c31280bd01422b72312c625086a25c4804804f1591189604982fd06c20d548068625051d403603b8add02920282804d06315b9400e4838a569faf17fc325813f1561054e48381529f9b2a9c8ea4f71a4521ad27b5c17f0a693ba6677848a824715c41f781230e4a19e42654d2587ae043c3ea49898b923492039c05500e524fe66e8f6b19b5244e49d8ee9127d21de04582a687c70f8c392478b90ba37743c5452d80760222295c3e107be3dc2294c46d10ed099e7e6822904ce0a8a293c5290a5a14ac29389128a5326244c8852912313f3611480268a5b14b448a4f97806239e27c0ce5d12291b1e22d842887b7156c1ed86c69ee301440534e5d9236156c48043d59cba0f527b5c5850b023362799c5110a893c4e22592168bb700ec2ed498583120604621452d930a14b44c84f03889611342bc4ee98e722502759cbb103022f92755d20517611d7e35686af0ebd3a6e7438c97030233fa743c18702f2331202cc059014d096e12f825a9c9f02cc5064e4b829210ec03b41c99e760722717c5f90ded38860c28fee9c3b1ba47664e0da4161ae2702c50b03363afa6f9c03d08c23aca6f3c1951f55288e0d58a229bc306d48f845478976151a6ebc461058e43346e9c01f1e21291623681ad012e37743fe8a449b9f00c4058808c9b9706d44014a7988fe014417b807100e629e405490d89b3338ac31f49a585c61aea12dc25b004d176e15e85da8db31b643904879896e26922fed1ff01f1097612e82fa8bf7010c1128ee9056e17f422785fb1063385c10a86830d42093a3b7c32f06621dba0e8c47f1be5072e2c79021204d046e0a490bb05160a1408d81d1039643cc8cd8830823742ec0a480c3234e086c43c840300e2046c4184d49889e410211dc5f3054d08ce0168060800b08ec00282329a8f1b847984d458052358c13c8b809a8319a470e49d993b20e944f642559926398c12a4d3b9c960422698c1b5035a3322694c2c1207d34968058fcc9a3311b414d90e69a17398c3044cd58bda11ec7c04cb78bf22a12524d0951491327e0278b6e98b738bc27c4c199ba603ca608d20b201d21ae024886a9783234c54249d5896204e24e7c02502e5053603b807300aa05321b7c33307060dba4acc9d5139e15844ac49c9877e0ecc4e44a01825e46524e6c3a102211cd61d383bd076e2732396c72d14021cd44f94bb7809e3ef46ee87fd086a43aa5b7d0eb20623ef25aac41b009210dc8924afd807a0b047d58af99c02066c0654af5857240fa578cfbd20624152577c45d15d702c46134acd805a09e46f34abf88b20762553c279005123be0d788ee91c716a4471472d8e121cb224dc463093510660f48418954b12cc8df471180561c42551c58f1a15))) (q (q (ReplayFast.packedGroup 6 0x24fa673c5bb0c0511263ff82cd22e2112266ec29901962266231803111323eaa66dc87b0dda163474a443f887e343a1f5c3eb1ca20bea613cd470551297678d8ef2853342d414c845d227620224b1c45d03a214342878ff11be502a621e847f12c601440188f5d05ee382c21681e106b602a476d41639eba118c0e88163184d0a6689d9143213a0a6452e8e7119c9297670781751c020ab4673893f8dde10ec1424299a13a39c420d909d227638047078175055a450c52e8d0319b61bbc8b98847109a3cec6fc8c97053224fc8838cdc9a07450c89d909d14ba383c0ba913d1a060a6467f91770dde21346fc8d071a1313f42c085329a07106c70082ad192e01f48d48cfe94bb383c0ba8e01055a340c3778a5d0532342427e8581050a14cc21a91aca28f1bbc21a8284a28744ec01e8f5f1a19450603487b91e0d339e28184fd192e0a64673513b816242760488b48952720743c780f48ff31e6456442278be64022048cbb919d202443fc8a8f1526089c17e8437213a29c46035133a0b2341a3fccce901221fe45478a93044e10dc89c86b9180e2ee416a8cff1be616ec90c512f805a012420d87fd065e44b63fe86d10fda1aa488946b18d6247322a3c4610a8d1fe63fc8bb89c67488c13292088ff338cc6868ce9044e024423082c7007a40dc436903f1be6301c0ba849b192e170c05087f9152a313c0688fcd1a0e17cc30c86f51c223fc401284b88ff308b43fc80790ffa215c68384af027142a60ce8fe0a04705f40ab4e338122089c6748d0d08ba00b421b80a1058e21b4719906f1e8617b43258cff180e0f8c82c8a95067a341a719c2c710da119c21b8cff180e343c5498a8f05aa1222669c5c30c321bc4669488d88ba408c4dc42d580f600b4233843708361ffc3fe8ddd0fda377c803911320e242a416a862305ae044c13d84491faa2232669cff11e723eec8c280dd034527de8968d0e8da301ec016804908ce10dc20d87ff0ffa20046ee87ed1cce377c803911320e2019412c83d7022609ec3d987db0f46210c2eb85af0892422428181bc87c7012421b87fd1002394c6698e6708a211ec31b86d100ca09bc193874907c522363d98503111902465dc8029044e41ac67482270052010c80682c308ba02444fb8d0d05fa1fc435480790ffa106c6878e33033a064467f8f3b192d27de11380290586010c14a845d19d217347a58a151e8a139426689f7201a0bf4719c0790ffa37745478c07189e377c7199006a1eb373426f89b8a13b42d41134e33805609fa669c0491bba1fb42ac8e33222509fe3f88259086e42a4294837b04fd1ea63d481bc960b2c1437f47a98f461ea42624227844e337a2ccc50b0b31089e67490fd1772089c6748cd3213a01e43ff8e631a1a43d46f950fba07e12ec0ce824310e94276014805d1eea343a669ccd319bd3b762d6896c99a7334c87e8ce899a7089c75b8028844f2ee46748edd19be33a41138cd300ba00a47bacad32069334e03c87ff1cc633fc124cd0d22ee343a113cbb919d23b74124805d19a633a421b805d01422a540148e0b1f4e3d2c0658175093a089c3ac8d0699a717b42318cd31c160b242e68f4b01964254757847f0c921b4c795424999d2092476ec02d21f6337a66ac2c104eb26e424e84630af6186c0ba909c8493118c124802b00524804627424999d2028454a80290b9a3d2c7c38eaf094a0b2401e8463086e01e4854880104de399c13a8f75049246ec3508f391f261bc432c4a71808e11b40168a70925f482c244453986a20abc497422785923d2c2e686cb08ba010c2f68cd51dba3abc29c8f391c6a089c127512da27233a21c1c0d70082009a198c5f305550cbe19783310ed10d3e3508383069d09861308e2c9e173c2c77640fb833a40fc28880faa0f31bbc83c4427868617f20b6c49d084d03ee06b803902da23940f28eeb1e3d03d607d800301e9251e8188dca90bf0fa47d88e2a86970e0c120834a8e4b251c5488724879b0de41e6885e959b10dc566438784120e1a892c2af0051405e169901710b9180e2f180070c05447e0278562a23b0acc686511786ba0da420845218a421122881cb8d0dde2e021b5c35b06d5411e1f28440940300ac500463188aa18c21bbc377208d1b2e72a86ca9d5f118c8814879887621e24e4c3bd13910f6e39783da93630afc757475780724522348c6910ead1e6600f8f5e866b0cd43cc40db8666036a346c4731361127e346849e8a73113429c4fd188763f421c5c45907153d2601591169dc307a47a44edf856e3b82485c02d1dbd128e0bb890a82e305c4251510b8836464287fc187228510560dc8c9687030e041ee84149c130d6470450f3847e0a3a1a9c3530bad43963508350a1c30a941669062a1b7163c84547c38536430213fcd250f8609fa86cc01304614346137812900dd3b7623e8edc9313116c4c44033806602fc0c88088a19b0ad40144085889e0212730caa721511916171864488df11bc02781b5012e18f67df8e60887f10fc42e45dd84d238b431e44b989723eea145c33d08b61092135c26b0bb90a165d48dcd093a16ec8d78534829b02fc0a6828b050a374490849cf887600dc849845b1fa212d42528eed08a23fc41d089cf1399053601b843b02991e767318c930b1a1ba48e5879ca197150c79547058dae1c122e0c51708fa) (ReplayFast.packedGroup 6 0x163c23390271a321ffc3fe8b3d192637743f68ddf0ece0b34260829d1eda08ec2e1802507423ce419a412d858e21b42c78467083610dc024904d005a21ac3ff87fd100204bc098812d192637743f68e67222641c403286a904e615ec0ba871300f6410c5b7832f1f911c4e0ba8463058e119c20d8c3917f24144600807d0a06336c820864f1875146e087851b0daa2f9228dc10f0a362f92343c47b0da61dea309c463058e02d47bf451b88c60b1c04880a110da2bb45c08c310af610dc02485f307a246d46e0864f242a334c5b78db887a32e040248c310ffa20046ee8e67092e3ecc662905119090e165f38fb717610a762f98cd48517118c2f98dee821f0244087802905162f245f2877d0b1e116c585843b1e5a3bb42e48a77174a2f2401481a906a20fec15783431252247444d89270c1e032420b87530fd50a2e04883850062118c0148467014210ec71b8f2d1dda127425a84a50b860d441e886870516061c14e8d670c26305a14ec18708ce0284454829d0bda30cc6458af3009e486c3418cc90a361c4c4d6c6f11fe922a60c3858f082e16ac14e8c8b07f60d0c4e8428b85163edc52c8a7511522a0a343c03101620144840868687a300c45768d63190a0f441458183186236e42c4846e870b00f41c249a985ea0a9246ecfbf21fd1dee23d90a71bda115a271c6e50395075e097886a821f119c04880a1021e075c5f68bc917ca2904458858f006e116c21d8f2d173a43048498a770ffe127464987071e6e2ec45f3847d1fa1075e01484670836024405084630ef6163c4d48abb087638dc7968eed093a12d42528f8718ce170c8588ff1030a00bc2718c17009e3fbc6b382c10eda32ac1d0823b055200941148f6903ae0bea271ce37087602c402887f309c6134446e49a98b1e118c01480a1135222c480787ff100a324c740843b1c6e3bb424e84a50e0e0b045588a5918023fc41d091c1047526a6231802908ce106c0508afb087638dc7968eed096a12947c38c911fe200bc1608ab11872013c3b68ccd07420d4411d82a907f60abc1a189a70452448a3bdcdbf1ac62ac461885e990ba0b4c3c38e81219d043e014810f16162f243be8be4821f00a4233841b0ef6163c0878b611ada2ad455c8437209a00b43ff87fd10d6324c3f68129025e444c8388c670baa12dc3ab81871956140c56a87070a6617a454b410f8b1e00a401e877d171e403c40288071d021ebc2f982c11f563cbc0ba810f165e00a41a883fb055e0d0c4d689a713521d7432c410f943e286c2c780e1021d1df6826877d15991dee0148b811a8a358c566877b1d02432253cc2af06861bb41e543d1806202c453c4385a0ce032c7af42718eae0f441c290dc821f0fec86490cf20f607f413b82711a4a043c3ca813496231b9c2994ad580fa406a31dc2af07f6060c31d47a988761c5c56a8f030a2a144c7e3442f88f63faa135c43b1e5a12dc2258e6f1bf616cc13582611c4d0b5e2f1804f00f6119c20d86b908e2418c81087ff0ffa0b5c8858ddd0fda13fc803842f02261ea254ac43b02861fa47494a87859a174c717443383560b3421948c98b8e2c54764456d8bda014423f81d105ea20f40b58ec304ca1904323864907de15b4392443f9dbe0c9214ccaa31a0902465dc843f053202442308fdd16910a6621f8e71053122663dc83c8853310fc601803d2002325c70781750532024458887d308da226424487fd0bf2215c5428b46913302445a182991622013c21f87d3168233b45a546ab8d563d8a21fcc031df610fa346c43b1c6e4394464443f887e335c84e868d1132340c672468d887e335c6818a86887f302484e8299087e340c6708cff19be2a543464ce19a0610fc84e82991a023384672868c887f337c68385ff087d341e84e803118063d7c5438ce0852f193414b447188e21ae2681d09d00623d7c601cc03017e4272676c2d320c5300e6018299088739c4065406d80da3a5a0e6cf730ff9005e00b8443039a08d2675c43b0515339e0148c4f805e1db2601ccdf18060a640658c4f150e339667f8c091a1a2a5622e80a119ca10d46e68ba90b761a7488e86ef0c1239cc4029057094a2a540a28d0699cb11b422e84890ffe398c88e86ef0c1216ec7724a8f8ffa377487c4a87981210fc5438ced19d6339221fcc09223a10fc21a8dcd1a1e34345478ce699d7001c6754ce999de45da627cc030532032c6818ce908c63edc6a38435175233fc683849d096e13f42c08c4f086306242184d478532118c7db8c0719fe44cc3fe8ddd200e377c0d582cd01422a544e742758592173413a4d03980633a460480a1087e10d450a8dcd1752343c54a8029224a16ec2e184b71f0e3ce442e8c4f0f0200bc1a187b905820e8479a823898130a646034c038532032c6018cdf1133226464b829919fe140c3468d0319d51a3664b85031812060434684351a223432346c18108ce122434685f908ce12243fe8ddd0fda377c2a782cd0ba61bdc6834d1185661bbc1424c098a06340c604468d90ae1ff229ac5ed0d190df623384890ffe1ff46498e630a6a14cc1be86088d1b19243464cdda0821e02601c2990196337466f913d053234445438ced19ca33ac6018007a2ee0acc0034d11992e01f420d8cff0a0634446a3885d0f02442c6864d47a31e3022688c5031a22340e0c0893f8566)) (q (ReplayFast.packedGroup 6 0x5e4085482d95e6258a054c0b101511dfe23085f920b517a67d58c3683bb00e47d58b8c81eb03d4087846108ce02440ee804f15e200a419a803d21d212bc335875f086a04e42dd84890dca1ffc15a8d0a83bb02440ee80290bd21dfc7388b61227222a23bfc1dd0052119c158803d21d212bc33584350b7624ba2f8ce71167917a687e88a70bd244e457a8bf88bd3319c81f82ad106616ec43a41dd923a00a487e8d6d216a30e207ac10f012203d40ee8dc908c200a42f88b8d0bd220b22f8c04f086e1dfc6b58af5191e3f9c7d98e671002123466581950afe144470141dd821e03d404880a103ba00a44e786d50be22e44874849b086a2cf48da9031092d273e048891d0bd218620eec0f5012611842338091014210dc014802d139e0b1c81f85f3007a12bc24d857b1e523cbc0ee85c3090234c47eb8e15162a04bc53a49cf80ba024c57e477780d2242a07ac0f5012200a461b8dc922721ddc4a9ce7117191dde6b584370092230c3bb916c8c7710dc85f863a926b0fec1ff8d6e90db1b5458e466588c212f6285847d08ad03d6230809101420b0401484bd0df603d44548ab11442199207ac46105821bec05085f1207e10dc02480f50c76399c400848d0b122bcc332c4af1fee199231dc049086e2b347d98c66897b024425e886d12a6024425e87d31ce221b448e8935058240fc2f9846116c212343ff88050fc61fd431d86e5226121b605084af03b912f604880a1086e012407a886d097a22b42c985891b8d12f6024843708ce35bc8da87fd10021fb473390711f66130425e40f5858240fc6f281dd17f212747d9812f0686060c3ba806901e9254e2c98589186a2ac45c54935a16a2c7231dc93522f218ec59a4935965a2e2c1ff834303060abc1e541dd8b2e11843be8de5058217cc09c8b9f0dea3844012822b1f761a0c1b6836903ba469a3afce71170d18667388b608be3168c37d8461058e193c89f86190ebe17c42a249298a56425a436c2c7207e10dc024886d22722fe47d98e67100246d461d486d90da30e248ece71171d12f66f984af18ce2aec2e185c9033a12f2456d0bf118522a67388b1c8efb1bf44ea410f8122043c3be88a8845f1ba411791d08cdf16ec337411995522f22087c10f02322f92454c10f02322faa3bec4670ef9226e233841b1fba305c65580b100a245547418d6c83d7119c5544119823207ac23380910efb00a415a86638dde163c86087ff1926398c777411983d60464048866308ba1df4416cfdd1ad5205e0a28fef1b891df63b3845d009e22c46e48ccb1f6237148c38b6f0f0210d471b83e719261274647877b830a3cda3b3c58f1a3222b424b8fed0e0d1d4e7d88dc48e271ffc4038c9300d21ebc29b922501e9198e0f5811908ce02440148c3715de05d405c8d6b00a202c42c78031218220144038e810f5e0fec86490d103f907ae08c809103d600a46de845d0cc63f746b1466395d2013c1588af11b72180c6df85f908f63ec422b8cc509f6125c0d687810f363c647968c848c070b4c301920f20c514067ef8d1687c711ec7648feb1bed0f2601782af07c507ae08c8031012230c405880b900a2358c7008e830caa0fec46b852b1da2425c037416180260f2208cc467012200a4331858f0232013c0f58b8d148a2cf422e803d056a2aa45b08fe102c22e3c80784ff99de138a0b0c2b9009e3ec478889a5170e09940b081b5223e2dbc215895282330244014846702322e3458e90b5088f2aa45b041198122106c21b8049209a1df401687ff0ffa200473187ed1cce444c032871309c6324c2c782b50dde061c2488255088e140427f85bd065e0462389cc37216a35aa331c029012236f45c0866318620cd619a80788cc72e04014802d1cc242d46b1451ba30e3fb481241eba09a1ff46ee8ddf0fda444c12c86a9086e119c83888011cce1ffc6498f21036206cc0278b6f00f6163c20d802d15023ed4197827b03d63f22271c2b522e912463778934884f06447f043e38306109a19ac437009e2dbc016807b08ce106c3fe88011bba1fb41978e671bbe42cc821911320e22a04354825904f61f6c4218817098a198c24888db0bad09fe0978de0825b013c35c87fd20c6377413f9006821f0244087851b066a04b21c2c03708b610ec7969093174a29dc24e921b1fde0e1219ac03708b602e436a8b9d009e29042c78467014210ec7969093174a29dc24e8f8724362ec419a83e30f02324c29b86e523ed0f8e52090071bbe06ac16689ce866b1274233864f21822fbc3ff8c9310590a7600e9014825b024428d858f021e04b40148b0b005a10dc024904d10d61ff4094812f0fda2e9488985d308b63d1414e8bed0bda192c9118b9d16de394c23d8be6853b12dc21b8467209a1ff43f69071098201245209139173a3c848198b6f03562ec45f38f4701ae0aec19a8e92826305d424e843509c504b623182c70122163c233841b014204b432586131e8604c45108b1d0af60cf403d8175170e13f466e91868263118c1638f430052192c83086970dca028430985ed209a00b41f187ff0af6170c64981750d0e470c619412d88c60b1c048858f08ce0284014886d025a2e3c5108b1d1c0215ec0278175026210d46e68ba91e1a170c24e8f87165e3ce490d8b3d07420a9c16683171bbe18648b187808263013c163857b1442) (ReplayFast.packedGroup 6 0x1ffc6498e63021e2f242fa8ee6821f163c80787fd1bba377c166807b0ffe442c27d87ed1926013c4588a4508ce02845e48a4117622c2c2fd843720e2037408784c10501073604882eb009e0cd42c78a45079e0734807410f8b1e119c21b88a720e229d426085fb021e1a6a223cb3d114e31221e8c8a718cd0f3e22e8467199a2aa46b69119145a02fc0c88b8f110e324219ac2eb1b7e0cd466284971bba1ff435c8079086a2e041f38a57202e358a19ac45d202e358c88c8a2d017e06445c088a719090bae2338c3104eb163c86081cd8ffe324c73181cb8a1e0fcc34d410f81ba4792054c09f0096119c04880a917d62f945ce8a15086a073481340a981221174054810f1b9230dc02787671162332c6b59119017e28b45c68191209a323c4008e670241043e2338fa70b9a28547a58175086a12740e586e50be63aba054cdbd1c160b242e68a15087610d457680910142032c1e8888d236a193c6e0409f80960244087809f0152163c13a8bed201e1ffc649902517cd09d6025810f013e1c1c04880a90096043c04f82ea8153012c0878be5013f119c04883350b1e027c13a900f0ffe324c054427581220cd404f900d08ce2aa46b640a9a04a40345548d66813f024419a84670142117404f80a9156e2e3204fd00d01220cd42c780a1009241343ff8801100e324c73387af024209d46b58dc5191e027c8b08cca813f089415e803b0322035c04f852c866b02441e7900d066a1174223433588ba229c19a409f9766009c226809f1c250f3e0488dbd1b72118c705858901622e0421b8049091a20042e68f451cce04846424119a22e1d92087c04b08ce024408783cf0ebe2fb477081188ebf012c0878be4879f012c08783cf0e0f2fac379c8cd16150f3e048804b021e2f94175c049209a2004733812117d647145d2410f88ba043c04883cf05d6111e55b8b8085d71fec23386f305d6111a379c7fb0126119c8808aa911362d821e7c7fb08ce10dc03c88a70ffe1ff46498e630fda41c426083350b1e0f3c2fac5bb0a1f1bbc8368490879f079c7a290f5093a407c3838c48866b36fc6b18c850bc63d142dd82b31f450bae5758ffb0345043e23e84670122028422e82eb021e02a457b8d8d171902a67058fa7142a3d2c2e680b102ea10d424e84a5096a28840e58f9501510bae024847d021e41343ff88011926399c09082eb0b1e09d2175c47d15ee323c25b91851fd6085213acf4b04ea12dc53a8f86821f00ec6de8aed05923d2c2e68295094a3e1c25a917f1eb6115a054c6e51d5d012e048810f015203d402585ff0052186487e8bc905d60cd45ce42eb805218640168437095e119c20d847f05d60f3c5f3858921d621ac3fe8129025e1fb43ec8ba52226010443285d3176206bc28291370aca17848b343cf88fe12bc22c850b0b2e04e45428e030bea3f6443a866b00360f3a1c5c47f08b23b52025c0a100520e2c5f58a41173a12bc30c8437005a10b45f38589036a461c6f090530f0a04a4097827917921eac5d2864b0082012c4328bef07fe3aac0fc438b97d6290422f842d0c3207445f3850d0a1e14447f88bb110ea23bc5d240f58152043c04880f500520e2c19a861887172fb40148b9d1dc2186487e8bc881eb02a45f5810f015203d40498091095e39c430c80c50716164c2c48bef1d8a2f9a1c5c437095e117c64f8be70b2e04e476286f517de46d447488011c76399c43a91fd174903d608780a901ea00a40548b9d021e02a41c5863b886e18667388b0a8717043c0548bed22722f240488be71ce216245858049115903d65ce8de517d502a608780a901e9042e2f68f568153118405485ff02161dfc1c581950a2200f4257866b1c061534309cd410c250e2e23380911a62401c6ee87fd21d210d4244410b812202a42ff846100521dfc085838b0ebe22a423f803d1ce243a4257866b165e10d487587ff0f36239c59e81950a22153422b85f51fb10e2e08585ff007a12bc3358d410bfe11841c581950a222e7c2a686138b462eba1c5c02d21fa184c1c5858910d604bc85a8bf887170124664838b1915184e6338cab11de359a1c5c1210f1a242a085c46108ce12cc703819d207e441473890e910ea16ec085875f163a2cf405a81dd0c31042e21a82ad21fa00b401c8fe11956359c0bc90eb02161ffa0eec58909162b5c8b040a9812202a40ee838b191e00a40178e7121d212bc5c6843512c204bc6658de1173e165c6e2438b885a0e2c309875e871710b4050838b0c272edc874438b99162bcc01e84af0d8e170c4b085c9162a33240ca838a863f060c8ab41dd815202440ee8d2912a5077604983f7096644140ef903f033a381c02e80cb058e0c7c66581ad02f22432054c1dd12a602a4309886c8153028445480a91442258a0eec0910052077421b80490c7620b461b8c8f1d3a3ecc37987750eee332a416c42d0c262fe46eb8c3311de300231dc049086e024401481dd08ce18ec6b588c30ee61fb483884c1007a12bc3358d41105a37142c488ac905b1184285859702723c745d7463b80ba0244050842d0c76032c6198bf91c1e23bc0ca8c008c7710b441685890c750776497891d033a22a461281dc923b10dc024891c925f06747038039016a40dc61b491d805a40fc15684b3220a0fdc0ce8039012234a46b58dc5199621d446185bb0eea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4014802f17022a045aa85f50ee5088e01e845d0382043c6328b2b190e26c42f982c11ebe3eac62b8f2f016605d413c8acd055e2fdc2ed877310ae1d4c6448c830b761422095c279159a0abc367406380f21ffc3fe88010fe200643f68e6720e2018c09585b104ae01f420d82230f62204c42185d70bc6442c8d98507098907060e0809e8bc30e544d241c19dfe07020f5c395047507060e081eb013e17843518caa8bc3119c35189b1057a38040598ccb1802013c8318489059a1ffc4ba8e630bc2412a351c46708361a8c3cd90b715a9075e015858f03ad1a362c7809086fb00bc0c482af0686436415783431e0d07060f5809f03820df43b6809f017a043c346476d99561db422e841b1ad6305c23880b3101235b23b6c02908362ae455a8b611ad611c4538468d805218ce1a1868c86fb070404f81eb195600f4233802906fa221c60b437d8836013c01785f305821db20e0c09f06fa18cc0e087ef08ba00f440680b3011a0ab44048841166e32847528ca2908343f459e480d97f643f458747ef8bb23002319c37d013e07ac0e086330bb205fc281893f186d18ce014845d021e18cc059880906861954465869f86a212d434f89b8838307ac1be809f007a0704014803d110e18ca367c34322821dd2319c02f1cc22c721bec09f0c661b3c3f78ccb009e33b4666846709121ff43f6854f0ba6013c83182cd017a3804156811d02ea33b42fc86f719921bbc27e837c888b0624377904b088a0df23f7c86b16790d4e2f283528d9f027c7b0863303d600a459e802f21d918ce0278ced013e07ac36780bd21de18cc6e486cf017a14c48778633021e17e440687810fde377c2a782cd0ba61bdc34683431a852036281817f021e324c3cd887f1c6e1a3424e90768d9f203431986cf0eea2102367c633009e33b4233841b0f362b5443f86cf0bd61dcc420cb8d111200a2319c17f0a62140c0278ced08ce106c319480d809e119c20d86bf8be60b0467345eb9bba1fb46ef854f059e16bc2eb87ad0bd518ce24490630ffe1ff41678c930f362b543f68f230bca153c27785d71082203435f8e8a889302f431941eb83d61124087809f17f2223605986328893043c624804f00f6119c20d85030912112483141eb83d6027a437cbf1159a2c320f5c1eb10de3d84087841b105a312405e847108ba2fe44048c9090df043c4378c66910f02cc7af486f821e119c59784891002399c566802890db11743d1c0b3101107ae04f804f021e106c3d1877710da119c244810f18ce1ff43f6854f0ba637746ef82cd0ffe1ddc2ff810f08ce106c0f5886f1c5e312a437c5ff15aa178437b8c9083d7401c087886f18b2311c15785030dde07aa437c10f09fa06e461e811d055e1bbc0ba837c8f4707a43d1486d88e2418c1698c3e90d743f401447a38402043c23387a309121fc43fe86a91bba3be46288a6105a91e8e233848900f644bc01441bda00e377c2a784ef07ae096408981bd20921e8a432c0bd1c1520ce1128226905b043c6474817821e32123ccc10f17f11aae02786aa8f1b043c633477f821e3d7c6434777821e3d846474201821e2cba0e0c0bd1ebd043e087915b0eed040e01c8eb91d9e441406b8511207e06747038039185a07041008103057a3bac7c7802706b2016a3bbc10f08c206743bb810f033a11845d98039021e3ae43b347779766012a3b3c46103b307645528e6d23311d7e16085f30f3240223a9cacd04f20abc3b9886f0beb377410f8b971bbd173e35482d4821f043c21a83e6821f043c4eb809e821f043c04f81970b9e3f8c01445cf9c9e057c60b90fd1639143e17189a5142618fa284c5090c35043e087809f032e11740af902d1702358c87e8bb30051043e04f815f013e065c01c810f013e143c2e78029032e3f8a2e7c1970072173c5b08d6b15722ad422e8f450af616ec156883314e1173e23385cf09121ff44008ddd1cce21744448b8e8b9f07a4233861f0b9e122430f807b0ffa44bc6ee87ed170e377c543854e8b9f07a4027807b20b21ff48978ddd1ec612dc0a08e5b167914d615e80288a1f1a1404f45098a6a10bc380448da25e41621f1d0a520b10f3e7318f151e0a1e721c2c6ef2396412a175c2eb0f010cd68c08bb285ff10dc67486b885d7398c8bb41eb83020df2087c0c11df902a617f89c6813f012c048809f0152043c098906b08ce2f240f585cd05d507ae5e4846703d62e74027838505d72aa45f541eb88ce163c21d8e6f096e285424e8a7717d64234245850309fa1ffc5d88be7192628247ff8bee8263043c025809f015202445858049209a20047338121174a47145f581eb20d62f22087c04b013e2f94054c10f012204c4054428188ba3ec2098ca8f0b1e119c24540a9a0d6024408780a908ce2aa45698c16821f0244050810f009e117409884351b9a2ea42e385cf15da2bc41f18db88263043c02790c720c5043e5698c308153119c04880a10152013c098845d0ece043c57b8ccb030e0a0421a8dcd1752173c24e84a5102d0a063b38467021e332c22e804f16de1d4a0e6c5171e4904c60498dbd1c1628542848f708153119c04880a915a630dc087c5ed1f4e173450a8f4b02623aba054cc3108ba11fc6de85ed05923e9c2e68f4b1d5e425436986492195027e0258091013e02a40e68b9d17ca163c5f688b1201e) (ReplayFast.packedGroup 6 0x6407b8c0f0d7a027a072c537077e03e2071c0f70032027c071818d0d7a00f42f440e381ee063470780c1141e1af4072802901c6088459040e581ee06342bd82ad141e1af401e845d021e119c0728b0d09121ffc64983cf1646205458d858109fa1bbc0c4853281cb03dc35e818d1c1e030401480e3a1fa305a00cc019013d022616a86b88033006407b804f031a030415c905d0112113c00f90e0803300640e0812101c6358c0f4804f00f6106c072802d1ada1ae43fe87f1065e173a072c2d71a39038e00c81c11ac6187c07b81e900f600a489791a120b235bc40a8d668033070409080f7031a013c08790fd19da15ec15680191a7e04ac62f401988ba01e43fe87ed09de377480381130fe21aa4027906305a20b3c4008e6719da43f407b810f0836006454e8c571f6200ac69c8a810aba293413e8352803303dc0c6857b055a01e43fe8ddd0fda13bc3f886a9009e418c16788011cce1ffc7318c9321fa33b40f4807b02a2043c20d81bd0b02422426185e50bce175c41d876b03ea00ac07285290032038c3ac41f594be07b437783850d1e18220e0c12101ee06340e08a0f0af62d345ae82ad03ea2d94110c4ff0d71080673184e283eb043c59380f708ce187c0fa84870ffe1ff46ee87ed1bbe401c2a783d704b20b643e387ad0dde0624726825483eb16342c08d6f102a2d7a0e0c0f7141e04845c080f7031a15ec1568a0f040204ae23384890ffe398c0278ced0889048609080f7031a07040958fad1ad504ae0f480f702a204ac027807b19da352c6e18acd225e1dcc82c8ddd0fda06f20e0c12101ee063401e8a0f0382013c7d68ced172504ae07b818d1f59048630f80f7031a07a4090845d007a15ec1568fb11f5604ac6b48d6515822af40fa8d1a825736f401e845d021e08840c4802900562b3413c834302561dd400991f8844301ec62e848d191907d63689058824303dc0c6803d141e04840e0cfab16c5048607b8a0f007a117430f818d00f6043c233841b1f623eac5c48b83166206242c0905909fa1ffc3fe87b519262c442f540f7844200ec0e080f71b6e02440fa805d0242043c22341f5844204840e0846103ea03da110c04b01ee349c0e041f59bfa02fc59e41dd84ca143a07bc0f7195604860e0812103ea088c11081dd114e11843fd8798844707d409080f7021e0f420fac1f503ba04840e0846104421fec6fe80bf163907d609081f5221e077407b81c108c2088c15e833f1b9e305a19fcb1307462d7a111c121044307a402541f581ee07040878e71164d07760908467092e3774571412183821184048819b1452070407b81210122149460b41218242070404880f703ba38146b341dd81a2088a090c1c10122066c2308a290f1a03de0e080f703ba024445385f1024203dc0ee81c108ce12244028e8101221ff46ee84971ce2012c7638091114e17fc17e810f07f640e4159826f03ea2c720eec10f1892119c09084890ffa37744028e8101ee02440e0849708ce043c048804b03ba3b1c2ff82fd07f640e4159826f206a07d615e8ad309ba195471e89b683bb2fe40ee862d016201444158c8a824303dc04882fd03820de4110833f07f60704024809108ce20b4097812103061dcc3bc87ed0f5641c40fe81f5098215fc2c481ab199637144b09045186d0de607b81c104420bf44a9833f807a11847d38f4b0b9a0b24365853f0a863ca435686af222e18542f687610cb1088607b804a836f17b490181d081ef0704230819b01ee06dc5d990fd021e30f40158e60836f03dc0e0852508ce131424488011cce066c6168461021e018c0db8bb310dd06de26280f700c6119c24487fd0fda41c426090fd009237740e0819b08c2043c676900709da06ac5d98c5f192a316207bc1c1185a2cf40cd846117661184616819b0a4a15ec156803d021e2c7403e846709121ff43f68ddd100a3a043ff87b900d2201c20d804f20c633b4803854f09de3d8c16782d1035606dc260850101a203dc5ac8c9516a503de354802f0ed21dbc11085d710861f6c19f8277000a0c342dd83790852127407b4501966632545964063a1fa018a262c501199613140e045018382066c2308bb3007a04fc230810f098a323c068817d0a0204ac014450182fa03442928c2d16ae2c7c512802f06861aac5c489db093a12a407c878b172513162928c2d05fa2bf2111c17d0d55070604f8223017a380415e81c10446141c2808507044602f470081c1098a0af464e44c5844602f470082bd021e070411184c50a0e142406880bd1c020ab408e817508ba14e42ec8c0e8a732a7423384890ffa1fb46ee82fd0bfe013c30186ab1bbe153c69f8a871a71142605e8e01057a315a283c5070382205a262c2230382131405e8e0105820af469e44c5898a141e111822d017a043c31944c5844602f401e81c10efd088e77f81c1198a070411184c50a0e1424031c02b0092034403e84670836018a284c46716ba2d4415e84891c021ff40598ddd1632377c42e82cd1dae2e12283cb8121fa358a262c10f18ca2cac87e804918ae0af470080b317ee418c67682cd1dae3222111ceff0382043c1118cc71952311401e89b10be60b0464e8f2f0522351429c425786a22592111c22304ae07046de425781a200f422e81c113623d7c7d580b302ea095c60a8c0f02562c6212bcd4501a2)) (q (ReplayFast.packedGroup 6 0x2f9451d8a3f086e07a4044415b8032021417e804b0c4a05541738b9d147628fc01481c5086e29c400c804b02aa142c2cd84af08b2151437290f1010a0bf43128a4102b62fac3be86f5057617cc7aa8e1082b707148668e4682ab00645f38a3b147e00a40e28437009607a40aa815b17ca416416a822282b700645f38155038a012c22c90f11762024c0ec9023174905560e28029005a00640248437009602145ce80bb02aa2f9482c858109fa1ffc4008e6700ca056c5f688711d420be417b847f0386008c322415b84de398c05d801914820bf4312841b05c2056c5f582bb241241a419280230812426a0add15303ea220c2d48bee82ab012c04280bb038a00a40168019009210dc20d845902aa20245f64155817643c40aa8bb1174a01f428280d122a62fac0be82e1057617cc0ad40f981a205f407c422380f610dc246422180f610dc233841b0fe201e43fe8ddd0fda377c80390710c46155c2ae902e83eb08bc8ec40ab857602aa0e2c0850032376c0fa804b010a00645858beb173a116c061803714820bf43128e710876014c08d81491e1a2f94776909317ce1fa45d285c90b863ce42988bb1038a0e7c7b441f5810a00646ed81f48427062c5d241f5803207d421d8b0a83eb021417e804b0c4a00640e48b0b173a030c0a490bb023601ec8eb8be7010a012c00c8a4100a6106c5f284fd0b0229245f682e9080605240618ec316d242ac1cd831b042609ac0d341ed82ea06040c48b031d222c020e4c0190c31014e17e862500a506ee0d4889e815702ec136920905c2008c05580a7224e070c7cd414b85760e7443b4085803202145e4413ba11244aa07bc14b0276294a042c085005239c400c80f6824f00645f640858052012c00c81270052021400c846708362e745f68a41147a2f9403d804f10ba1e046ee8ced0f361ff421a843710f6403c82b8b0b17de2f9c01b81bb17d6116c78685f321263bb45d284a520163fc437887150dc60e541d0887f176106ee73182b10bc614848b941519cc6324c377904b031229ea042c0850032012c5ce80291792049e2ec80f7a1fa2c2a076c1cf0bf220f401182cb135102160148085003218645e4802d1cc1039e38b81c8810b00645e4801917ca03dc00c8085027e2fac0738be7006e290467540e7803200dc5f5845b0c3e13f42c080e7086a3c342118ba5093a10c2073c58109fa013c03d84670836121c1f187ff100a1ff44008c930f721fd46ee87ed0132401c2a784ef059e0b440dd85eb0d5216bc2b084c30cbe198436485d70a5e14cc41d88431072202c3fb87db10ce12842df80ed01d203bc07387690ed609dc00283010e821adc1bf4085809603dc027801908ce17fc0a884350052290451e8085056200dc0a481c117de16a40b68be7102a1c5c5d8850303921f2440c81ed059a0bcc35a830904de0fc409386c310f213e43b08ba5093a1b947b541ed8dee099488841c9809e37743f680990866401a0b6c58120ae1ffc6498e630dde0e140b686088383163424587ff1dd21e740b6c5bb02d905462ff804f00f6187c00c84670912418c3ff87fd059a0b3c16887b91bba1fb4803854f09de174c3548113005228ec2fc86f717ce0f8c26185e50bce175c41d8843056207b43ed83410b7a09dc00240f781ee04c600c8b0a813f07a404f40f7803221ac5e440f59ba63f8200cc0f5003200f409882c322b21f4c07b4131803203d4693804a824312bc70185a3160a153207ac0f5086a43a400c40f5803203dc0ca84611766048400c81310a4a03d2098c1311ce20062090c0191ce2006407b81951c1e144423081210d9a032a090c019024203da098c01901ee043e0ca8511021d04860ca8ed8821f383c75f80ca81c70894711844102ca0e6c060c02700aa0bea00cc0e30182006404f844903810306060809f0892006206ec0dd02e50306060801901c610d421b8a151719030600c80c10892027a060c13108ba006408780c11bf9043e00c845d021e038c21a84371b9a2ea45978a21143a2d842dd85c7056606f479c850309fa2cf45c386bd085e2c744298b8e8033006421a8ba9093a37342dd8121013e043c0e4811d017a283c0ba8e01055a3214662802901a200bc725834302a1072600c8121038310dc5c04121813e3bfc090412b89fa160474a9056824304ac00c809f024202f470082ad086a2ea46e6845d1f5205d4507849d0b761ddc01482c1005e332c1a180d11c96054607c826f0f261efc002412b821e006421a8ba91b9a1a7404f812106a202f42ff812b0dde00a470f90ae825711747d48175141e043c6338435021e31242818d108243006421a803d013e10dc090812b163a02cc7af8b8c8257043c20d812b02a22d846e685bb08ba0acc0e087a303ea072459e41c183822c3a0a8c151164d04ae35e8b1c8243006404f8437021e119c0908b2f0256013c20d8b8d0d7e2cf2095c18d0af60b045c64121803210dc5b0812b0bfe006421a8437024205d41599103167a140c1424121803210d421b810f02a22ea40908dcc83eb2cfc0e0c503037b06246884151964a140c0c08d108257043c00c8435086e027c6e68ba9031a2cbc090c5ff0d3a0d4401491031c3e24b2071c01901ee027c0c68fe2803303dc04f825101ee027c35e80e3003204845078b188243006407b809f0d7a038c60a90fd01c6) (ReplayFast.packedGroup 6 0x2e8c0588162825b00646ce8221025a18940e4804f08e6006411781f50c96090412a8bdd197a36941638f4f03723a6c109425588b63d142f6847b214e177438e91851fe10906049801917ba3d3c828422f9f960886096862508b6072402780191aba2b7c63d8bdd0daa0b1c7a78b791e8633d4097833d0c42369210bc1b914b9084e2f08a5c83eb04b40f3c0191ab9054622d85ed1e5e054430b41c9825a00646ae8e33185504b600c812d1b39062e22d85ed0b9a3d2c22082bf0c2e186c36b86491e5504b622d812d009e11cc04982fd0bda006420d8131007a072401482c11f563d7c0c58cbd189e079c63d418b82ea3edc0c68da5031633d20f3cf2d1485072609888970bda0b240218f2f0b9a3b320e2c45b0ad904b62ff812c83270cec1e5418b8b0a11ba0b6c0d7004d055603487b906f9036e01b85cd13620afc11284410736036a096c12d02aa00646d6413b82762de20b4c935232e33620aad0670261054630d86490da61c0209dcaa71ab904c600c8bdc825b0064615412786ca38b472140d9833205040218459097603642d283671d7641d410a4113a17237441c1409f887612dc74980631cde090414e4079886a2852031c4b70286041a025c5ed08be37a40984019824e012c09681130bc6027c22c806300322c2c0a8816900f221d425d87ff0b763f6a096ce71013d012e00c8b9d003204b4025806303d204ea025c1270226178c00c812d0bfe027c22c806303d2012c20d8e71095e2e9c06681e70caa10d447085bb2162221435c88f122a61ffc0b48a3b147e175473180e10c02127c3728ad11761044e089809e827744e45f64127824e04b604f8063003204b409d8151809e2f9c31d8b6e8277027c025911500322904096809f00963b1c03181e90142119c0aa8bef24261ff46ee87ed092e13bc5d884c102a104b600c804b00c607a404f813b173a05b48358459025905b61c5809e82d32e944538b0a82a3142c22c814509523c9a096c12d019a202209dc09f00c604ec00c842d009e2bc45f3413b809600647b38b9c826300fc22f851103263b3c0e888e503ca089478f409f813e018a096c0b900a200d4112828909ae009c0b4834481b7036c127410b942a137c7a5406380c6012c835812c81cf117c324810a80c7018c09880e7025a024403c87fd1bba401c0d584370fda13bc2608c9500322f9c03c87fd1bba13b40488019027504c60e480e680c705440988019173a039c0968091120e43c42d28437009600645208bc91762218c0318ba482a3039c096845900963b1c02180191ce212bc5038a0515fe19ac23f88c88263039c089c04b00323adc5f540e780322f9400c81310126039c02e80c7179210dc027812d0122012c00c846702a2418c03c87f1059a0b3c16887ff100a1ff44008e630fc63a046ee87ed1cce401c838811303561aa430f85f905b625d41ca82ad031642b4033830d02da00ac1e685a906560f0c523418b8d5209f451d87db234a210c726416d80ce2b0c1864151825a024402580190bf22fac112804308b617347a589b1057e11047a284b50742040430d824f069a238c79540e780322f2400c8be5031604c409680910032119c0a88b0b174a17e425b91211cde3acc2dd86ef056604ac8d28ee917ce211c5f7859f01cd054600c8467038a10d458582b302a207045f74151812216a400c8a41147a04b402582b302a205b43c08be7200e06ac3d441ed86021d020e2c46709121ff43f6854f0ba61ffc649804f20c60b342ff812d012200642fc86f702a22c2437781ed1a11062e00c8707009504c60e2813100322f9400c8b9d025a11fc2ff80910096006403c87f10ffe174c6498a3d1482135c2fc82f503160d1437b86470c82070c1cd86ef17ce38ac3a880f71a1216a40ba8216838b00640e28b9c82a3398c0a8866f234904c600c813117d5062e23f918a826300640fa8b9c825b00645f6822f0122012c00c81310426062c5ce91150096084c00c813105fa04b458582870186013c83182cd056e103c194412d803228ec51f804b045a10dc110812d17ce00ac55f8ba48317006405c8beb1616178c0c542138262012c00c8213173a2f24027911519d9084e098801917d6178c30c818b8032119c20d843700f21ff43f69071098239ec5f391b3027743c45d841318096006412a82fd04b22e745f58be5042604c4780804b050e030c00c841b00f6178c09d8be7009e418c23882cd17620adc0c5843e8427006420d807b0bc604ec5f38a3b147e012c1168437025a11c401582131761096600c804b083602e45f58be5161610dc23888251761095600c8259009e09546f58beb05d62f9212cc25900322e7212cc0190bb204c45f58be505fe2f22117c12703ea012c00c822f04b2095452082c50bfe04fc22d80430b9a3d2c14a82231f0e3ce430d86d7088109660248437003233b45ce425580322f22117c04b00321bca111c5ef22fd07d60e280191482012c2e6805d044a0afc79e8e2305e20bb40218283049e0dac1b741c581221764098415b88b63b920aac71f0b3206ac26087d7200d021622f85ed0c960b8c15d8f79205641bc525869704ca08ac042408983863b2a042c2e3134a1a1c6cc404b810a012c0e2802902aa056c00c8be5147610dc17e862503d2119c1738b9d011244b4244408980320bf431282e7173a))) (q (q (ReplayFast.packedGroup 6 0xc7e23c8fe4863b06d48848fbf00d50c6e36c87210db6115a141cf69004a0a0a182c9fd231a391417689f8860700646c3430180322f0a17fc291027622d212bc25717b50bce6d880191b250976823825c85db1c9c39083570cd23922174c59d22f909ae263826a85b723a4479873311ed0b3e15f8832858b1a0416742838cf20b12135c47d0505007600e826a813f050c04f42d988aa309a16bc64d0e31088e2e2822285ab010c41842d180f641ca167c67509710b1633889cc8533012c37b428980aa1a52142c07b0cfd062e50c85fa8097062c02540a9860a02a44bc4283839e3bd213ec09119c5062e75b818a84d7126412cc11f0995025604a825904d612ac6794095812a36ac67d426b8b16160c67842598b262a8c2c38cfc84af2eb45ec8ba3144e2e6a12ac58117d1091e4fe89fb0e6227aa07ec0fd003a457a109c8f511e61cec46b418f8426063a122cba503122f92120c937122e0c0c492423787660ef44f04235938226fc39d89b484430fbc392421384260eb43174213918a0edc4674199833227644f2419983320eec1d889e08333272c1d589d0825b089415f824e822b2f640c48ba281f703ec08a89c913a60eb44f140fb87e21cd408a40959b760a62025c04b025902167978256809703ec0258199012a021457e41f597e623bc5fe404b809600a20f5c3fb0b123ab20e2c12f008e18820a8cd87196223bc637404b82a2012c04a8b6c82a303ec2ff813f038a118c2f6847b08ae144c217804b007a2b2c7f882c102a107160cc80fb012a012c0f58d7f0522118c01e81d105820724700857b038a082c6c385811aa609e4157896883d7012c6bf81eb01f60b1c32581dd16d107ae07d8463058e3d0c837864b009606640d786e50b7600b44d282e316d203d436b9083043e09940ba818d1c7e18fc04887490e8e163c19381eb04de08dc11a8343076e2fcc63681b512bd07ae3de8df91a12361a0f3c8b512d625dc0408917075e0ea41da897312f6437c4cd41d1858206da0e4c03908c639e4521808c82c7058c4bc41c5819639aa0dbce010af6063406541af8072064473c4199a0ce03ea0c7c8b911760e9445e416393221cc44c940858bfe04fc0424095838a02520aec7a70f4a1e6c6ee9090812b0254096c04b1ae902560258c1f0052012c096815d01f6354c0188fab02ea0b0404882af07f602546bf842d22b2292c69881df082e253a04ac3fb055e11b416084630bda163c04a82cd0d760e54860908b0ffe32c43f1900307820d0c637415d8bfe04fc32582e3057626943588f6d04ca37ec31f883f0dba03ac7f8415788da353c3e18ca4812b0fec2c78095196237a46c381b520f63efc49e413186b21042096cf6101f5043e16681ea81f7012c5e840eb806e10ec252909281cf118c16080e7031a023a073c4630ebd012e02582fd0c4a0214096408996ea2d140c28b2880d7162c7bd404b803217b4044804b1f4e118c164803b02ea04b48ac819b20b6292c03580e714fe329c65d8c97198603ac2c5846f17fd039e044804b00d63e9c096819b00760b245258417003205a481f85ed08c6416c8ac80fb01cd01ae01d8e0b048e282c0358e8c81f71acc1b6835d06d2199c33886af151a2b6c0f0834d0fa206bc4ac894f075a2572073c0890096039c09640eb83a23e240db40e780760b248ac84630bda3b4c11288331e6218d433c86690cee3e12025c1c9025a00645ed80e701d602240258bad0a0a2ed40d78a33178a1d0c41b81590f3e37643c287a5092e455c5cd81f517c5039e00c80eb176a2f6c5e28089025a2e8c22f80fb175a14440e88b9b009e3ef40da87850f561734073831f17c503ee00c8ba3025a03ac5da8bdb14662f1404481af01a2239c0bb86ab1bb22e6c3d281f504a903ae096801917b6066400c8a33146e02242f6812d1746117c2d2810f173603ac5d68511031e03ec22b410f9ece022207dcf65044103ae027850501a206e47b187810f3620dc0ae4089825a006422f810f026214440e88b9b02ae117c28881d1173606547db8c0d1826022421e8f9701f630140b1834307f6060c0f3892701d60c720f3c45f06a21a8437e854c8263043c00c8131178a419c60941318bda117c08781e70262416c00c82c1149640fc8338c2904262c5c6028bff185e2fd409784010945084e08781310582006412280b31855079e087801903ce17b422f905b185a2ac41608c05181a2ffc0ef8c29149606bc157825883cf00641098b9a82af0b040ca845f011e43c4065410f83ce024c0ab8241021e04c2120c1310062379a0abc45f0bda416c00c824102760a44049815703be032c452822f1b49055e00c8da5048206642d2801902ae04c42bd90a10c2237ca120c45f0bda416c049801904d6077c13e8d2f19762f6c67981ad055e090213ec01904d608bc80387850f5609f41568a4b055e326c6688d3702f2455a13ec01904d608bc04981df17ba090601882411f5509ae6168bdc82af05d40cd8b07175a055c5d1425982d2105c457894f0582032212ad15717c5090616080311ebe292c72b8169129d08be0da8414844317b415f8e230c6a185a109c45f0ad907d607386490b8a172c70c41c9885a04b20ccc5a508be28440cc8141039212cc19983671d76182c77841c98b4a473c508814109661bec62d408981120f4c5cd416397ea) (ReplayFast.packedGroup 6 0xc02073cd5d013f023404f82b30876006402f81c11afd027e04f81150119027e04681110e561c0c37583fd01ce27c472b809e8223023412b80bd185a1cac381811d0876392c6e686c50222396410941118876373439580bd1c961b140a4908709ee044439681230435044608e8207017a380471b843b1c9612d425291d7061e0c641af83dd0221095e12f82570601097e6ae825784ae02342ec843b1ce2097c5ca8bbf08da0acc0e0425f8562023421d85d904ae047c00c81c108da2e6212bc33d011a39c439586eb0596095a12dc0bd0e5600646c087030dda23d212bc7031385057e1fe89f0822b1cac38191c881cf1c0c08a88f506c62502046c25701ce0de404680bd02be30b422481490b3e38dc21d8e4b0fe612941a78dcd210e097c7ac84f704b617fc09f828f131215bc6ff425b8e0600646c28c751a5648b46cb408d84ae0de42d08449011a096a1bcc0f101cd0dd600c8cb084b730b405e837481cf2f7405e80e706f1023601880bd08c60234432814902b610ec72587e90c22096c7ac8e7d051d0de66d88bdd04ae02f42d08c2d08920dd60a4843b1c961fcc6e6825f1eb20a3c70f8e7c84af003c12b8371817a039a1b5ca6701b6314a12bc00f05e610ec22d8f2d0bb239c40a4804b0bfe16a4843848104ae04fc00c8fd1179a2f0c5cc8ba1179e2f545d582d3144d095e22d8f2d1ce2012c5cd8a33178a2f841698fd104ad0da660981b9194d0d9623b858509fa40941b288190bc624221b2c1b509fa40940c38819104637743ec89090f5e3ef4859809b0aca179c0fc804d0e1a0f641fc41fd889207f21acc02d03c507f605e80310b520524725843b0fe6475c02a8f5903f90d361a98d5c801f003c1a683538032354a1a6c00f1ab90bfe2c482fe868b07d40484097845e025a19fc019183d0cbe77c9031201d0bfe4a3900e85f73f4c3ab42898e0623d20fec4f903fa13da133c4911d1e46920fec49304b105c60fe82d0801f05c400782438032363a10ec57b048626e20b8c1711ce2099a0b8c171001e0c0c1338df3043a024400c8b6d20aa2014740803d05122a9c81c428980320af481f915902a108762dd845d08d2066c2bd82ad14a2006410e848b18221ffc73186090dca0a245b98b710b4e152a144c01903362ecc553898f0b4e364a10ec4690afe43a40cd857b055a10d420e848919de0872133c00f060605c4130858120ae07663ff8c931cc60762130c0191afd08fe6e689b9093a10d4667421d9372360c2a441fd908a157c40141f3856243120f3c029068632120ecd1a507e60e120dec35905f505c6078800e823f00647388bcc81e300645e840e9852222d202cc0b100b1003e0078dac8023117415e82251d9206dc16c400f801e2f7415980e9002203c4181411987723ff2078c45d00860af45d9822501e238044de818d03fe02cc4aa85570ab626ec4e2801d023e284c133805b004d03c622e82bd1766082c70040e98022003c074845d02760a44078819b0a4a43c448b81d9197a05f463d40f180520ac46ce86ef1336387c4dc84b50e0a079a074c01102760a4419e832e811326e400bc66d0cf9004601b800f087639c40a48bdd141e02f42248e371b9a423c72591d7094a16ec02a82591eb213dc2bf85a91a6e368c83c8cc2801f33d40de8bdd001e380415e82fe801f06f45ee845d0606003c8748df3095e004476385c707f6005c0ce90fb0a7613ac85085471d761b4c58a81190dfd005e6d88adf16f231ec0b8812f094632f2008c2910276005c0448b9f002223f40f981f112f621244a4401189b6262c2aa8557133a25241f78ff8801f06f45ee845d060600440078f450b7636748d28e8f20490226148813b002e263a007c089086a36742c284fd16f235d463d80491f6600ac09781851eea1dd43b987791b5e324c03487ab11b6470c0fe800f077603c2044c291027603a426f808881d304ec14880170113263c2c28d9c802f261c26984eb09d2262c47e8999091e1a2410e88691016128409780e905622d3a008c1bd17ba00f41818dcd17520f9c25280111eea12742dd82910276022478489810b6a16cc12c8995131610ac6b88c691a3e0ac400b4011975212941f38011175212746e6869d15ba2b7c5bc8c7b1c2e1c4465e848308c900465d4849d1b9a16ec04480111b5d03fe295909880b310ec6e68e371c02383c01e805116d61fcc11f8de32102096c07f8058837b0c0c5ee8e3700ba10ec6e681bd1c020ab419f84e7099e13843f48077071e0a2487941bd88760f9c738826119e2313427e81bc84c302c421d8e3707ce39c424e8260868306d48a242619aea367463d8233185503a64c388fd12d603a404089168467013c71040739c5a09840394017805a06140978f37104220743df878f1831004611982b309fa11d47dc884d1bf2004462a877b19a1004613c802d002e0042119cd2d1ae233c463b8279009204bc11983410ee902265a78b4516ea2ca404483451e6d00467dc88550022212a1a2c821103a1efc3c783c8868301a43dc83c8867f237c45f88f308721d2c30e86a506ea23b41b8900511950076012801c867b0ac45de432f859625aa195c46d15510c0e1818da4800b46943e0800482c30584906407f80fe3b22194c73312f61a444cc40eb81d63fc40ad432789c213a45d443058e560c12192c0191b21)) (q (ReplayFast.packedGroup 6 0x15dc2898006802337740b840078a2a081a002c0f1000a01c400c82fd000e149460f80f5154e00a401687d32159001e0388019000e0bf413e8f75000a11740038071003204045538029056243a421a85f920b607ac6c34005823211b4049800700e2006417e8d7f000a07642c08d8708f60042002c11900e200646bf846d02020bf42ff8291154e00a4158802d215a10d46e680050dde076470f85231db9099e2fc82f5053209943dd4119800e006460f8d7f15a604620f9c51305d10466003847f08ba01c400c8101154e21b413e868d023216ec76484fb04cd046622e80191b9a3d1421a8c6f025e07ca002c10100e20ac46e685bb0dde344408c800483e71d5473a400784da07cc03882fd01ea09b41928071003204045638d7f000e307a0f9c071003204041928aa7005207cc60f426d84da0c9408080711be616ec15990e9086a3832136c325051e2234038801904fa11ac1368100851f040419285ff00e20bf432a801901d202cc13e807108d6040400c826d955235fa12fc26d13450016158800484bb006c8d841d9820201c40ec848a847f11740a8c47b044a0af47648fb105b1040600c8b6d048603c4080807105fa00f400c85f305822bf4332903f22b214940a88090820300640258d9101e208fc0808fa6847f03c400c823f1afe01c45538019051e0974605825f1a450a3e014803d1ebe02cc048846b21822014740916c847f03c400c8d7f00e22a9c09f823f00520976038801904ba307a11fc47d007a11ac00c8f5f1f563f5c059817509f6144c346823f15962622136cfcf136906f60de8f8a84bf160419740e985fa2a9c074425d855e431212dced71a4109562f98894825b0afc2208e231ede04b483483e506dd094e35386a90c5507961a384dc822f00e406b81911fc2113481d88e50722079408b8f911e3d089e7b68317044d093632a800e81ab00fc711812d068e03520face23062e0b3a0e5c05b02d9048601e85f30582072c6fa8f2f049a0b6207ac45d17660af457c407186a6051403880f1024203d412a82531a4e024400c803d216a0ae42fc9159150a07d460e425581ea1174025826121d212bc21a8df304aa14440ca8b9f0a9a28b430942578d2e350437f42559a4e02440238b6f003217e45428c6f12c232ba129c019216a306a07ac45d04c2067407a412181e242d407880710c4a09846938df30b7600641298c1f1be6048401e845d21520952090c4af08ba126c28881950a9a048451686771fb1095669380910032086e10d8c6e84a7024400c90e9086a12bc01e82551846293c2f182530d7238343ff82ad056a398c8ac8c0b068a413c2cb8c1c84ab00648748435095e011c5b782551b160fdc2cb8c73173e258465a425588da006401e82530d7238343fe8801055a377473391591fca47f462042539cee21d481f84350b760ab470642139f9a005480942078086085470b84cd084901c603883528403068c2bd41cb807a3eac16085f31fae3cbc6f8407180e20512095c18702560d920a2c01916d9044622e81c0817717cc8fb407180e20512055c6df022101e611582a480e301e485a862500f201c4770809101762f448ee8eb117ce10dc82c87ff040200a2038d0b503962fac21b8307227211ac28f82e705c24824055826d0046193c1ca80a700e206ac0e184851d661d8c5d841cba16a2f4203cc079040e11ac04890c10ffe398c649868d039603c2103ceff01e1048e77f8bba80f3081c00c8243183e0244023812300f2439c3fe8ddd11a1048e04880190d1a2f4401e903702ea084c0918028843725846584123803211ac0168c6f025e048a109c09100323c3482884351a3232c2103c019040e3d3c5e842079dfe2f4a05ac0b51e9905160a290b501e104ae374812a83fb117436990a303af387c4dc41498032081a0a2c0f11dfe051419f895b012105163128149028a33340258cca828b051404881d7040e36420a2c019012207f402381451b2a4144639414588ba012c5678c71030e2a8424e84bf095a3fbc0a28d88840f012c6c741fd9846012c610414986ea00f422e8149003202440fe8fe10322298c532820718e63ec46364207830e0c741b241fd884e2fca0a4c1490121070615c89a501ea059c76441498056163c0c281d7025e1bbc60f8047136610d45d4849d0d36206c0a48819103a0fd41a18ddd1cce156403082530f8a0dda0a4c18515261a6a091c9b3086a2ea424e87132181047627e8908822b0aec11d41118dc2115a086c4170e060dca07fc9a112460204460406f80a224a407f806e81fb45dc16988510cba18b206dc1870b0a036a071c3dd07c23d1a060c517021900d61648fa7006a388c11280e304ba411c0d180fd0181036e0da863d1b9502f61808bc4811b036c5dd4055811a044402a815b0c1e045407840558222023404f85a91ce210ec0a480370caa03c405e845d089237340fe80551c0210bc59c8717081a0f1a088c08d0222056c3078bdd022b02f4700411188760524046809f0b52421c01b81530caa2f7405e845d089238dc0fe8e4b00aa12d4252847b1dc637fc2b5838e81cf03c45ee4077848636b2038c58d04a90156038807700aa0a3a04fc65b00961962046c08d013e0dc4078409f811a0dc45ee408d9ce20234073809f04b6039c04f801917a5039e6d6809f8222112473880e7013e) (ReplayFast.packedGroup 6 0x11cc3e742e3852e1c0a002c5f905c60ae40024405852204ec4524341830e0d047f7804f02890b961a9840f06d5077615c81dd1e2109a638b864d08f6190c13482e5080a1b0c8b24439882e1c0c49c44378ac63f0c5eb8fee80a70de41bf83fb06d6014c1c143738e06105c1a9837282ef03440bb8638886703440bb86aa886316ac04a88ea82f334c40bc442d85660ad408c44298486408c17f43538dd61bbc1a9442780aa047a212c055067d10768358f74824f1774093905e84e3386c1384415834a207c44e4411867e0cbc4b0826c881f1bb41c140118fba0042206c0cb1c0e04fa0bdc17b075910267e08872813b376483f809c87cb2b543c09028810b00f42f982c102760a4404241bd8be60afc2208e23044a3ebc1f281bc88072a9c0aa802885770bac77c424b8a06092a103c6b3040d004623c801081d3017407442278576089a04bc477012d04864b3812085a30ff416840198b46006202cc0b900b10b1633c82c4845308a47d0425588c60952135c51304d50fe623b821685a3062453c424f88b23ca2125c47905a1056672287210db61512087c24b1ea2093a07dce6901f502766ee8dd9013a043c0ac43df9bbe09f21b4c1191df204020bcc22f068904c689183df026103fe7038fe9207d01b60f481ad02f201b472f80fe82c30ad40b0400180020da209dc001027505a6000816887eb000489a43f3800225421f8c00113090fbe0008db287c700046d743e180022b721ecc001142d0f5e0008a7e87a7000451943d1800228c21e7c00117c10f360008a34879300045ef43c780022b621e1c00119f10eee0008ae48773000453543b780022b821dac00115110ece0008a8a8763000458343af80022ed21d6c00117590eae0008be28753000463d439f80022b9a1cec00115190e6e0008594872300045bd438f800234ca1c5c0011aed0e160008da6870700046da437f800233da1bec00118f90de60008d5e86ef00046b04375800235621b8c00115650dbe0008bd886d700046cf4363800236721a9c0011b450d3e0008d9a868f00045ed4345800233ca19fc00116ed0cf60008a6c865f000463c432b800231fa192c00118ed0c660008b28861f00045d1430b80023202184c00114dd0c1e0008c4c8603000453442ff8002318a177c0011b510ba60008b7c85cf00046d042e18002356a16cc00119b10b3e0008cbc8597000467d42b1800233c2152c00118850a6e0008cbe851f000466042878002326a13ac00114f909b60008cba84c3000465c425f80022cea12dc0011959090e0008ca683df00045bc41eb800233d20ecc00115bd06fe0008d7882e300046b94157800231a20a8c00116cd052e0008d74829300045e54147800235c20a2c0011a9904fe0008b74825700045bf412380022d1208fc00116b5046e0008d2e8233000468a410d800234da080c001169d03d60008cd081e7000469640f180023152072c0011779030e0008d348153000454c40a180022a6a048c001146d02360008c2a80df02a412f406d85de252a029c6ed0219011605f84611bf9006625886f8800b3c440df89a48003001400080f121a6006460f804502920002003cf03000d0116036801908da01140298aa900a601bc22e806d003200140808055014200045568aab155e10ec095884f085e3542029c06f045a01b400c846d020200040028091011a014c6be81b507f60acc86b82cd04b50236046806f80de11740368019000a030c0298d211afa10ec1f382b520aa2bc47768c6b0ffe002c2dd88988187000400c85f9150a35fa048ce711a9d011623681010002012c0028045023d023622e8151000101be036801908da2aa40808d5280db001408080550121014e73880048003001473880191afe00640298005000202e402c8bd480a700645e8800500a62ac40004053800a000405c846b008a000400280b11c0202e402a80371c1e01bc156846b012245ac00280550122198c6aa4045800a01540488bc315522f4a000c261064a00040028055008a00640028147000a17fc09f8acb057600dc2f98f2f02b603ac02982df0295000602280c3067e024423580192182201474090db000a0004036808d01ca0b4c1fd830906d60ab444b81af1931039663088971a25023600c8005145e0232036c01900da0b0407a801918c206bc0ab406d81ea2f0a000c09108d6006486087fd1bba201474087ff00d2324c3468005030a03cc08c80010b9a01b2000c1851a260b4c6f583fb1c6e00040048309093a039208cc09108d6006486088051d02354c07ac2d3219d03ce0708091003203245e181a905a6433c44f810b1775030e0228019000a1b545e84045864a090c0228091000a01540618efb008a02440028055018603d407982871c9503ce2c08019000a024402a833701e61ffc35c8435023103ce00c80f3056a048a08cc11b179d03d62f180450122001402a900f0ffe398c07a90cd1dce16ec377860081eb403c3ff80f39cc645d2022c101003201146ab8c2306563652022c0190202163c002846b01ea3554610900f05fe0b4c14d87ff100a1ff46c48cb300d23a046ee88031bd606ac022800100122f4c81e8c71030a10ec71b849d01e604a40f78e9904de0c2a07ac0f501e101b615e8e0100da3732080c0f11fbe001207ac46b04e901c6385824c800b00140a240078af2)))) (q (q (q (ReplayFast.packedGroup 6 0x382c231801d000a147c0498027035e08940b08165844e032a013c0e7003a001428f80931f4e068c1648e0b007617cc7698441044a05840de82dd062205947c5802706b6016a0b0c6d50069013e027827c829b00145f6401d829a039c77f801d01fe0aec1a64151885a1bbc0c483430c0e212c3c78dd50bf9007600283e3003a039c03b803d08ba024c7a7834d1df21e0416081b703920ea44d88402829b00740f74143808e0b4c3144141807606f2089c2fd0c4a0adc112914d022504d615b8225153e0e8416a412d89fa41f2093c85d02a1044621d81ee821f00141f782d31bbe363a083c4a521c50416334867707420a0a07fc00507c5035602a82e881930d14177841902e1031e378809e818309e40168e671baa43dc4614083a2ee1bbc1fd8091109a09bc041819309b902468bb83fb229500fe7a585cd00860afc112810f007e035402b812c80e711dc0c08216800b012c0028076803b015419b901c800b012c002809100aa00742cf80e708ba381403984b70282065c778821d0af6294409d836303ae149a039c005003a039c702809108ba10bc23d805500e6012c1b180c102760a4421683f10dde031c06285ac818f15ec0fe896c8183007411f80e6803b001404880550096039c22e80c1096e050450681971de20874749857b020e031c528813b003a387c73484f30b5238e41a9899a8183001402a8073018e030416783a900aa0c0c0bf80d10a623f340a840c181820982063c45d007a1694257819b0cd63aec6a4854900fe027c09340c1864a0d3c811813e8123001477f80e680e703fc0a5800521e2279c025807307920df41b5845d141e09440c6839106f22ecc34f838f03120d0c13c8f0e80e7001487889e7009601cc048805501821cac2d4800f01ce11740c68bb3052204ec37780c7086a0c0c377818d08e607bc1d4802b0312078c48c891503561d1472e40c7807a2ea46e684a51e12387c2d985b51306265c12c842b13190306002809100aa01cc878804b018211740c6809f001e1ba45d98703052204ec4cd40c180e60eac374804b0122001402a8093018e43c404f82888123001412880e680e700148788362800b07ac002814a809f086c0a840058182024c00280c90196012c048851f00e611ec23980e7009e383c21a8105052204ec0fe88b70dde0a6c1c8838f035a0d62082c0051ee903fe14080e681c73ce487182148193052c060843b01220324027c3e7009e11cc07f80e30772486c13a40ff87ae486c18440e3809611cc02783e701fe2ea425a84a5093a01cc22e842f1b9a001423d8f3911a616cc22b829909f60b3407140ff8536486c1be40e3809e11cc04c87811926147c74d8e8a8193013c23980c10122147c002809301920eb490d830f034a2a52060c0e7050201ca048c11106c5018e0a18e92800b01cc23d8063075e0304002406380e611ec048800500c5031670d81d680c7024407f851f009601cc04983c9075a05ec0d286ef00c6031417188a280c700dc21d80e3061e12dc0a180631cde10f408240e3835a012c1e48f231bb2206414b87e50755024603980910183117423d81c08123030407f804b00e6024c0628091008212dc14b83c90dde061c06b851f07561c0c2c883ff11d6228c46c80e30d8234ea048c0c1012603141d8809100960f2407f851f05fa1894039830f030a04bc0d488930dde228c38181cd03e6058426d84d111a6113c34b8420818303fc28f804b05fa1894039805d006e10ec06080e1096e035c796814307ce39bc084844f1d260f241e683d10122052419d834b02c205d43778473009e0eac38183ff087e06ac0d981b11e8e0e541c083c511fe25f43f0837b1bba04d404c8a390f2903067ef804b079203fc03982fd0c4a02440a6844f02c20eac374830f030a052421d80c082c309a40e6414d887600dc6f48423085e3fca060c51f03521c0c451843f07fe06ac49c80c11d7a0f7419086c1053903fe039847b01fe0444002836e822332dc03940ff80e611ec07f811106dd03fe0258093088a039a039c0ff00e612dc0738e37154207ac74d83630606012c2c2814d07160e44237831d06f207741c1414da04a20646ee9109029901ce07f807303d6012c1b18303030e071418e837d067a0c041b2407381fe012c039812307220cfc09f814d8a360542039c0ff02c201cc71b814d03d508ce232884e829b1274025814d06fa0e141c5823306d5053624e836306820c0a039c43b1b9a117401b804b066e446c05f8f0b1c3e01cc339814d05ae0b942184161887603fc025830f0292013c0b083af06de06141a38e210ac610dc310849d098216ac094872b09ea1d6c0074161861e0524027834701fe0dbc1d7843b006e158c710862109821274094842309e213d422585ab0eb61d3432840ff812639c40b080ff01cd058622c8e710096024c0b0803d21d2111421a81df02f20c2c065841f08090c2e2198179081e21cc3c18e67088e0c2c1f9c30720460d12185c96108220fcc18e830b03bb19340ee4447854a47f464b443382a2048c12f833f08660c620b0c4af08b239c418783af07620d1c1e4802b025e442413f8781086a01a43dc8ba7084203942dd8160888b12bc738803d1be645645cf915120021a5c2d180cb0dfe0b0c6a0443f91ba401a134c4c904d110f61a5829c87ab0f541cd440f8126) (ReplayFast.packedGroup 6 0x1ec2f982270452009410f82250456004400182870202140c0d6815d063e011c00f90ff0f023f1408d810d002a161432790408007000401c84630daa27a416381af206e05d42f98229044e009410f8225045600442ff80ff08f2004c00e825f011e007c28181ad02ba0274253833f21fe1edc2c2812b03ee193c90a8129017616ec08490650676045411c82cd0006296a00ec2cf005a011c2ff80ff08f2024c28181ad013a29743db8395022a0c5c1898f790b7608e41d2894f003e077a009c0010072118c36a89e9058e06bc81b81750be608a41138025043e089411580110bfe007c07f847907ea05e40098ddd013a21cc12f4013860620643d2858503f20ef48e140118bfe038417e862501fe11e403d809307660ed41ce8123192e03d400f8047005a0d140bc81df012e0fe442b8fcd0f021e141ca83970f6e00540698827022a04b418b82df06260b2c7bc80bb026e16ec34b86f10d06129c08480cf067609ec13982390faa0e9c3ca813311f5000607f801305a6000423c801d0062004481e81ab05d6026a008c031002603fc8bb812701fa211c0088344806300740188001003a007c00980ff20060e1406d837e803b004c07f801d22ee049c07e88470496325a00ec01f003a03fc00982d30002001428f8093070a09b416081c70392065c01a817903be0d1402683fb055e253c098806c803b004c07f80630f02398c00e806b22ee0a6a035c005003a154407f801300c61e144138479037204b4126406385a63be44018f9f04be0154117401d800200e404986851ebe3f2c06540138002024c009837905823f2c0e4401380260004049801d0486035c0c8803100c6032a018c9e70001007607f85e3030200c4213801d008e084c170403181fe0b6409a800a8027000401c80ff08f23d7c1bc8e0f0322065c12182d90142002e28185e308f20f9414280090f4247ba000c00b00020b6417f80130bfe007c17081c5023e00c40da83710c4a03fc23c851f05823eac0d1806b01360b3411d83a101d501ae2f9858509fa06241b886250f0a1eac413806b0aca056c0758d6f0e1214644d6400b802617fc00080050126002c0a0804d81fe03d406d801f0235002e009800103d603fc2ff80db010a03fc169800b1baa1f34867400b805e0d0c1fd8187055e03fc1698479219e435c3e587c9035a06cc0d887e31bba1f741e583c11bd6094c373832d0732002c02687df046209dc3d94085803e0cba009c00100260d32039d025023a2062009c013108e37740878ddd01fe0b4c07e83de802703fc00291770492036c00f83848003000403b80ff018a0b4c02a8013008e0c6400e8189084a427c12f818d1f4e04047d38463058217cc53980df1f1a186a009c0ff018a0b4c0028093020a004c0a0811280270314157822d020a0fc402a815100260a941a1808480270abc07f8deb0f0e3a043c087b905a6427c52d80730632004c001827904620e943cb4151803a031411680ff1bd61e04231832f084a00f4201411382260a1a082c055031d031600080550126109c1bc801d05c20744214400180aa03fc23c80930bfe178c377812705fe109c00e8189008e0b84000818d020a377451180c4820b1bbc423919f036d03161b8862501fe11e428f807b1bba3f5404c888b059a041419a80c4824f015407f9177108e377477c81268003090c0008349026b106c0a2411381e20074513811a8143003403cc0151f89016e112803b207a044c0b6807903a60b7402d4027804e0ea4073801f0572009c09a80fd0c4a145c01c903d01ae064447280790142074c296831103ca098a09ac3e70611028607382b9030e007c37785ff0a3e00cc3388309014209c40c88119856a2482019c0e70572007c07e86250a2e024c1d48039207a3d04019807903a60a7c16e81ca80f30ae428b918500723d0406b819111ca0e847f08079089e3e741148136804f007c07e86250dde178c073851f012604646e68ba90b76127409a81b7057a009a09acba9096a041c6e6845d0bfe0ae40ec848302a219dc09a8d4082a303842ff8e1b1c2e1a7c0148343056a26ba03cc48300f21a0a08cc5e30c4a3f7c6e68ba9020e0dc42dd849d096a120c1198027823200bc0a8401f80ee039c00280ff004e0b042f98171003e064c11481650456177c2e185b8832701740c7c2c1012606da0b2c0e708c6007400f85f302ca02ec14586970a2e0b044b381eb020e063c37881d90d05063e02384790a3e38fc1d082a9054e00941668173013206ac3c287ab21fe0bca0b2c5f30582400c28f864f03d6064c0b2860d01be069438083a1054e0c5c0c741a58d3226e20b2c2551f1a05920c9c323062a1fe20b2c02907520bcc1a1921c803f011c00e80e70be60b0423c851f1d36007c1538395059e29740d681ea803f039c160809300ba147c00e801f0346072423180391ebe089c1159185008e259c23c82cd06260c5c04c828b01761e1434b87ab03d6064c167816505e5064e2ce876523d905960d690fe811f147c049801f034600e47af8e9b0582259c23183d90246097c0e48503035a089c0ae90ff045604ac327921501761a5c8f6401f8582118c73c8f97011e007c0b24171803a07ac01381ef0052039c36a80ff02e20616157834c82e3039c36a817107f60d320b8c0e70daa0d340a5816185a624ca013c0e70592)) (q (ReplayFast.packedGroup 6 0x241c0e7859f234e09ac285883508b200fc31b825c807f11f428584af17822b1434b866a80771c5c0034039a03203b2019c0330e7a1cdc4cf402985ea3a0c056802300ae42ac84281e080271c8c0ed8038801700bc014803b00161614009403b805e0104014803b08fe00fc1264029808200bc01d8453000211fc022824d23c200a2022c04100ee0004225804502ea011c05986bd08160fc2023c51f08a23acc77b8244808b0004017804507ea13f435e8346808b08b4000847f008200bc01d8047008a211c3b980490bc6039c85a842d12890126116803503de0f3c0df90b500920ddc21691471185011e03e80e70d7a0b3a022c0450292236c1e74045a16a093201ac03500a9010600e80e6807f03242c289f68077160c181802f88fa0002012d0b5000100760138001016a0d342318001003a3d142dd88971e1a10d4482802e803b00f47af8027000202cc02c803b010200940258001007a02d423181d9007e39542e68f4b003a129425a8f871e723e4c063861a807f000405a80590d3e0a4409d8029068606144b2403b8002016405a8fa70d3e0a4409d81eb075204bc0c188f9121e21841a18575122100e61f680ac806b02e4000403392fe1cbc4be403181062a9c048402d805a01241fd881100c9009e0f780e700b20006000808c804b07bc01383a90096010478684b70d8e10d42dd802f004a0d32017caa703d60fec01482af01821f341864027804e47141844027857e22cc01f4025829644e41f1401f80463e0a009c001180d002e6198001804e039c0008e05002603fc00083f70016007c2ff80931ce2111402790170245004e005801f01fe0b4c77c87871d0218b40f58e050001002e005800180020c0a005c34d01ce009c1fb80ff0016004c01380e708c2007c2ff803d095e19ac12b81388027009c07383f701fe004c005c03b058601146db9159075207bc0f5800b059d004e0148025004e142c073846100320fdc1a880130751009607380270b7637ca009c343003e0ad407380270bfe024c69382b91356350404585d10b6a1114798400b82fa0344097831f00161e04034879b1e920e940bb400b835a1e4418f40058026115a000c03500660bf4012805d00160014000809300620b9c230819d1c0e12cc0659105239e1d9c372822d005d00d60a68031804a00cc00f85e302861c2c17e8551006100ce0738027069a2bd40054025804a002c00080e7007212dc71b813f033a11847f0811e804b002c00082fd004a18641b74025896e00040498e37027e10348ea80d902061d9a005c00106c6002c0738551004a007c2ff80931ce211142194025875200ac073800b0aa200943e9827e804b007c2ff8093088a0fcc64b400b81ce00940058d270699002e00583a908ee007c002800105ce09842f181b9028e05f420d8348804b0bf400f85ff0aa20014005802500e2007c17e884510b61e240314025800a0bf400583a901aa408c147400b81ce00942a8801f000a17fc00082510cae003c00590f106e9002e000825100aa007c00290f105ce04fc2f1800a806300142ff824c804b1544073872b003e00142ff8025049900be00f82b31766007c00280c306d239948b94025800228ac1b1401f81ce007c03b80271f5a00c40ca819d004a0014017832b05fe0a9423c82d3055e0fec0d690d6805f00c40ca8025000a00bc1478243055e0fec0b0825a805f0d0c017822d033a00cc1608031032a066c0128093035a00d402384431155011e002809307d62b2410f8f17028900d615783fb129a397c4d340339f1a037c12a4031832a06740cd8175004a00141e1830705b2325c017834305a60abc0688a5b068a142c13e885d0f0201a407c8161093a3a140b44025858e15ec04982c708c600140ca85f3007a3d34257824f044e07642e18025024200c409c848080630b1c81f82fd0c4a3e9436a86fd0dea14f42a085431fae00c4341836d06ba053c1b34031858a120200fc02900ee039c00f802780020d8a00fc2c9007640fc0028093003e01140de401f859200ec8ac8fa70336382c231809303ea032a00ec295044500562b883e902dd004e318800d0ae500462ff82fd03d2147c3818417126a203a006c5151521002e38581428003000407340038bc63a7a000c0011dfe002c00180010a3e0ae4100400b80060ea40008fdf03de002c00f86ef01fe178c083800103d611e402381d9004e10d48fe87750ee6398c6ee860501320ad4166818b0051002e0f58003075200047ef81ef038a0c0a001c003030e07aa001c1eb01fe004400582cf00060034008801301fe00e400084790126035c08b8fe11d7a06ac43987850f5643fc00a8ea70b3a0e7a00ac00101c200cc07f401381fe178c03986ef0002147c0498013221a0cfc1ec80d705fa189415c8f7d00b609c408c8100802703fc00582ce802300340018001002244341c840118006007c1c28585036a003407f8479221210243c0812919260bec00f8385036a161488487850f5607e4023800101fe11e4049829b03be29741d382b9120500360008efb0322000c00080ff017e004c12f83910017002c00680108027064400180ff08f2011c009829b003e140c0d6831f070a057452e87810b0a324c2db4013832203fc02382cf002311e403c800a8007000401c903702ea27a416381af0daa118c2ff80ff08f2) (ReplayFast.packedGroup 6 0x169402d8005005a2ecc0428aa7012e03744bd402d808200a400c872b0056016c2d2802700ba025c06e88d6800b0014020802b0b4a00a400c872b00b6009c2a0802d00ba23dc47a8731014e235a016c02b0a820014020802900321cac02d8327014e1cb2002c02b0b4a12bc002802900321cac01386d906361ca410c8e450e1e3c4c15382ab0046028c040805c8057001401480190e5600ac2578158805700140158039005a0c0a01cc02907c500b600c809107fa0104014872b00b61c2c4f980a911ed00ae0ec804100520064395805b1c0600ac286802c8027004c123873d0e6e280a016c0910032009c25790a11d7641d410a8085154e26744c78737065100ae00c8029000a0ccc1db80bd078e1c2c25789f513be03bc4a14013848e27cc39789f0800b142c017802900321cac020800508c2154c2578039027226e40608fd8800b010401480190e56016c2cb850b000e00bc01384590122017405d80050026136416d402988b2027c00c872b0bf203e404e8060803300a41d580410032001c07b845900fe006600c81ea8053006406681ea803300a4013809103d2010402e8459095e43a44dc843505e6168c5cf801901ee02fc55380d10012035401680ce801304bc004401981f2142c0608019011500a60f484af08b2005c0338041005600a407b402b81f2165c0158d4880cf118402080cb004e380415e809b01d101860578045844238ac056401b954e006a015c045033d00a60148042801300ac1fd830d0f961f340348e6700ce018421a80091752127450040b5816a03ea052c05d004d00ce003802f112600cc44e405d80ba0292046c05d0119021602e808480eb01d40f740e3827a07ba01ac03503dd00de01b81ee80f701ec0f7406380c607ba028c05103dd00ee7c0803a80a70374029405783d2015a016c2790059034e06980e2822b00bc7714005805e0012074c0e90121044e04f85f68027004c18d402988a200a2087c01703cd01fe04f807e81a30344048410d802e091202fc05f01210426017857c80b3027c02c403f8a2e00fa006c02f0019041e04c86ba820b00bc7f54103805e3aa2080c017075103fe00b837c81fb005c19740f1802e0caa076c017064903ae00b830e81bf005c18340d5802e055a067c01701e102f600b83b880eb014403a40bb80ba43a45d380a501d1004e0068012808b01c401780bd054201ca01cc4590b2e12bc06d80391e6500ce06a80ce802f052c0488017013a039c00e804500661c0c06e809701760d4c4f840bb8e0602741b5917b0705005e073872b003a005c07b80bb008a106c02f836300ee0b3c8d583e2802f027c01981eb004e0174073845d1e8a0074022841d1d92032c04280df1c3e350400b80d1096e0f9c55084350a3a03ac2ce80810a4e00b407940d1a19a0abc1c7405381da014a022c0e7008a14d481f4045a07e0ab401981eb004e09e473b8435005900ce06880e6803700cc0b1400180360002014c0290001004e0098000804b0094022401f803e000201fc03f000103e625e800081ef009412640f5804a10e2029c02500a503b6012837281d70004012826681c33e0c000400f804a003a06fc02502750376012816881b7170400040d994a6000206bc0251c110356861800081a70ce400040d19c9e0002067c0251da1033629280008197202400040c9804a0a62063d01f00010316000802511a9030e741800081830e8c00040bf95a6000205ec957000102ee880800081733a8c00040b78d7a000205ac0250e9d02ce17c800081630bdc00040af8fd60002056c829000102a60128e56814f009472c40a5804a0332051c0a7000102860578000813f11fc000409d804a027a04dc0250ca9026617a8000812f009420b4093804a104a048c0250699023e1788000811b0094149405180a20002042c025052101ee05b800080f302cc0004073815a0002038c1d5000101b60e1800080d7028c0004065814a0002031c0b10001016e012865280b342f40004057804a105c1fd841480ab1eec000403b9236245447c8919120207c401d404f87ea0d3c28282608073000428b81d507d200e4712404d93f2013439e873913dd01364f8873f13fd009601280e6809326e42728dcc808f0004003896e80871b34000403f83aa037201cc17300423a8a00dc17502f635ec52a40078002006c0738039000e11f4059845d001a004a00dc03923be027c8ef8f99003604ec01f401b8b3e3cfc28a81cf0aee09ac781801b040d00fe31381cf0b3e3cfc28a85c123be3e6401c81e90aa20a444a4898f133a00ec4cd8e3512e600fc1cd83d5105e25dc72090110d160d5c7148998807f1ccc7bb899880771cbc1ed8bc70735006e01c80071f32073c1aa835f06c219ec0a986250e460bf48ea83bb0b3e3c0c00d828d015209e44c7899d0e6e104c4bd403987c200fc01c81cf0b4213448d3847d007500fe01c81cf0b42469c23e803f09b600ea01fcba901cd00e60e785a1234e11f401c803b880e02cc0734039839e16842bb871b08fa469c07b401b8072006c1e9403980863a3200dc01b0166107a003d1a3039e11f48b489070072001c2d0803a800f00fc17a91291d12012c01090190e06001c28b8e7f0412027c1e480bd07560d4c0af40078072241c0e7882922d211f4509859f000d00e60258038808b027c8e98940807f))) (q (q (ReplayFast.packedGroup 5 0xc005806b01221cac00d807903fe01b4759809d0481006e00280210006002c032806b01221cac01580290b560254031845d00de00e415e801a8057000c395802b004e01740248e31006d00ae005807100a50086025803b0016000c3958007040a0864009400b8e56002c0108e2b015a1cac01082ed001500a605280028043000c0038029001600bc356872b0042012422e86931c6200dc1f4802b00a600fc1af8517022900de04c85f901910086003802f0d5a000c02e8051006e044405c8e8d00ea038c1c980d88017002c003804f0e56008402980570132031202bc0491c620162029c005000e024400b80531d0e10040088055800a1cac0d186ed01e9014e002872b00b6005c15880df07860dfc64b827d0bc61ba403e850302fe236c4a08847034218042dd8048809f001c01dc0030053007405240218a2e036c26a810880171cac005809d015d002e001872b004e002c01080290416004e04e80128053001400180790052024400b812507fa249c49c83bf0dd61bb448f810f057e0daa010c005004e000c395805d0b56007402d8012801700840028053071a024400b80030e56025c04980a9024a084410783dd0076013c498844104f2002c0794053800a000c395810d00f2025a010c38d0e560084049404f8e56016c49d89410e5e250a010c005002e000c395808f07ba0284010802305560cc4151845500b60e1c0b9801900f23acc092892a808b0e3475a4039808a0c6a01ac02b0bf215a2015c725001a1c8a00cc72b012d000e001801d009600440158007068e160c01680190e5600d4085809d060900d6048801d0096001c1a38583006a00b40728279009600d4003872b013a0c1422d810b118e02144ce402d868e1c2c1e7402b800a00440018017003a024439583af0b22295401585ab037500ae002804700ad0046002836280070014001802b06dd000e01583c90056000c1d780910e560042001c02b000e0064014802d068e000c70e402d80aa008c06140038b061ba404888211ce621643fa83cf23b2000c38581ec8057380400cc0191c1e00a400c88a10e560272014c00502190066002802906de00ac02580170052006415f86ed01220ff40758347079e03942c1870b05a21d043f388808057001401480170056027c0d381a900da0264039401f803e030a015c6ed000a1cac02d8288805300140ba82ad01221cac00e82bd010e032c381805b07fa00a400380b7009e00ac3768891111e27c410689fb0b06017c1c2918f05dd00ae002801d0e06005c1b5810f0d3e0d4c4ee4029800a007439580528033001400381a8800b1164048802900321cac01380410056) (ReplayFast.packedGroup 4 0x1c0c37280030122012c00e836f021a02940038021068e00b486a8ec110f9002e001800d002601ec00583890e56035c04640138e56025c006c005001a005c04883fd002604340d380148027001404883fd002e000c3958079003a3a6c0d180f500aa1bac1b5400d800a004c00680030e5602442d583fd00f2082c086801592721bb41b740138016001c03880130a2e040c0178027020a154c06980848027004c001400d8006006400680138036009a006c01301b6003403891a7018e145c017801900061cac013805d050200742a9885f00b60054069804d010202d2009c0050032002c39580131c56005c0148095033200f422e834b1ea5004e395801280331cac00380191c56004a00cc019004300140018079000e0d1c2c1836e803302441fe8017001627b40cc8237047a049411a400b80160014001801900f20432005c00300321cac04e800b0042082c1088024804300640058003009a082448940198032000c03180288033008400c80030e560174011809d12f5008e002801d01221cac20082b106fe1ba404e899a8043002c00c872b00420274026402180160064010800500061cac048805d0b5600bc2b3845d0086003401a83e90ee202e401181fb154d0086395809d0e59006e22e805c8017000c395800b0036080c022401b800a)) (q (ReplayFast.packedGroup 3 0x61c01840158122004c159800d004e02fc55380090201004e00e8076801f0034013812f0201002e00981a1002a00cc001c041000603dc00580e708ba032a005c00b0006005401380f7001e0044048805d017e117401e8085154e010c00f82ad061a1f2c00c80fd02aa046a00cc01501220ab418687cb1926006407f902501bd006600c801a803f001422e8043017e027c083857b0156059c24a80890a39006e00a80810312244200cc09d0eba1d4402c826501c205ac4b881891f01005600683fb0121004e0028046801b07ac020800b8006001c07b80e700f202dc058801f0166026450981130fa1000e002800b0e56) (q (ReplayFast.packedGroup 1 0x2a004c00d0122004c15980150032060c008800901060f8a004c0190122004c159800d004e2a9c0044019800a005404880130566003401380ed01e2) (ReplayFast.packedGroup 0 0x5002e000c003800d001e00241b780a50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28736 : (runProg 6 (evenMask 217) (s28736,get4 s28736 0) p28736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h30 h38 h52 h56 h85 h94 h98 h99 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R Z5870 u56 56),Z808,Z808⟩,⟨Z1626,(R (R Z7064 u52 52) u116 116),Z1626,Z1626⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨Z287,Z3892,Z287,Z287⟩,⟨(R Z1013 u52 52),(R (R Z6278 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z7271 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u121 Z2944 121)⟩,⟨⟨Z504,Z5057,Z504,Z504⟩,⟨Z1203,(R Z6714 u6 6),Z1203,Z1203⟩,⟨(R u37 Z2284 37),Z7476,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u30 Z681 30),(R Z5378 u56 56),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1421 91),(R (R Z6870 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,(R Z7784 u99 99),Z2437,Z2437⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3747,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z840 1),(R (R Z6016 u52 52) u116 116),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z7142 u99 99),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2817⟩,⟨⟨Z332,(R (R Z4764 u8 8) u56 56),Z332,Z332⟩,⟨(R u85 Z1083 85),(R (R Z6386 u52 52) u116 116),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z2141 u34 34) u44 44),Z7317,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),Z5100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1244,Z6746,Z1244,Z1244⟩,⟨Z2332,(R Z7533 u99 99),Z2332,Z2332⟩,Z3258⟩,⟨⟨Z719,Z5420,Z719,Z719⟩,⟨(R u85 Z1493 85),(R (R Z6908 u6 6) u99 99),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2471,(R Z7806 u104 104),Z2471,Z2471⟩,Z3449⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3791,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z924,(R (R (R Z6088 u6 6) u52 52) u116 116),Z924,Z924⟩,⟨(R u37 Z1881 37),(R Z7179 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2855⟩,⟨⟨Z393,(R Z4815 u8 8),Z393,Z393⟩,⟨(R u85 Z1131 85),Z6483,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2170,(R Z7375 u104 104),Z2170,Z2170⟩,(R u108 Z3090 108)⟩,⟨⟨(R u108 Z604 108),(R Z5188 u56 56),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1322,Z6781,Z1322,Z1322⟩,⟨Z2371,(R (R Z7557 u52 52) u116 116),Z2371,Z2371⟩,(R Z3288 u56 56)⟩,⟨⟨Z751,Z5492,Z751,Z751⟩,⟨(R u30 Z1521 30),(R (R (R Z6955 u6 6) u52 52) u116 116),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2565 u34 34) u52 52),(R (R Z7839 u52 52) u116 116),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3496⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z971 91),Z6185,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),(R Z7229 u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z459,(R (R Z4872 u8 8) u56 56),Z459,Z459⟩,⟨(R u85 Z1177 85),(R Z6622 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2261 108),Z7431,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z647,(R Z5264 u56 56),Z647,Z647⟩,⟨(R u91 Z1384 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z7665 u104 104),Z2401,Z2401⟩,Z3313⟩,⟨⟨Z773,Z5656,Z773,Z773⟩,⟨(R u91 Z1585 91),(R (R Z7014 u6 6) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z817,Z5958,Z817,Z817⟩,⟨Z1649,Z7079,Z1649,Z1649⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R Z294 u69 69),(R Z4173 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1029,(R Z6317 u104 104),Z1029,Z1029⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7281,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z2949 57)⟩,⟨⟨Z509,Z5065,Z509,Z509⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6726 u6 6),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2296 37),Z7481,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3211⟩,⟨⟨(R u30 Z690 30),Z5388,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1425 91),Z6875,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,(R Z7788 u99 99),Z2444,Z2444⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z6046 u6 6),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z7147 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z348 u69 69),(R Z4770 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6394,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u98 Z2148 98),Z7337,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z565,Z5120,Z565,Z565⟩,⟨Z1250,(R Z6756 u104 104),Z1250,Z1250⟩,⟨Z2342,(R Z7537 u99 99),Z2342,Z2342⟩,Z3263⟩,⟨⟨(R Z723 u94 94),Z5436,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1503 30),(R Z6920 u6 6),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u108 Z2480 108),(R Z7810 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z931,(R Z6098 u6 6),Z931,Z931⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7184 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2887⟩,⟨⟨(R Z403 u104 104),(R Z4828 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1140,(R (R (R Z6586 u52 52) u99 99) u116 116),Z1140,Z1140⟩,⟨(R u108 Z2203 108),(R (R Z7388 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u108 Z609 108),(R Z5204 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1354 u94 94),(R (R Z6789 u52 52) u116 116),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2378,(R (R Z7563 u52 52) u116 116),Z2378,Z2378⟩,Z3294⟩,⟨⟨Z755,Z5587,Z755,Z755⟩,⟨(R u30 Z1525 30),(R (R (R Z6978 u6 6) u52 52) u116 116),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u98 Z2584 98),(R (R Z7849 u52 52) u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3545⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3859,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z980 91),(R Z6201 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R (R Z7257 u99 99) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z472,(R (R Z4885 u8 8) u56 56),Z472,Z472⟩,⟨Z1183,(R (R Z6657 u52 52) u116 116),Z1183,Z1183⟩,⟨(R u108 Z2266 108),(R (R (R Z7457 u52 52) u99 99) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3172⟩,⟨⟨Z656,Z5320,Z656,Z656⟩,⟨(R u91 Z1389 91),(R Z6850 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2416,Z7679,Z2416,Z2416⟩,Z3317⟩,⟨⟨Z777,Z5730,Z777,Z777⟩,⟨(R u91 Z1592 91),(R Z7030 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2714 37),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z823,(R Z5994 u99 99),Z823,Z823⟩,⟨(R Z1653 u94 94),(R (R Z7091 u52 52) u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2797⟩,⟨⟨(R Z298 u69 69),(R Z4715 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1038 u116 116),(R (R Z6334 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u57 Z2076 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z524 27),Z5077,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1233,Z6733,Z1233,Z1233⟩,⟨(R u101 Z2311 101),Z7486,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3236⟩,⟨⟨Z702,Z5401,Z702,Z702⟩,⟨(R u91 Z1429 91),(R (R Z6880 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,(R (R (R Z7792 u52 52) u99 99) u116 116),Z2451,Z2451⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,(R (R Z6069 u6 6) u104 104),Z904,Z904⟩,⟨Z1788,(R (R Z7159 u52 52) u116 116),Z1788,Z1788⟩,Z2840⟩,⟨⟨Z380,(R Z4782 u8 8),Z380,Z380⟩,⟨Z1108,(R Z6462 u104 104),Z1108,Z1108⟩,⟨(R u108 Z2155 108),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z582,Z5131,Z582,Z582⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6761,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2351 u38 38),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3268⟩,⟨⟨Z729,Z5443,Z729,Z729⟩,⟨(R u30 Z1507 30),(R (R (R Z6928 u6 6) u52 52) u116 116),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u57 Z2503 57),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3479⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z935,(R Z6138 u104 104),Z935,Z935⟩,⟨(R u101 Z1895 101),Z7203,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u1 Z411 1),(R Z4847 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1156,(R Z6594 u99 99),Z1156,Z1156⟩,⟨(R u108 Z2253 108),(R Z7403 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z618,Z5215,Z618,Z618⟩,⟨(R Z1358 u94 94),Z6800,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2382,(R Z7655 u99 99),Z2382,Z2382⟩,Z3299⟩,⟨⟨Z760,Z5601,Z760,Z760⟩,⟨(R u27 Z1564 27),(R (R (R (R Z7005 u6 6) u52 52) u99 99) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2589 u116 116),Z3551⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,⟨Z990,Z6210,Z990,Z990⟩,⟨(R u37 Z1970 37),(R Z7262 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z480,(R (R Z4894 u8 8) u56 56),Z480,Z480⟩,⟨(R u85 Z1188 85),(R (R Z6674 u52 52) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2271 108),(R Z7462 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3186⟩,⟨⟨(R Z669 u69 69),Z5341,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1394,(R Z6854 u99 99),Z1394,Z1394⟩,⟨Z2427,(R (R Z7770 u99 99) u104 104),Z2427,Z2427⟩,Z3341⟩,⟨⟨Z784,(R Z5748 u56 56),Z784,Z784⟩,⟨Z1606,Z7039,Z1606,Z1606⟩,(R u101 Z2734 101),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z827,Z6006,Z827,Z827⟩,⟨(R Z1658 u94 94),(R (R Z7137 u99 99) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2803⟩,⟨⟨(R Z323 u8 8),(R Z4751 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1070 85),(R Z6370 u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2106 121),(R Z7311 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z546 91),Z5086,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,Z6742,Z1238,Z1238⟩,⟨(R u101 Z2320 101),(R (R Z7508 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3246⟩,⟨⟨Z710,(R Z5412 u56 56),Z710,Z710⟩,⟨(R Z1473 u21 21),(R (R Z6892 u6 6) u99 99),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2464,(R Z7796 u99 99),Z2464,Z2464⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z6082 u6 6),Z908,Z908⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R Z7168 u52 52) u116 116),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,Z2850⟩,⟨⟨Z385,(R Z4800 u8 8),Z385,Z385⟩,⟨(R u85 Z1124 85),(R (R Z6479 u52 52) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2160 98),(R Z7371 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3074 u52 52)⟩,⟨⟨Z596,Z5146,Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6770 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z7552,Z2361,Z2361⟩,Z3276⟩,⟨⟨Z739,Z5462,Z739,Z739⟩,⟨(R u30 Z1512 30),(R (R (R Z6942 u6 6) u52 52) u116 116),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2537 u97 97),(R (R Z7833 u52 52) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),(R (R Z6156 u52 52) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7210,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u65 Z441 65),(R Z4857 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1170 u21 21),(R Z6610 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2257 108),(R Z7426 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z642,Z5236,Z642,Z642⟩,⟨(R u91 Z1380 91),Z6804,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2390,(R Z7661 u104 104),Z2390,Z2390⟩,Z3305⟩,⟨⟨Z768,Z5636,Z768,Z768⟩,⟨(R u27 Z1571 27),(R (R Z7010 u6 6) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2641 u99 99) u116 116),Z3577⟩⟩,⟨⟨⟨Z193,Z3881,Z193,Z193⟩,⟨Z1001,Z6238,Z1001,Z1001⟩,⟨(R u37 Z1974 37),(R Z7267 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z484,Z4905,Z484,Z484⟩,⟨Z1194,(R (R Z6694 u52 52) u116 116),Z1194,Z1194⟩,⟨(R u108 Z2275 108),(R Z7466 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3196⟩,⟨⟨(R u30 Z674 30),Z5366,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1400 27),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R (R Z7774 u99 99) u104 104),Z2432,Z2432⟩,Z3355⟩,⟨⟨(R Z801 u8 8),(R Z5847 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1618 30),(R (R Z7049 u52 52) u116 116),(R u30 Z1618 30),(R u30 Z1618 30)⟩,(R u101 (R u85 Z2742 85) 101),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5871 u56 56),Z811,Z811⟩,⟨Z1640,(R Z7073 u99 99),Z1640,Z1640⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z289,(R Z4021 u8 8),Z289,Z289⟩,⟨Z1018,(R (R Z6280 u52 52) u116 116),Z1018,Z1018⟩,⟨Z2016,Z7278,Z2016,Z2016⟩,(R u121 Z2945 121)⟩,⟨⟨Z506,Z5058,Z506,Z506⟩,⟨Z1206,(R Z6715 u6 6),Z1206,Z1206⟩,⟨(R u37 Z2285 37),Z7477,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u30 Z683 30),Z5380,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1422 91),Z6871,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,(R Z7785 u99 99),Z2438,Z2438⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z852 u21 21),Z6018,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z7143 u99 99),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2819⟩,⟨⟨Z334,(R Z4766 u8 8),Z334,Z334⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6387 u52 52) u116 116),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z2144 108),Z7318,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2998⟩,⟨⟨(R u91 Z557 91),Z5104,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1247,Z6747,Z1247,Z1247⟩,⟨Z2333,(R Z7534 u99 99),Z2333,Z2333⟩,Z3259⟩,⟨⟨(R Z720 u94 94),Z5424,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1496 u94 94),(R (R Z6909 u6 6) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u108 Z2473 108),(R Z7807 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3463⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3792,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z927,(R Z6090 u6 6),Z927,Z927⟩,⟨(R u37 Z1883 37),(R Z7180 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2856⟩,⟨⟨Z396,(R Z4824 u8 8),Z396,Z396⟩,⟨Z1133,(R (R Z6570 u99 99) u104 104),Z1133,Z1133⟩,⟨Z2181,(R Z7376 u104 104),Z2181,Z2181⟩,(R u108 Z3097 108)⟩,⟨⟨(R u108 Z606 108),(R Z5189 u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u30 Z1324 30),(R Z6784 u99 99),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2374,Z7558,Z2374,Z2374⟩,(R Z3290 u56 56)⟩,⟨⟨Z752,(R Z5504 u56 56),Z752,Z752⟩,⟨(R u30 Z1522 30),(R (R Z6973 u6 6) u99 99),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u98 Z2573 98),Z7840,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3508⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3840,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z973 91),(R Z6197 u99 99),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),(R Z7230 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z460,(R Z4874 u8 8),Z460,Z460⟩,⟨(R u85 Z1178 85),(R Z6624 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2262 108),(R (R Z7453 u99 99) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3155⟩,⟨⟨Z648,Z5266,Z648,Z648⟩,⟨(R u91 Z1385 91),Z6826,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,(R (R Z7674 u52 52) u116 116),Z2404,Z2404⟩,Z3314⟩,⟨⟨Z774,Z5661,Z774,Z774⟩,⟨(R u91 Z1586 91),(R (R Z7015 u6 6) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2703 37),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z818,Z5962,Z818,Z818⟩,⟨Z1650,(R Z7086 u99 99),Z1650,Z1650⟩,Z2784⟩,⟨⟨(R Z295 u69 69),Z4183,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,(R Z6319 u104 104),Z1032,Z1032⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7283 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2950 57)⟩,⟨⟨Z510,Z5066,Z510,Z510⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z6727 u6 6) u52 52) u116 116),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),Z7482,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219⟩,⟨⟨Z698,(R Z5393 u56 56),Z698,Z698⟩,⟨(R u91 Z1426 91),Z6877,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,(R Z7789 u99 99),Z2445,Z2445⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z6054 u6 6),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1773,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1773,Z1773⟩,(R Z2831 u56 56)⟩,⟨⟨(R Z349 u69 69),(R Z4771 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6457 u99 99),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2150,(R (R Z7339 u52 52) u116 116),Z2150,Z2150⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z567,(R Z5123 u56 56),Z567,Z567⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6758,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2345,(R Z7538 u99 99),Z2345,Z2345⟩,Z3264⟩,⟨⟨Z724,Z5437,Z724,Z724⟩,⟨(R u30 Z1504 30),(R (R Z6923 u6 6) u99 99),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2485 u104 104),(R Z7811 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z932,Z6114,Z932,Z932⟩,⟨(R u101 Z1889 101),Z7186,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2889⟩,⟨⟨(R Z404 u104 104),(R (R Z4834 u8 8) u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1147 u94 94),(R (R (R Z6588 u52 52) u99 99) u116 116),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2222 u99 99),(R (R Z7392 u52 52) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z610 108),Z5208,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1355 u94 94),Z6791,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2379,Z7564,Z2379,Z2379⟩,Z3295⟩,⟨⟨Z757,Z5591,Z757,Z757⟩,⟨(R u30 Z1526 30),(R (R (R Z7001 u6 6) u99 99) u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2585,Z3546⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,⟨(R u91 Z982 91),(R Z6202 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),(R Z7259 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z475,(R Z4887 u8 8),Z475,Z475⟩,⟨Z1184,(R (R Z6658 u52 52) u116 116),Z1184,Z1184⟩,⟨(R u108 Z2267 108),(R Z7458 u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u30 Z3173 30)⟩,⟨⟨Z660,(R Z5323 u56 56),Z660,Z660⟩,⟨(R u91 Z1390 91),(R Z6851 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,(R (R Z7682 u52 52) u116 116),Z2421,Z2421⟩,Z3319⟩,⟨⟨Z778,(R Z5734 u56 56),Z778,Z778⟩,⟨(R u91 Z1596 91),(R (R (R Z7031 u6 6) u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2722 u21 21),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z824,(R Z5996 u99 99),Z824,Z824⟩,⟨(R Z1654 u94 94),(R Z7110 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2800⟩,⟨⟨Z300,(R Z4733 u8 8),Z300,Z300⟩,⟨(R Z1040 u116 116),(R (R Z6335 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2093 121),(R Z7298 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z531 27),Z5079,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1235,Z6736,Z1235,Z1235⟩,⟨(R u101 Z2313 101),(R Z7503 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3239⟩,⟨⟨Z704,Z5402,Z704,Z704⟩,⟨(R u91 Z1430 91),Z6881,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,(R (R (R Z7793 u52 52) u99 99) u116 116),Z2455,Z2455⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,(R (R Z6070 u6 6) u104 104),Z905,Z905⟩,⟨Z1791,(R (R Z7163 u52 52) u116 116),Z1791,Z1791⟩,Z2841⟩,⟨⟨Z381,(R Z4788 u8 8),Z381,Z381⟩,⟨(R u30 Z1110 30),(R Z6464 u104 104),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2156 108),(R Z7367 u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z588 u44 44),(R Z5134 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6762,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2353 u38 38),(R Z7543 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3270⟩,⟨⟨Z732,Z5452,Z732,Z732⟩,⟨(R u30 Z1509 30),(R (R Z6937 u6 6) u99 99),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 Z2516 121),(R Z7815 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),(R Z6140 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),(R Z7206 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u1 Z417 1),(R Z4852 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1158,(R Z6596 u99 99),Z1158,Z1158⟩,⟨(R u108 Z2254 108),Z7405,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z634,Z5217,Z634,Z634⟩,⟨(R u27 Z1377 27),Z6801,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2387,(R (R (R Z7656 u52 52) u99 99) u116 116),Z2387,Z2387⟩,Z3300⟩,⟨⟨Z763,Z5606,Z763,Z763⟩,⟨(R u27 Z1565 27),(R (R Z7006 u6 6) u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2594,Z3566⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,⟨Z992,(R (R Z6218 u52 52) u116 116),Z992,Z992⟩,⟨(R u37 Z1971 37),(R Z7263 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2936 121)⟩,⟨⟨Z481,(R (R Z4898 u8 8) u56 56),Z481,Z481⟩,⟨(R u85 Z1189 85),(R (R Z6676 u52 52) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2272 108),(R Z7463 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3187⟩,⟨⟨(R Z670 u69 69),(R Z5348 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1396 27),(R Z6855 u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,(R (R Z7771 u99 99) u104 104),Z2429,Z2429⟩,Z3351⟩,⟨⟨Z796,(R Z5749 u56 56),Z796,Z796⟩,⟨(R u30 Z1608 30),(R Z7044 u99 99),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u101 (R u85 Z2736 85) 101),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,(R (R Z6013 u52 52) u116 116),Z828,Z828⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7139 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2804⟩,⟨⟨(R Z324 u8 8),(R Z4755 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1072 85),(R Z6372 u104 104),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z2112 u97 97),(R Z7312 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z548 91),Z5087,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1240,Z6743,Z1240,Z1240⟩,⟨(R u101 Z2322 101),Z7509,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3247⟩,⟨⟨Z712,(R Z5413 u56 56),Z712,Z712⟩,⟨(R u85 Z1487 85),(R (R Z6893 u6 6) u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2465,(R Z7803 u104 104),Z2465,Z2465⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R (R (R Z6085 u6 6) u52 52) u116 116),Z909,Z909⟩,⟨(R u108 (R u98 Z1859 98) 108),(R (R Z7169 u52 52) u116 116),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,Z2852⟩,⟨⟨Z387,(R Z4801 u8 8),Z387,Z387⟩,⟨(R u85 Z1125 85),(R (R Z6480 u52 52) u116 116),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z2161 98),(R Z7372 u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u108 Z598 108),(R Z5174 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1307,(R Z6771 u104 104),Z1307,Z1307⟩,⟨Z2362,(R (R Z7553 u52 52) u116 116),Z2362,Z2362⟩,Z3277⟩,⟨⟨Z742,(R Z5484 u56 56),Z742,Z742⟩,⟨(R u30 Z1513 30),(R (R Z6950 u6 6) u99 99),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2541,Z7836,Z2541,Z2541⟩,Z3491⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3825,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u91 Z964 91),Z6158,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z7211 u52 52) u116 116),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u65 Z443 65),(R Z4858 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1174 u21 21),(R Z6612 u104 104),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2258 108),Z7428,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z643,(R Z5243 u56 56),Z643,Z643⟩,⟨(R u91 Z1381 91),(R Z6821 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R Z7662 u104 104),Z2392,Z2392⟩,Z3307⟩,⟨⟨Z770,Z5637,Z770,Z770⟩,⟨(R u27 Z1572 27),(R (R Z7011 u6 6) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2642 u116 116),Z3579⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3883,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1003,(R Z6258 u99 99),Z1003,Z1003⟩,⟨(R u101 Z1998 101),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z485,Z4926,Z485,Z485⟩,⟨Z1199,(R (R Z6696 u52 52) u116 116),Z1199,Z1199⟩,⟨Z2276,(R Z7467 u104 104),Z2276,Z2276⟩,Z3198⟩,⟨⟨Z675,(R Z5369 u56 56),Z675,Z675⟩,⟨(R u27 Z1402 27),(R Z6860 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,(R (R Z7775 u99 99) u104 104),Z2433,Z2433⟩,Z3357⟩,⟨⟨(R Z802 u8 8),(R Z5848 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1620 30),Z7054,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u101 (R u85 Z2745 85) 101),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z812,(R Z5954 u6 6),Z812,Z812⟩,⟨Z1641,(R Z7074 u104 104),Z1641,Z1641⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨Z290,(R (R Z4033 u8 8) u56 56),Z290,Z290⟩,⟨Z1021,Z6282,Z1021,Z1021⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7279 u52 52) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z2946⟩,⟨⟨Z507,Z5059,Z507,Z507⟩,⟨Z1212,(R (R Z6722 u6 6) u99 99),Z1212,Z1212⟩,⟨(R u37 Z2291 37),Z7478,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3209 u94 94)⟩,⟨⟨Z684,Z5383,Z684,Z684⟩,⟨(R u91 Z1423 91),Z6872,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,(R Z7786 u99 99),Z2439,Z2439⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z6020,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7144 u99 99),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2824⟩,⟨⟨Z335,(R Z4768 u8 8),Z335,Z335⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6388 u52 52) u116 116),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z7334 u99 99),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z558 91),(R Z5111 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1248,Z6748,Z1248,Z1248⟩,⟨Z2335,(R (R (R Z7535 u52 52) u99 99) u116 116),Z2335,Z2335⟩,Z3260⟩,⟨⟨(R Z721 u94 94),Z5431,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1501 30),(R (R (R Z6913 u6 6) u52 52) u116 116),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u108 Z2474 108),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,⟨Z928,(R Z6094 u6 6),Z928,Z928⟩,⟨(R u37 Z1885 37),Z7182,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2857⟩,⟨⟨(R Z401 u104 104),(R Z4826 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1134,(R (R Z6572 u99 99) u104 104),Z1134,Z1134⟩,⟨(R Z2193 u44 44),(R (R Z7384 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u108 Z607 108),Z5191,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1331,(R Z6785 u104 104),Z1331,Z1331⟩,⟨Z2376,(R (R Z7561 u52 52) u116 116),Z2376,Z2376⟩,Z3292⟩,⟨⟨Z753,(R Z5505 u56 56),Z753,Z753⟩,⟨(R u30 Z1523 30),(R (R Z6974 u6 6) u104 104),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2574,(R (R Z7843 u52 52) u116 116),Z2574,Z2574⟩,Z3536⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3854,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z977 91),(R Z6199 u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,Z7232,Z1958,Z1958⟩,(R u57 Z2929 57)⟩,⟨⟨Z463,(R Z4876 u8 8),Z463,Z463⟩,⟨Z1181,(R Z6626 u104 104),Z1181,Z1181⟩,⟨(R u108 Z2263 108),(R Z7455 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3158⟩,⟨⟨Z650,Z5314,Z650,Z650⟩,⟨(R u91 Z1387 91),Z6827,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z7675,Z2406,Z2406⟩,Z3315⟩,⟨⟨Z775,Z5691,Z775,Z775⟩,⟨(R u91 Z1590 91),(R (R (R Z7023 u6 6) u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2706 37),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z819,Z5966,Z819,Z819⟩,⟨Z1651,(R Z7087 u104 104),Z1651,Z1651⟩,Z2790⟩,⟨⟨(R Z296 u69 69),Z4441,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1036,(R Z6320 u104 104),Z1036,Z1036⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7284,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2952 57)⟩,⟨⟨Z511,(R Z5069 u56 56),Z511,Z511⟩,⟨(R (R Z1227 u8 8) u56 56),Z6731,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),(R (R Z7483 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3233⟩,⟨⟨Z699,Z5395,Z699,Z699⟩,⟨(R u91 Z1427 91),(R (R Z6878 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,(R Z7790 u99 99),Z2449,Z2449⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R Z6066 u6 6) u99 99),Z883,Z883⟩,⟨Z1786,(R Z7150 u104 104),Z1786,Z1786⟩,Z2834⟩,⟨⟨(R Z350 u69 69),(R Z4772 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1095,(R Z6459 u99 99),Z1095,Z1095⟩,⟨(R u98 Z2152 98),(R (R Z7362 u99 99) u104 104),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z570,Z5125,Z570,Z570⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6759,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2348,(R Z7540 u104 104),Z2348,Z2348⟩,Z3265⟩,⟨⟨Z726,(R Z5439 u56 56),Z726,Z726⟩,⟨(R u30 Z1505 30),(R (R Z6924 u6 6) u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u57 Z2490 57),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,Z6122,Z933,Z933⟩,⟨(R u101 Z1891 101),(R Z7194 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2894⟩,⟨⟨(R Z405 u104 104),(R Z4836 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1148,(R Z6590 u99 99),Z1148,Z1148⟩,⟨(R u108 Z2251 108),(R (R Z7393 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z611 108),Z5209,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1356 u94 94),Z6794,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2380,(R (R Z7652 u99 99) u104 104),Z2380,Z2380⟩,Z3296⟩,⟨⟨Z758,Z5596,Z758,Z758⟩,⟨(R u27 Z1559 27),(R (R Z7003 u6 6) u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u98 Z2586 98),Z3547⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,⟨Z985,(R Z6203 u104 104),Z985,Z985⟩,⟨(R u37 Z1962 37),(R Z7260 u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z477,(R (R Z4890 u8 8) u56 56),Z477,Z477⟩,⟨(R u85 Z1186 85),(R (R Z6660 u52 52) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2269 108),(R Z7459 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z666 u69 69),Z5325,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,(R (R Z7683 u52 52) u116 116),Z2424,Z2424⟩,Z3321⟩,⟨⟨Z781,Z5736,Z781,Z781⟩,⟨(R u91 Z1597 91),(R (R (R Z7032 u6 6) u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2729 101),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z825,(R Z5999 u104 104),Z825,Z825⟩,⟨(R Z1655 u94 94),Z7112,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2801⟩,⟨⟨(R Z321 u8 8),(R Z4736 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1041 u116 116),(R (R Z6336 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2096 121),(R Z7299 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z541 91),Z5081,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1236,(R Z6739 u99 99),Z1236,Z1236⟩,⟨(R u101 Z2316 101),(R Z7504 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3240⟩,⟨⟨Z706,(R Z5408 u56 56),Z706,Z706⟩,⟨Z1447,(R Z6887 u6 6),Z1447,Z1447⟩,⟨(R Z2460 u44 44),(R Z7794 u99 99),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R (R Z6071 u6 6) u104 104),Z906,Z906⟩,⟨Z1818,Z7166,Z1818,Z1818⟩,Z2842⟩,⟨⟨Z382,(R (R Z4795 u8 8) u56 56),Z382,Z382⟩,⟨(R u30 Z1113 30),(R (R Z6477 u52 52) u116 116),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 (R u98 Z2157 98) 108),(R Z7368 u99 99),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,Z3052⟩,⟨⟨(R Z589 u44 44),Z5141,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6763,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2354 u38 38),(R Z7544 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3271⟩,⟨⟨Z733,Z5457,Z733,Z733⟩,⟨(R u30 Z1510 30),(R (R Z6938 u6 6) u104 104),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2523 121),(R Z7816 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z945 27),Z6146,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R Z7207 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u65 Z434 65),(R Z4854 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1167,(R Z6598 u99 99),Z1167,Z1167⟩,⟨(R u108 Z2255 108),(R (R Z7407 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z639,(R Z5218 u56 56),Z639,Z639⟩,⟨(R u91 Z1378 91),(R (R Z6802 u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,(R Z7657 u99 99),Z2388,Z2388⟩,Z3301⟩,⟨⟨Z765,Z5607,Z765,Z765⟩,⟨(R u27 Z1566 27),(R (R Z7007 u6 6) u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2606,Z3572⟩⟩,⟨⟨⟨Z191,Z3875,Z191,Z191⟩,⟨Z995,(R (R Z6220 u52 52) u116 116),Z995,Z995⟩,⟨(R u37 Z1972 37),(R Z7264 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2937 121)⟩,⟨⟨Z482,(R (R Z4899 u8 8) u56 56),Z482,Z482⟩,⟨(R u85 Z1190 85),(R (R Z6690 u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2273 108),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3192⟩,⟨⟨Z671,Z5352,Z671,Z671⟩,⟨(R u27 Z1398 27),(R Z6857 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),Z2430,Z2430⟩,Z3352⟩,⟨⟨(R Z798 u8 8),(R Z5813 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1609 30),(R Z7045 u104 104),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u101 Z2738 101),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z829,(R (R Z6014 u52 52) u116 116),Z829,Z829⟩,⟨(R u98 Z1752 98),(R Z7140 u99 99),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2805⟩,⟨⟨Z326,(R Z4757 u8 8),Z326,Z326⟩,⟨(R u85 Z1073 85),Z6377,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2117,Z7314,Z2117,Z2117⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z550 91),Z5089,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1241,(R (R Z6744 u52 52) u116 116),Z1241,Z1241⟩,⟨Z2325,Z7510,Z2325,Z2325⟩,Z3251⟩,⟨⟨Z715,(R Z5414 u56 56),Z715,Z715⟩,⟨(R u85 Z1488 85),(R (R (R Z6897 u6 6) u52 52) u116 116),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u108 Z2467 108),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3787,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z920,(R (R (R Z6086 u6 6) u52 52) u116 116),Z920,Z920⟩,⟨(R u37 Z1879 37),Z7174,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2853⟩,⟨⟨Z390,(R Z4802 u8 8),Z390,Z390⟩,⟨(R u85 Z1127 85),Z6481,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2162,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2162,Z2162⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 Z600 108),Z5176,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u30 Z1319 30),(R (R Z6775 u52 52) u116 116),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2365,Z7554,Z2365,Z2365⟩,Z3280⟩,⟨⟨Z747,(R Z5490 u56 56),Z747,Z747⟩,⟨(R u30 Z1515 30),(R (R Z6951 u6 6) u104 104),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2559,(R (R Z7837 u52 52) u116 116),Z2559,Z2559⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u91 Z967 91),Z6170,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7212,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z450 65),(R Z4861 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2259 108),Z7429,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z644,Z5247,Z644,Z644⟩,⟨(R u91 Z1382 91),Z6823,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2395,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2395,Z2395⟩,Z3310⟩,⟨⟨Z771,(R Z5648 u56 56),Z771,Z771⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7012 u6 6) u52 52) u104 104) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2644 u99 99) u116 116),Z3583⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3888,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1006,(R Z6262 u104 104),Z1006,Z1006⟩,⟨(R u101 Z1999 101),(R Z7269 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z491,(R Z4948 u56 56),Z491,Z491⟩,⟨Z1201,Z6702,Z1201,Z1201⟩,⟨(R u37 Z2278 37),Z7474,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201⟩,⟨⟨(R u30 Z677 30),Z5371,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1404 27),(R Z6861 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,(R Z7782 u99 99),Z2434,Z2434⟩,Z3359⟩,⟨⟨(R Z803 u8 8),(R Z5849 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1621 30),(R Z7059 u99 99),(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R u101 (R u85 Z2746 85) 101),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z815,(R Z5956 u6 6),Z815,Z815⟩,⟨Z1642,(R (R Z7078 u52 52) u116 116),Z1642,Z1642⟩,(R Z2778 u38 38)⟩,⟨⟨Z293,(R Z4043 u8 8),Z293,Z293⟩,⟨Z1027,(R Z6313 u99 99),Z1027,Z1027⟩,⟨(R (R Z2033 u8 8) u38 38),Z7280,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2948 57)⟩,⟨⟨Z508,Z5062,Z508,Z508⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6723 u6 6) u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2294 37),(R (R Z7479 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u30 Z687 30),(R Z5386 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1424 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R (R (R Z7787 u52 52) u99 99) u116 116),Z2443,Z2443⟩,Z3388⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3754,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u65 Z866 65),Z6022,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z7146 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R Z2827 u56 56)⟩,⟨⟨(R Z347 u69 69),(R Z4769 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6390,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2147 108),(R Z7335 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z560,Z5116,Z560,Z560⟩,⟨Z1249,Z6752,Z1249,Z1249⟩,⟨Z2341,(R Z7536 u99 99),Z2341,Z2341⟩,Z3262⟩,⟨⟨(R Z722 u94 94),Z5432,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1502 30),(R Z6917 u6 6),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2477,(R Z7809 u104 104),Z2477,Z2477⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z930,(R Z6097 u6 6),Z930,Z930⟩,⟨(R u37 Z1886 37),Z7183,(R u37 Z1886 37),(R u37 Z1886 37)⟩,Z2858⟩,⟨⟨(R Z402 u104 104),(R Z4827 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1137,(R (R (R Z6585 u52 52) u99 99) u116 116),Z1137,Z1137⟩,⟨(R u108 Z2197 108),Z7385,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z608,Z5192,Z608,Z608⟩,⟨Z1347,Z6788,Z1347,Z1347⟩,⟨Z2377,(R (R Z7562 u52 52) u116 116),Z2377,Z2377⟩,Z3293⟩,⟨⟨Z754,Z5535,Z754,Z754⟩,⟨(R u30 Z1524 30),(R Z6977 u6 6),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u98 Z2577 98),(R (R Z7845 u52 52) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3539⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3858,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z979 91),(R Z6200 u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),(R (R Z7234 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2930 121)⟩,⟨⟨Z466,(R Z4884 u8 8),Z466,Z466⟩,⟨Z1182,(R Z6628 u104 104),Z1182,Z1182⟩,⟨(R u108 Z2265 108),(R Z7456 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u30 Z3168 30)⟩,⟨⟨Z654,Z5316,Z654,Z654⟩,⟨(R u91 Z1388 91),(R (R Z6848 u99 99) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,(R (R Z7678 u52 52) u116 116),Z2411,Z2411⟩,Z3316⟩,⟨⟨Z776,Z5723,Z776,Z776⟩,⟨(R u91 Z1591 91),(R (R (R Z7027 u6 6) u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2708 37),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z820,Z5974,Z820,Z820⟩,⟨Z1652,Z7089,Z1652,Z1652⟩,Z2792⟩,⟨⟨(R Z297 u69 69),(R Z4713 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1037 u116 116),(R (R Z6333 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u57 Z2067 57),(R (R Z7287 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z518 27),Z5075,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,Z6732,Z1232,Z1232⟩,⟨(R u101 Z2310 101),(R (R Z7484 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3234⟩,⟨⟨Z701,(R Z5399 u56 56),Z701,Z701⟩,⟨(R u91 Z1428 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,(R (R (R Z7791 u52 52) u99 99) u116 116),Z2450,Z2450⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z896,(R (R Z6068 u6 6) u99 99),Z896,Z896⟩,⟨Z1787,(R Z7151 u104 104),Z1787,Z1787⟩,Z2839⟩,⟨⟨(R Z352 u69 69),(R Z4773 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u30 Z1106 30),(R Z6460 u99 99),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 (R u98 Z2154 98) 108),(R Z7365 u99 99),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z576,Z5127,Z576,Z576⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6760 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2350 u38 38),(R Z7541 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3267⟩,⟨⟨Z728,Z5441,Z728,Z728⟩,⟨(R u30 Z1506 30),(R Z6926 u6 6),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u57 Z2499 57),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z934,(R Z6136 u99 99),Z934,Z934⟩,⟨(R u101 Z1892 101),(R (R Z7198 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2900⟩,⟨⟨Z406,(R Z4838 u8 8),Z406,Z406⟩,⟨Z1154,(R Z6592 u99 99),Z1154,Z1154⟩,⟨(R u108 Z2252 108),(R Z7402 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z612,Z5211,Z612,Z612⟩,⟨Z1357,(R Z6798 u104 104),Z1357,Z1357⟩,⟨Z2381,(R Z7654 u99 99),Z2381,Z2381⟩,Z3297⟩,⟨⟨Z759,Z5600,Z759,Z759⟩,⟨(R u27 Z1560 27),(R (R Z7004 u6 6) u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u98 Z2587 98),Z3550⟩⟩,⟨⟨⟨Z188,Z3863,Z188,Z188⟩,⟨Z989,(R Z6204 u104 104),Z989,Z989⟩,⟨(R u37 Z1969 37),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z478,(R Z4892 u8 8),Z478,Z478⟩,⟨(R u85 Z1187 85),Z6662,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2270 108),(R Z7460 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z668 u69 69),Z5333,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),(R Z6853 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2426,(R (R Z7684 u52 52) u116 116),Z2426,Z2426⟩,Z3327⟩,⟨⟨Z783,(R Z5747 u56 56),Z783,Z783⟩,⟨(R u91 Z1598 91),(R (R (R Z7033 u6 6) u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2732 101),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z826,(R Z6000 u104 104),Z826,Z826⟩,⟨(R Z1656 u94 94),(R (R Z7114 u52 52) u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2802⟩,⟨⟨(R Z322 u8 8),(R Z4749 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1069 85),(R Z6366 u99 99),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2100 121),(R (R Z7303 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z544 91),(R Z5084 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1237,(R Z6740 u104 104),Z1237,Z1237⟩,⟨(R u101 Z2317 101),Z7506,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3245⟩,⟨⟨Z708,Z5410,Z708,Z708⟩,⟨(R u30 Z1450 30),(R Z6889 u6 6),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u108 Z2462 108),(R Z7795 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3434⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3783,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z907,(R (R Z6072 u6 6) u104 104),Z907,Z907⟩,⟨Z1825,(R (R Z7167 u52 52) u116 116),Z1825,Z1825⟩,Z2847⟩,⟨⟨Z384,(R Z4797 u8 8),Z384,Z384⟩,⟨(R u85 Z1122 85),(R (R Z6478 u52 52) u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 (R u98 Z2158 98) 108),(R Z7369 u99 99),(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u108 Z595 108),(R Z5144 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6765,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2355 u38 38),(R Z7545 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3274⟩,⟨⟨Z735,(R Z5460 u56 56),Z735,Z735⟩,⟨(R u30 Z1511 30),(R Z6940 u6 6),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u121 Z2529 121),(R Z7817 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z951 27),(R (R Z6154 u52 52) u116 116),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7209,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u65 Z437 65),(R (R Z4855 u8 8) u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1168,(R Z6600 u99 99),Z1168,Z1168⟩,⟨(R u108 Z2256 108),(R Z7425 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z640,Z5221,Z640,Z640⟩,⟨(R u91 Z1379 91),Z6803,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R Z7658 u99 99),Z2389,Z2389⟩,Z3303⟩,⟨⟨Z766,(R Z5634 u56 56),Z766,Z766⟩,⟨(R u27 Z1570 27),(R (R Z7008 u6 6) u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2616 u52 52),Z3575⟩⟩,⟨⟨⟨Z192,Z3880,Z192,Z192⟩,⟨Z1000,Z6222,Z1000,Z1000⟩,⟨(R u37 Z1973 37),(R Z7266 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z483,(R (R Z4900 u8 8) u56 56),Z483,Z483⟩,⟨Z1193,(R (R Z6692 u52 52) u116 116),Z1193,Z1193⟩,⟨(R u108 Z2274 108),(R Z7465 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3195⟩,⟨⟨Z672,(R Z5359 u56 56),Z672,Z672⟩,⟨(R u27 Z1399 27),(R Z6858 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R (R Z7773 u99 99) u104 104),Z2431,Z2431⟩,Z3353⟩,⟨⟨(R Z799 u8 8),Z5829,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1617 30),Z7047,(R u30 Z1617 30),(R u30 Z1617 30)⟩,(R u101 Z2740 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,(R (R Z6015 u52 52) u116 116),Z830,Z830⟩,⟨(R u98 Z1754 98),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2806⟩,⟨⟨Z331,(R Z4761 u8 8),Z331,Z331⟩,⟨(R u85 Z1079 85),(R (R Z6385 u52 52) u116 116),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z2140 u44 44),(R (R Z7316 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z554 91),Z5091,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1243,Z6745,Z1243,Z1243⟩,⟨Z2329,(R (R Z7531 u99 99) u104 104),Z2329,Z2329⟩,Z3257⟩,⟨⟨(R Z718 u94 94),Z5417,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1489,(R Z6905 u6 6),Z1489,Z1489⟩,⟨(R u108 Z2468 108),(R Z7805 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R (R (R Z6087 u6 6) u52 52) u116 116),Z922,Z922⟩,⟨(R u37 Z1880 37),Z7176,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2854⟩,⟨⟨Z391,(R (R Z4809 u8 8) u56 56),Z391,Z391⟩,⟨(R u85 Z1128 85),Z6482,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u98 Z2163 98),(R Z7374 u104 104),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z602,(R Z5187 u56 56),Z602,Z602⟩,⟨Z1321,Z6777,Z1321,Z1321⟩,⟨Z2368,Z7555,Z2368,Z2368⟩,Z3283⟩,⟨⟨Z749,Z5491,Z749,Z749⟩,⟨(R u30 Z1518 30),(R Z6953 u6 6),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2562 u34 34) u52 52),(R (R Z7838 u52 52) u116 116),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3495⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨(R u91 Z970 91),Z6177,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1939 101),Z7213,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z455,(R (R Z4864 u8 8) u56 56),Z455,Z455⟩,⟨(R u85 Z1176 85),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2260 108),(R (R Z7430 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z645,Z5261,Z645,Z645⟩,⟨(R u91 Z1383 91),Z6824,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2398,(R Z7664 u104 104),Z2398,Z2398⟩,Z3311⟩,⟨⟨Z772,(R Z5649 u56 56),Z772,Z772⟩,⟨(R u91 Z1584 91),(R (R Z7013 u6 6) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2645 u99 99) u116 116),Z3593⟩⟩,⟨⟨⟨Z285,Z3891,Z285,Z285⟩,⟨(R Z1011 u52 52),(R Z6264 u104 104),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z2000 101),(R Z7270 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z492,Z5010,Z492,Z492⟩,⟨Z1202,(R Z6713 u6 6),Z1202,Z1202⟩,⟨(R u37 Z2281 37),(R (R Z7475 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3206 u94 94)⟩,⟨⟨Z678,Z5372,Z678,Z678⟩,⟨Z1420,(R Z6862 u104 104),Z1420,Z1420⟩,⟨Z2435,(R (R (R Z7783 u52 52) u99 99) u116 116),Z2435,Z2435⟩,Z3382⟩,⟨⟨Z805,(R Z5869 u56 56),Z805,Z805⟩,⟨(R u30 Z1622 30),(R Z7060 u104 104),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2753,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28736 ok28736)
