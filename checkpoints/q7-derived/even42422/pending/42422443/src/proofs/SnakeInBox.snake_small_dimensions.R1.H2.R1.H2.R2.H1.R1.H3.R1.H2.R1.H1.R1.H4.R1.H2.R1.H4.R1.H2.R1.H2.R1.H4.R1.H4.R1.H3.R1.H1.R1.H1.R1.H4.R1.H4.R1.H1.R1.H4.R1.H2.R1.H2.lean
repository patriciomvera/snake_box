import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s27184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021518340046878) (lf 57349) (lf 57349)) (node (lf 128655344124066) (lf 891787500996575240) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490495625) (lf 6051225688587089690638) (lf 13490495625) (lf 13490495625)) (lf 206716307161144)) (node (node (lf 7379454317793297612932) (lf 102262634995770) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466515) (lf 13959618640) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 7231862351899992031258) (lf 16443416773) (lf 16443416773)) (lf 3326221)) (node (node (lf 153935386189832) (lf 756688306724732952) (lf 153935386189832) (lf 153935386189832)) (node (lf 33539064504349) (lf 999907980940656710) (lf 33539064504349) (lf 33539064504349)) (lf 69825498701915) (lf 3457353)) (node (node (lf 1351843) (lf 837761897721184296) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 8117459179931387346952) (lf 1581247) (lf 1581247)) (lf 131956832239784) (lf 3539321))) (node (node (node (lf 1204359) (lf 92367030124555) (lf 1204359) (lf 1204359)) (node (lf 12684992653) (lf 738667312688955404) (lf 12684992653) (lf 12684992653)) (node (lf 14027432133) (lf 7231970431693979353102) (lf 14027432133) (lf 14027432133)) (lf 2072701)) (node (node (lf 9961593097067773902854) (lf 131954817695755) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 516119) (lf 891802890870874148) (lf 516119) (lf 516119)) (node (lf 14363033800) (lf 7305703376888051138596) (lf 14363033800) (lf 14363033800)) (lf 3440927)) (node (node (lf 981886983818403986) (lf 6862963500321660567580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021045) (lf 7305541231908302716936) (lf 139100906021045) (lf 139100906021045)) (lf 1144036915530088606) (lf 3408215)) (node (node (lf 95119098552453) (lf 1080966176693501996) (lf 95119098552453) (lf 95119098552453)) (node (lf 1859779) (lf 96766418878476) (lf 1859779) (lf 1859779)) (lf 201217473626158) (lf 13087211531))) (node (node (node (lf 11074117765) (lf 131954482970668) (lf 11074117765) (lf 11074117765)) (node (lf 855780697969049742) (lf 999876089398845452) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647183) (lf 114359544709146) (lf 647183) (lf 647183)) (lf 8523833439)) (node (node (lf 1155209) (lf 1144031966183538774) (lf 1155209) (lf 1155209)) (node (lf 3825639465) (lf 1112497971423395888) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 8191345250811324891172) (lf 16846135515) (lf 16846135515)) (lf 3309873)) (node (node (lf 121508719730829) (lf 9371720695450234617886) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 96766150443016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 6778806309) (lf 3457381)) (node (node (lf 11342766243) (lf 98964100350004) (lf 11342766243) (lf 11342766243)) (node (lf 98530627489893313900199942) (lf 7231862344203410636812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056403) (lf 878296495806578716))) (node (node (node (lf 11208351879) (lf 900827139937992756) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 990890333842407438) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 107764756545596) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091634) (lf 936856482619195460) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057693) (lf 8117459212916736180292) (lf 68725987057693) (lf 68725987057693)) (lf 3375425)) (node (node (lf 12819095695) (lf 7084324435803647606824) (lf 12819095695) (lf 12819095695)) (node (lf 12819325103) (lf 8117306057544056471560) (lf 12819325103) (lf 12819325103)) (lf 6912794663) (lf 3285391)) (node (node (lf 11342766245) (lf 1112467182413004808) (lf 11342766245) (lf 11342766245)) (node (lf 1477224663142154308) (lf 8191237151226128269324) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 16980549861) (lf 1135014318951071772)))) (node (node (node (node (lf 90119) (lf 878297596123529256) (lf 90119) (lf 90119)) (node (lf 3288703013) (lf 990866690986631176) (lf 3288703013) (lf 3288703013)) (node (lf 1486237360290545674) (lf 6493992582353198022670) (lf 1486237360290545674) (lf 1486237360290545674)) (lf 8389615675)) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741530148) (lf 806234503587856410) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232641372183) (lf 7674638252865355120666) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 1515673) (lf 774702706844860440) (lf 1515673) (lf 1515673)) (node (lf 35738221977645) (lf 990906275217506384) (lf 35738221977645) (lf 35738221977645)) (lf 69825498701855) (lf 3293515)) (node (node (lf 1351717) (lf 864783495485456424) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 8191345235418162102280) (lf 12953559217) (lf 12953559217)) (lf 131956697792680) (lf 3391869))) (node (node (node (lf 1597587) (lf 1144021519011135528) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 882782497342382092) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 8117450176030667472910) (lf 13758931085) (lf 13758931085)) (lf 8389566525)) (node (node (lf 11745222791) (lf 1144024269602144328) (lf 11745222791) (lf 11745222791)) (node (lf 1515687) (lf 936847139790258212) (lf 1515687) (lf 1515687)) (node (lf 14362935448) (lf 7231970443788607258660) (lf 14362935448) (lf 14362935448)) (lf 3178789)) (node (node (lf 51129237069837) (lf 1080969474154692636) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 78074452492296) (lf 106115557138605) (lf 106115557138605)) (lf 53332690051153) (lf 3293533)) (node (node (lf 125906229502117) (lf 9371909854331165917228) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 114358605185036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1974449) (lf 878296495538143256))) (node (node (node (lf 1105927) (lf 1144021519279570988) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 738668407637180430) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 103365099356196) (lf 14966972615) (lf 14966972615)) (lf 17114587327)) (node (node (lf 1712269) (lf 16106913859) (lf 1712269) (lf 1712269)) (node (lf 4362543129) (lf 882808893070671932) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 8117450194722365145136) (lf 14967070875) (lf 14967070875)) (lf 3506485)) (node (node (lf 52228882882575) (lf 837756400163045406) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592303) (lf 114358336749576) (lf 4362592303) (lf 4362592303)) (lf 64328208785445) (lf 3408231)) (node (node (lf 15503515811) (lf 102262635233338) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 8191093036038052151308) (lf 127008023060679) (lf 127008023060679)) (lf 9224480056518695862450) (lf 864776894858919964))) (node (node (node (lf 7305658333200028598407) (lf 131954483036212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460905) (lf 11811577904) (lf 12953460905) (lf 12953460905)) (node (lf 14295916691) (lf 122058407919676) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 5838725143) (lf 139654084452478) (lf 5838725143) (lf 5838725143)) (node (lf 12685107355) (lf 1112510067393658948) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 8191345268403510935620) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 7084333443002902364200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 7305703361494888349704) (lf 17114325167) (lf 17114325167)) (lf 15503777959) (lf 3359091)) (node (node (lf 101716168319113) (lf 16577003528) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 8117504218126684389388) (lf 13490512069) (lf 13490512069)) (lf 16443547829) (lf 878304192522305566)))) (node (node (node (node (lf 286731) (lf 864783491928686632) (lf 286731) (lf 286731)) (node (lf 33538124849165) (lf 1112511162878771208) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925325) (lf 7674584203072756809742) (lf 1925325) (lf 1925325)) (lf 16980599019)) (node (node (lf 9887652997285959254020) (lf 131954483134528) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846777897163571364) (lf 891811142845382682) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967038151) (lf 7305793443383040573466) (lf 14967038151) (lf 14967038151)) (lf 3424537)) (node (node (lf 50029859676187) (lf 1080950782456741916) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311901) (lf 999920075568562268) (lf 68723839311901) (lf 68723839311901)) (lf 105785658228184424664186958) (lf 3244369)) (node (node (lf 55528894341157) (lf 1134999473396383784) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 6493893502061884063756) (lf 1597507) (lf 1597507)) (lf 24428642404) (lf 3359103))) (node (node (node (lf 872488965) (lf 878307491996762156) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 891789696731340812) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 8191246159524894654478) (lf 6376005711) (lf 6376005711)) (lf 16980598973)) (node (node (lf 1171597) (lf 131955624009812) (lf 1171597) (lf 1171597)) (node (lf 1466519) (lf 990890335318802468) (lf 1466519) (lf 1466519)) (node (lf 6241869907) (lf 7674728330355460833316) (lf 6241869907) (lf 6241869907)) (lf 3326245)) (node (node (lf 12684861595) (lf 756691605259616286) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472877) (lf 6936615357632695353352) (lf 139101174472877) (lf 139101174472877)) (lf 6913040483) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 1080989266438029356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 6493947545257412608012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811091) (lf 900827138058944536))) (node (node (node (lf 2617368583) (lf 954870335063883822) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474381430828) (lf 882783596854009870) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750412361) (lf 120957285662756) (lf 53331750412361) (lf 53331750412361)) (lf 17114734785)) (node (node (lf 1712305) (lf 139651063988320) (lf 1712305) (lf 1712305)) (node (lf 8120639513) (lf 990895284127760444) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 8191246178216592326704) (lf 53332555817045) (lf 53332555817045)) (lf 3473719)) (node (node (lf 10551960982613777399822) (lf 900806794946347038) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341883) (lf 7674539163777948139528) (lf 8523341883) (lf 8523341883)) (lf 125909316706469) (lf 3178861)) (node (node (lf 1384489) (lf 1135039060378615872) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 8117360102938608271372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121131093) (lf 107212853477404))) (node (node (node (lf 9740061028098481635332) (lf 878307492936286266) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 12617932860) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 122058944790596) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 10671546503) (lf 1080949682676662296) (lf 10671546503) (lf 10671546503)) (node (lf 16845856923) (lf 936857579513495603) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717661) (lf 8191345275000580702288) (lf 139103053717661) (lf 139103053717661)) (lf 3227973)) (node (node (lf 12953313433) (lf 810740298346299432) (lf 12953313433) (lf 12953313433)) (node (lf 35738222010417) (lf 7231970428395444469768) (lf 35738222010417) (lf 35738222010417)) (lf 16175128777) (lf 3539315)) (node (node (lf 6789194545579406164104) (lf 806234502379896840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646791) (lf 90169483231246) (lf 1646791) (lf 1646791)) (lf 1040503) (lf 963877533244899358)))) (node (node (node (node (lf 1106053) (lf 107213658783784) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 12013633548) (lf 11879686309) (lf 11879686309)) (node (lf 1794243) (lf 7305703364793423233038) (lf 1794243) (lf 1794243)) (lf 17114816731)) (node (node (lf 112711552966797) (lf 963880284506996808) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574692) (lf 846775147242684452) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150857) (lf 8117504225823265783834) (lf 14430150857) (lf 14430150857)) (lf 3162395)) (node (node (lf 102814874558611) (lf 1080956280014962716) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557187757) (lf 6051162634893771505672) (lf 106115557187757) (lf 106115557187757)) (lf 140202699612375) (lf 3391829)) (node (node (lf 88255274414894044227608580) (lf 6862999537914772619308) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 811075) (lf 8117206980551277395980) (lf 811075) (lf 811075)) (lf 200119438573612) (lf 107212852920331))) (node (node (node (lf 4630618117) (lf 1026927928967725100) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 936847138179645452) (lf 11879702695) (lf 11879702695)) (node (lf 647239) (lf 96767358402586) (lf 647239) (lf 647239)) (lf 16980353213)) (node (node (lf 14026924169) (lf 1026938375871692886) (lf 14026924169) (lf 14026924169)) (node (lf 2023591) (lf 999897534573559844) (lf 2023591) (lf 2023591)) (node (lf 6107586587) (lf 8117459195324550135844) (lf 6107586587) (lf 6107586587)) (lf 3506473)) (node (node (lf 121508719730843) (lf 7895981169550786134046) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 8117206978352254140424) (lf 139100905906333) (lf 139100905906333)) (lf 15504007331) (lf 3514795)) (node (node (lf 1368103) (lf 864786792409727022) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8117261023746805940236) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 878288799225069596))) (node (node (node (lf 10134560903) (lf 107214061633582) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 1112497969141694478) (lf 106114751783081) (lf 106114751783081)) (node (lf 184724396580942) (lf 108863462883376) (lf 184724396580942) (lf 184724396580942)) (lf 17047716032)) (node (node (lf 10403111059) (lf 1135032463510175844) (lf 10403111059) (lf 10403111059)) (node (lf 12953526441) (lf 891820486345408580) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 7305793462074738245692) (lf 51133398294557) (lf 51133398294557)) (lf 3440955)) (node (node (lf 12819095707) (lf 1134993975838441502) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 6936714436824497684488) (lf 12953575611) (lf 12953575611)) (lf 134705543946405) (lf 3309933)) (node (node (lf 31339370061833) (lf 126451891093600) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 8117414146134136815628) (lf 44535120453701) (lf 44535120453701)) (lf 8389566517) (lf 131954482839580))) (node (node (node (lf 9740205152083657170948) (lf 107214866743354) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 417811) (lf 13289021510) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 120960238452816) (lf 14295916741) (lf 14295916741)) (lf 3195149)) (node (node (lf 1253401) (lf 711652310450946072) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 990900781685899334) (lf 35738222026797) (lf 35738222026797)) (lf 1135028616763637916) (lf 3211591)) (node (node (lf 1581209) (lf 9371756729744811786280) (lf 1581209) (lf 1581209)) (node (lf 1441187619047669808) (lf 7674728314962298044424) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16175112361) (lf 3424633)) (node (node (lf 102266259734690) (lf 882780298319126536) (lf 102266259734690) (lf 102266259734690)) (node (lf 14027399365) (lf 108861181181966) (lf 14027399365) (lf 14027399365)) (lf 2023655) (lf 131951999082526))))) (node (node (node (node (node (lf 155653) (lf 774711497837576203) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1112497968739041288) (lf 1417261) (lf 1417261)) (node (lf 1712329) (lf 7231817309306648477710) (lf 1712329) (lf 1712329)) (lf 2056315)) (node (node (lf 106507) (lf 107214866939962) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 16577593424) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 7305649328194964455450) (lf 134705007206597) (lf 134705007206597)) (lf 3162383)) (node (node (lf 1253527) (lf 6641602569237720039448) (lf 1253527) (lf 1253527)) (node (lf 68723570860085) (lf 999907976914124870) (lf 68723570860085) (lf 68723570860085)) (lf 53332690034719) (lf 3162443)) (node (node (lf 15235063971) (lf 9297996775047603634216) (lf 15235063971) (lf 15235063971)) (node (lf 12953559225) (lf 8191246156226359771144) (lf 12953559225) (lf 12953559225)) (lf 1080990369708572840) (lf 3187075))) (node (node (node (lf 1335431) (lf 92367030345768) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 806241099718197260) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832771277) (lf 7305757407988951777294) (lf 14832771277) (lf 14832771277)) (lf 8389615709)) (node (node (lf 9961593105863866925062) (lf 131954818703432) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104730989123072213014) (lf 891811143516471332) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 117661972889752) (lf 7674638258362913259556) (lf 117661972889752) (lf 117661972889752)) (lf 3490079)) (node (node (lf 981886983952621714) (lf 1080958479038251036) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399599773) (lf 7674476113383164837896) (lf 103916399599773) (lf 103916399599773)) (lf 1144036915530023070) (lf 3424599)) (node (node (lf 125905692598437) (lf 9297996777246626889772) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 103363488743436) (lf 1613893) (lf 1613893)) (lf 201219084238894) (lf 878287699444989976))) (node (node (node (lf 13221601413) (lf 107213927415852) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 999897532962947084) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 120956614574106) (lf 14027448519) (lf 14027448519)) (lf 14093884496544902398014)) (node (node (lf 11879424137) (lf 125357412614240) (lf 11879424137) (lf 11879424137)) (node (lf 3825639449) (lf 1112503468981616688) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 7305757426680649449520) (lf 14832853147) (lf 14832853147)) (lf 3326257)) (node (node (lf 990895282651873420) (lf 810734800788160542) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 103363220307976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7852564549) (lf 3506533)) (node (node (lf 11745435815) (lf 1135039059573309492) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 7305649320498383061004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056371) (lf 878297595318222876))) (node (node (node (lf 13355835527) (lf 954870335466537012) (lf 13355835527) (lf 13355835527)) (node (lf 11879686313) (lf 1112510063769780238) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 108864268189756) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 2080579607) (lf 1144040762276560998) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 1112503470323793988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 8191246189211708604484) (lf 68725718556701) (lf 68725718556701)) (lf 3408193)) (node (node (lf 14966579343) (lf 1080958479843557416) (lf 14966579343) (lf 14966579343)) (node (lf 12819325087) (lf 8191093033839028895752) (lf 12819325087) (lf 12819325087)) (lf 13208400238163494748198) (lf 3309935)) (node (node (lf 11342766217) (lf 9127223304) (lf 11342766217) (lf 11342766217)) (node (lf 1477220814650114056) (lf 7674737324360576057356) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16980549845) (lf 1144021518205829148)))) (node (node (node (node (lf 155655) (lf 878300894658461736) (lf 155655) (lf 155655)) (node (lf 33538393350157) (lf 990890333439754248) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 6936714440123032567822) (lf 1695949) (lf 1695949)) (lf 8523833435)) (node (node (lf 1206980094170578948) (lf 107215269396544) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916265447589) (lf 1112485875318915098) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 8191147086930162090010) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326223)) (node (node (lf 12416393353) (lf 864774697781821464) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 999913478498795600) (lf 35738221977629) (lf 35738221977629)) (lf 52232909938719) (lf 3342667)) (node (node (lf 29140078370853) (lf 9298023796645367906344) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581245) (lf 78074720927756) (lf 1581245) (lf 1581245)) (lf 1925347) (lf 3416479))) (node (node (node (lf 1597603) (lf 878297596391964716) (lf 1597603) (lf 1597603)) (node (lf 846773498580074636) (lf 882803942651101196) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738445) (lf 8191237152325639897102) (lf 14832738445) (lf 14832738445)) (lf 8389369917)) (node (node (lf 11745353871) (lf 116561319559252) (lf 11745353871) (lf 11745353871)) (node (lf 1515671) (lf 936838890433151012) (lf 1515671) (lf 1515671)) (node (lf 14228717720) (lf 7305757420083579682852) (lf 14228717720) (lf 14228717720)) (lf 3195173)) (node (node (lf 51131384569883) (lf 1080980469271134236) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 5682236760618164142088) (lf 106115557138589) (lf 106115557138589)) (lf 193520556818524) (lf 3342685)) (node (node (lf 125906229436549) (lf 131952938844204) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910645915652) (lf 120955675049996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16174948529) (lf 878297595049787416))) (node (node (node (lf 1006706695) (lf 878300895061114926) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605737) (lf 806234502782550030) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893165199) (lf 107763145932836) (lf 13893165199) (lf 13893165199)) (lf 1148555360443547838)) (node (node (lf 14027202701) (lf 16107724896) (lf 14027202701) (lf 14027202701)) (node (lf 8120705081) (lf 882808889044140092) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 8191237171017337569328) (lf 14698569883) (lf 14698569883)) (lf 3522869)) (node (node (lf 10551816850382935736334) (lf 864777996316704798) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 120955406614536) (lf 4362592287) (lf 4362592287)) (lf 13134604253569890156580) (lf 3424615)) (node (node (lf 15503581351) (lf 1135039059975962682) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 7231916387398939181068) (lf 127008023109831) (lf 127008023109831)) (lf 2007157) (lf 878307490923020316))) (node (node (node (lf 1122313) (lf 107214464286772) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 12013928496) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 108864805060676) (lf 14698602707) (lf 14698602707)) (lf 3547567)) (node (node (lf 14429659287) (lf 138551552344184) (lf 14429659287) (lf 14429659287)) (node (lf 16845873339) (lf 999906875724562483) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 8117504250012521594950) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3547567)) (node (node (lf 1302685) (lf 9297942731852075089960) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 7674638242969750470664) (lf 17114325151) (lf 17114325151)) (lf 1108012517094375590) (lf 3391859)) (node (node (lf 12416524453) (lf 693629112828510216) (lf 12416524453) (lf 12416524453)) (node (lf 110514274869385) (lf 8191291194421656813580) (lf 110514274869385) (lf 110514274869385)) (lf 16443416757) (lf 878307491057238046)))) (node (node (node (node (lf 548883) (lf 878307491728326696) (lf 548883) (lf 548883)) (node (lf 4094009381) (lf 806222408020246540) (lf 4094009381) (lf 4094009381)) (node (lf 1695939) (lf 8117306060842591354894) (lf 1695939) (lf 1695939)) (lf 16980599003)) (node (node (lf 11610988677) (lf 107215269593152) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 936847139119169562) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 7674728324857902694426) (lf 14967038103) (lf 14967038103)) (lf 3473689)) (node (node (lf 85232590831888008332066826) (lf 6641584557038233780252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810925) (lf 5239505895649074839560) (lf 68723570810925) (lf 68723570810925)) (lf 105784551419033653416149022) (lf 3260753)) (node (node (lf 88253503491431971867082756) (lf 1134999473396580392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 7231763265011608305676) (lf 565315) (lf 565315)) (lf 24428445740) (lf 3383707))) (node (node (node (lf 2483101701) (lf 900827139401121836) (lf 2483101701) (lf 2483101701)) (node (lf 3288719375) (lf 891811141905858572) (lf 3288719375) (lf 3288719375)) (node (lf 663631) (lf 8117504219226196017166) (lf 663631) (lf 663631)) (lf 139105067049149)) (node (node (lf 14026924173) (lf 116561319755860) (lf 14026924173) (lf 14026924173)) (node (lf 1564839) (lf 990882085961695268) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 8117450188125295378468) (lf 6241869851) (lf 6241869851)) (lf 3375401)) (node (node (lf 14832345243) (lf 1080956280149180446) (lf 14832345243) (lf 14832345243)) (node (lf 103915996946589) (lf 7231763262812585050120) (lf 103915996946589) (lf 103915996946589)) (lf 6778806307) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 131952939040812) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 7231817308207136849932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 111830139851395718072385586) (lf 131954482806808))) (node (node (node (lf 4764852231) (lf 107214061436974) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381430824) (lf 882803942785318926) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513262256791076936) (lf 122056797306916) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980517057)) (node (node (lf 936845489046913160) (lf 1035953271707844708) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 12953526453) (lf 1112510066856788028) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057755) (lf 8117504237917893689392) (lf 68725987057755) (lf 68725987057755)) (lf 3522871)) (node (node (lf 10551960982613777367054) (lf 1026907583170740254) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228243487) (lf 8117261021547782684680) (lf 4228243487) (lf 4228243487)) (lf 16443547845) (lf 3195245)) (node (node (lf 26940786663433) (lf 1144019866925072448) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 8191147079233580695564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121131061) (lf 1026927927893983260))) (node (node (node (lf 9740205143286557491204) (lf 900827140340645946) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 434227) (lf 13154803780) (lf 434227) (lf 434227)) (node (lf 12544308438262509879364) (lf 114362497499206) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227913)) (node (node (lf 14429708439) (lf 6198817661073102192664) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 936857582130823238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1135028616763703500) (lf 3293509)) (node (node (lf 1581215) (lf 1080962877890134056) (lf 1581215) (lf 1581215)) (node (lf 11806208975238779568176) (lf 7305757404690416893960) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16175128745) (lf 3252619)) (node (node (lf 12550791341) (lf 806241099449761800) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 96766553096206) (lf 13490512009) (lf 13490512009)) (lf 974951) (lf 107212987695134)))) (node (node (node (node (lf 1204357) (lf 1026927928699289640) (lf 1204357) (lf 1204357)) (node (lf 12685025453) (lf 806229005090111500) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 7674638246268285353998) (lf 1925315) (lf 1925315)) (lf 17114816699)) (node (node (lf 918828892453707908) (lf 109957605818379) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516153) (lf 882795691481915428) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 8191291202118238208026) (lf 14430150809) (lf 14430150809)) (lf 3195163)) (node (node (lf 837756402579759250) (lf 756690507358601244) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187741) (lf 6493884492663606050824) (lf 106115557187741) (lf 106115557187741)) (lf 140202699579551) (lf 3490133)) (node (node (lf 95119098552483) (lf 1080962878158569516) (lf 95119098552483) (lf 95119098552483)) (node (lf 1614019) (lf 8190993956846249820172) (lf 1614019) (lf 1614019)) (lf 8523669551) (lf 107214463729675))) (node (node (node (lf 4630814725) (lf 1035935128222482476) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 1112503466565697548) (lf 12819243183) (lf 12819243183)) (node (lf 5302181903) (lf 103364428267546) (lf 5302181903) (lf 5302181903)) (lf 139104664395965)) (node (node (lf 1450127) (lf 131955758227542) (lf 1450127) (lf 1450127)) (node (lf 9076653869361316282518) (lf 882803945067020336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255135771) (lf 8191246171619522560036) (lf 8255135771) (lf 8255135771)) (lf 3178801)) (node (node (lf 12684861581) (lf 774706003769131038) (lf 12684861581) (lf 12684861581)) (node (lf 7084401006900703232156) (lf 8190993954647226564616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8634112179769926238370) (lf 3539297)) (node (node (lf 3154452519) (lf 864786794020339758) (lf 3154452519) (lf 3154452519)) (node (lf 56630151028807) (lf 8191048000041778364428) (lf 56630151028807) (lf 56630151028807)) (lf 2007219) (lf 756690503801831452))) (node (node (node (lf 11208302727) (lf 1135014320159031342) (lf 11208302727) (lf 11208302727)) (node (lf 11879702697) (lf 936826793187762190) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 114361021104176) (lf 16174948553) (lf 16174948553)) (lf 139654890127552)) (node (node (lf 14161207443) (lf 1144039662764933220) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 1112497972765573188) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 8117450201319434911804) (lf 68725718605853) (lf 68725718605853)) (lf 3506491)) (node (node (lf 14966579355) (lf 6420241649148895789096) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 7231862342004387381256) (lf 12953575599) (lf 12953575599)) (lf 1099004218327990436) (lf 3342701)) (node (node (lf 10920724719606218145828) (lf 16107110496) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 40136939708425) (lf 7305793435686459179020) (lf 40136939708425) (lf 40136939708425)) (lf 7852564565) (lf 107212853674012))) (node (node (node (lf 13490004103) (lf 1026927929907249210) (lf 13490004103) (lf 13490004103)) (node (lf 1482931) (lf 13288529990) (lf 1482931) (lf 1482931)) (node (lf 121510330785989) (lf 122059750096976) (lf 121510330785989) (lf 121510330785989)) (lf 3244301)) (node (node (lf 153933305790472) (lf 8412426949922274918424) (lf 153933305790472) (lf 153933305790472)) (node (lf 35738222026781) (lf 990900777659367494) (lf 35738222026781) (lf 35738222026781)) (lf 1135028616360984732) (lf 3227975)) (node (node (lf 105563720745112) (lf 7084387486198430908456) (lf 105563720745112) (lf 105563720745112)) (node (lf 1441187618913452080) (lf 8117450172732132589576) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15369576617) (lf 3449251)) (node (node (lf 128654538801314) (lf 882803942382665736) (lf 128654538801314) (lf 128654538801314)) (node (lf 114912455598217) (lf 114358739402766) (lf 114912455598217) (lf 114912455598217)) (lf 2023639) (lf 131954482855966))))) (node (node (node (node (node (lf 286725) (lf 774711499381112872) (lf 286725) (lf 286725)) (node (lf 33538393350181) (lf 936847137911209992) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399305) (lf 7305604285601620901902) (lf 14027399305) (lf 14027399305)) (lf 8523849851)) (node (node (lf 122891) (lf 1135014320964337722) (lf 122891) (lf 122891)) (node (lf 93091568025198314593337380) (lf 14765416540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 7674584209669826576410) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211535)) (node (node (lf 10268893321) (lf 774702705234247704) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 1112511167039520838) (lf 68723570860077) (lf 68723570860077)) (lf 69825498701911) (lf 3195211)) (node (node (lf 1368227) (lf 9371783751342576058408) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 8117504215927661133832) (lf 12953559225) (lf 12953559225)) (lf 126459139653800) (lf 3219847))) (node (node (node (lf 1597575) (lf 107213658980392) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1112485874379390988) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 7305793436785970806798) (lf 14027432077) (lf 14027432077)) (lf 8389615677)) (node (node (lf 9961593105864873598986) (lf 109964249989192) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515699) (lf 891802894159364132) (lf 1515699) (lf 1515699)) (node (lf 14363033752) (lf 8117360116132747804708) (lf 14363033752) (lf 14363033752)) (lf 3522847)) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 8117197971152999383048) (lf 139100906021037) (lf 139100906021037)) (lf 1144036915261587614) (lf 3539287)) (node (node (lf 125906229469349) (lf 1080969475228434476) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 107761535320076) (lf 55531042054213) (lf 55531042054213)) (lf 1648386739695894574) (lf 878294296514854936))) (node (node (node (lf 13221798021) (lf 1135001672419401772) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365801) (lf 1112511163147206668) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966989007) (lf 122056126218266) (lf 14966989007) (lf 14966989007)) (lf 17114816735)) (node (node (lf 14026907785) (lf 126456924258400) (lf 14026907785) (lf 14026907785)) (node (lf 8120639541) (lf 1112511165563125808) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 7305793455477668479024) (lf 14967070931) (lf 14967070931)) (lf 3391797)) (node (node (lf 1302559) (lf 810734802398773278) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 107761266884616) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3539301)) (node (node (lf 11342766215) (lf 864793389479493690) (lf 11342766215) (lf 11342766215)) (node (lf 98531217821732469624815622) (lf 7674584201973245181964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1859763) (lf 878300893853155356))) (node (node (node (lf 13355901063) (lf 107214464090164) (lf 13355901063) (lf 13355901063)) (node (lf 12953460909) (lf 12013748250) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 114361826410556) (lf 14430150867) (lf 14430150867)) (lf 3252619)) (node (node (lf 5838675991) (lf 16107724920) (lf 5838675991) (lf 5838675991)) (node (lf 12819341499) (lf 990899676335603763) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441861204) (lf 8117504248913009967172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3440961)) (node (node (lf 14966841503) (lf 6641611585233067819048) (lf 14966841503) (lf 14966841503)) (node (lf 17114325179) (lf 6936768480020026228744) (lf 17114325179) (lf 17114325179)) (lf 15504007367) (lf 3342703)) (node (node (lf 97318121808009) (lf 12013600776) (lf 97318121808009) (lf 97318121808009)) (node (lf 1477224663142137864) (lf 8117459182130410602508) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16980549813) (lf 878297595452440606)))) (node (node (node (node (lf 286727) (lf 878304193193394216) (lf 286727) (lf 286727)) (node (lf 4094042157) (lf 999873890375589896) (lf 4094042157) (lf 4094042157)) (node (lf 1679555) (lf 7231862345302922264590) (lf 1679555) (lf 1679555)) (lf 8523833403)) (node (node (lf 1206988890263601156) (lf 1026927930309902400) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702591025317) (lf 846775146571595802) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038163) (lf 7231970438291049119770) (lf 14967038163) (lf 14967038163)) (lf 3490067)) (node (node (lf 1269787) (lf 864774699392434200) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 1112511167710609488) (lf 68723839311925) (lf 68723839311925)) (lf 69825364451359) (lf 3178833)) (node (node (lf 55528357437477) (lf 9371810772940340330536) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581241) (lf 5682236762817187397644) (lf 1581241) (lf 1581241)) (lf 2056427) (lf 3441021))) (node (node (node (lf 873787397950718084) (lf 878300894926897196) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1433647) (lf 882782500765073420) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 7674737325460087685134) (lf 1695823) (lf 1695823)) (lf 14020088513050675216444)) (node (node (lf 927837191354310790) (lf 1026937276360065108) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1564851) (lf 1112503468176310308) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 8117414159328276348964) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 51131384569869) (lf 131951865102364) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 6051171642093026263048) (lf 139101174472885) (lf 139101174472885)) (lf 193520556818512) (lf 3162463)) (node (node (lf 6641602578041397330052) (lf 94566053838892) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 122055186694156) (lf 117111747289221) (lf 117111747289221)) (lf 1007715) (lf 878304192119652376))) (node (node (node (lf 4764803079) (lf 878304193596047406) (lf 4764803079) (lf 4764803079)) (node (lf 11215908654132681343016) (lf 1112485874513608718) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966972559) (lf 108862657576996) (lf 14966972559) (lf 14966972559)) (lf 17114833137)) (node (node (lf 1450121) (lf 13087211616) (lf 1450121) (lf 1450121)) (node (lf 3825541145) (lf 891816092325429308) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 7674737344151785357360) (lf 16846119067) (lf 16846119067)) (lf 3359031)) (node (node (lf 10551960965571011592206) (lf 864777997927317534) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 122054918258696) (lf 8523358271) (lf 8523358271)) (lf 15369789637) (lf 3457383)) (node (node (lf 15503515783) (lf 105561170116672) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 7305703363693911605260) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389599349) (lf 900827138327379996))) (node (node (node (lf 40134925950983) (lf 1135014320561684532) (lf 40134925950983) (lf 40134925950983)) (node (lf 16174817457) (lf 11812134960) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 114362363281476) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 10671546515) (lf 139651063988344) (lf 10671546515) (lf 10671546515)) (node (lf 12819325083) (lf 999906881429028932) (lf 12819325083) (lf 12819325083)) (node (lf 139103053717709) (lf 8191291226307494019142) (lf 139103053717709) (lf 139103053717709)) (lf 3178821)) (node (node (lf 12953313437) (lf 6862999535715749363752) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 8117360100739585015816) (lf 1581121) (lf 1581121)) (lf 16175128805) (lf 3473779)) (node (node (lf 11342749833) (lf 806229004821676040) (lf 11342749833) (lf 11342749833)) (node (lf 14027399367) (lf 8191345237617185357836) (lf 14027399367) (lf 14027399367)) (lf 1135041811574325428) (lf 900827138461597726)))) (node (node (node (node (lf 548899) (lf 900827139132686376) (lf 548899) (lf 548899)) (node (lf 3020201997) (lf 1112467182681440268) (lf 3020201997) (lf 3020201997)) (node (lf 1794255) (lf 8191093037137563779086) (lf 1794255) (lf 1794255)) (lf 16980598971)) (node (node (lf 11611119757) (lf 1135014321366990912) (lf 11611119757) (lf 11611119757)) (node (lf 1098981675520925874) (lf 990890334647713818) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430036119) (lf 8117450182627737239578) (lf 14430036119) (lf 14430036119)) (lf 3490073)) (node (node (lf 85232590957988797898440714) (lf 6862945485923151052828) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 76974940848136) (lf 68723570810909) (lf 68723570810909)) (lf 105785658228184424664121374) (lf 3293521)) (node (node (lf 88255274414894044227608610) (lf 1144006672785539112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 7305550241306580729868) (lf 581699) (lf 581699)) (lf 24428642348) (lf 3408255))) (node (node (node (lf 4630585349) (lf 954870334929666092) (lf 4630585349) (lf 4630585349)) (node (lf 3154436111) (lf 891789700019830796) (lf 3154436111) (lf 3154436111)) (node (lf 5436465167) (lf 8191345238716696985614) (lf 5436465167) (lf 5436465167)) (lf 16980549853)) (node (node (lf 1171593) (lf 1135023667417153620) (lf 1171593) (lf 1171593)) (node (lf 1564823) (lf 1112510065246175268) (lf 1564823) (lf 1564823)) (node (lf 6376087635) (lf 8191237164420267802660) (lf 6376087635) (lf 6376087635)) (lf 3424553)) (node (node (lf 103914386186381) (lf 756691606870229022) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 7305550239107557474312) (lf 139100905971885) (lf 139100905971885)) (lf 15504023779) (lf 3440993)) (node (node (lf 8412526040113556504708) (lf 1135039059036438572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 7305604284502109274124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023669) (lf 107212585238552))) (node (node (node (lf 4764917767) (lf 1035935128356700206) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381414440) (lf 1112496869630050318) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1513262256791076936) (lf 103365904662576) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17047716080)) (node (node (lf 1812127763) (lf 131956697751652) (lf 1812127763) (lf 1812127763)) (node (lf 12416622761) (lf 891820483057057843) (lf 12416622761) (lf 12416622761)) (node (lf 53332555816989) (lf 8191291214212866113584) (lf 53332555816989) (lf 53332555816989)) (lf 3359035)) (node (node (lf 10671579287) (lf 86869472444446) (lf 10671579287) (lf 10671579287)) (node (lf 8523341871) (lf 8191047997842755108872) (lf 8523341871) (lf 8523341871)) (lf 16443547813) (lf 3244397)) (node (node (lf 26940786647049) (lf 131954817892424) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489704943750) (lf 7231970430594467725324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389566565) (lf 1035935127148740636))) (node (node (node (lf 9740205152082650513412) (lf 954870335869190202) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 483379) (lf 16577495108) (lf 483379) (lf 483379)) (node (lf 1531287651155091538) (lf 120959567364166) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3326217)) (node (node (lf 14429642887) (lf 6641539518842936737816) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1112503470458011718) (lf 1548349) (lf 1548349)) (lf 995415378645057692) (lf 3342661)) (node (node (lf 1286297) (lf 810740299956912168) (lf 1286297) (lf 1286297)) (node (lf 1441187619047702584) (lf 8117414143935113560072) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503794345) (lf 3375481)) (node (node (lf 12550791331) (lf 1112485874110955528) (lf 12550791331) (lf 12550791331)) (node (lf 13490512009) (lf 103363622961166) (lf 13490512009) (lf 13490512009)) (lf 974935) (lf 1026927928028200990)))) (node (node (node (node (lf 1335429) (lf 1035935127954047016) (lf 1335429) (lf 1335429)) (node (lf 12684992677) (lf 738667308125552652) (lf 12684992677) (lf 12684992677)) (node (lf 1925339) (lf 8117360104038119899150) (lf 1925339) (lf 1925339)) (lf 16846119099)) (node (node (lf 1171471) (lf 109964249792584) (lf 1171471) (lf 1171471)) (node (lf 466967) (lf 882803944261713956) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 6936768495413189017636) (lf 14430052505) (lf 14430052505)) (lf 3326235)) (node (node (lf 981871590655615122) (lf 9297915703657241051164) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399665325) (lf 6936606350433440595976) (lf 103916399665325) (lf 103916399665325)) (lf 1144036915530088654) (lf 3539285)) (node (node (lf 125906229436579) (lf 810742498980167724) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630403) (lf 84671790792716) (lf 1630403) (lf 1630403)) (lf 201219084435534) (lf 13087014923))) (node (node (node (lf 11074084997) (lf 131952938418187) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 990868890009886732) (lf 11745419407) (lf 11745419407)) (node (lf 778319) (lf 107762474844186) (lf 778319) (lf 778319)) (lf 1139548161054572732)) (node (node (lf 1712271) (lf 117660831383638) (lf 1712271) (lf 1712271)) (node (lf 1515577) (lf 1112496871911751728) (lf 1515577) (lf 1515577)) (node (lf 14967087323) (lf 8117504231320823922724) (lf 14967087323) (lf 14967087323)) (lf 3211569)) (node (node (lf 14832345229) (lf 1080958479172468766) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401697964) (lf 84671522357256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1876069) (lf 3375461)) (node (node (lf 6912548903) (lf 95665565466670) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 6493992581253686394892) (lf 56630687899719) (lf 56630687899719)) (lf 2056439) (lf 878294296783290396))) (node (node (node (lf 13355786375) (lf 878304193998700596) (lf 13355786375) (lf 13355786375)) (node (lf 132503030849705) (lf 936847138313863182) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080978823360118984) (lf 120958090969136) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17047617728)) (node (node (lf 14161240211) (lf 131956831969382) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 936856480001851443) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 8117459208518689669180) (lf 68725987057749) (lf 68725987057749)) (lf 3522875)) (node (node (lf 10671546511) (lf 6641602578033813061672) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 7305649318299359805448) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 3162479)) (node (node (lf 10920724719606218145800) (lf 806221308240166920) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453641) (lf 7674728317161321299980) (lf 44535120453641) (lf 44535120453641)) (lf 7852564533) (lf 1134992876326060043))) (node (node (node (lf 11342651529) (lf 1035935129162006586) (lf 11342651529) (lf 11342651529)) (node (lf 1532083) (lf 13959299123) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 122060555403356) (lf 14832804037) (lf 14832804037)) (lf 3260685)) (node (node (lf 153935386189846) (lf 711652312061558808) (lf 153935386189846) (lf 153935386189846)) (node (lf 68723839311931) (lf 1112510067527876678) (lf 68723839311931) (lf 68723839311931)) (lf 1826911) (lf 3375433)) (node (node (lf 1335331) (lf 837761896110571560) (lf 1335331) (lf 1335331)) (node (lf 12953575613) (lf 8191237149027105013768) (lf 12953575613) (lf 12953575613)) (lf 16174882985) (lf 3473785)) (node (node (lf 128655344124076) (lf 891787497708085256) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646789) (lf 120955809267726) (lf 1646789) (lf 1646789)) (lf 206716307161204) (lf 107212987891742))))) (node (node (node (node (node (lf 548869) (lf 878296496611885096) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 1112503466297262088) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646729) (lf 8117261024846317568014) (lf 1646729) (lf 1646729)) (lf 8389615707)) (node (node (lf 221195) (lf 900827140743299136) (lf 221195) (lf 221195)) (node (lf 11363716799950966136882) (lf 14899634270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 7305703371390492999706) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 1253513) (lf 1080958478769815576) (lf 1253513) (lf 1253513)) (node (lf 68723570860061) (lf 990906273405468723) (lf 68723570860061) (lf 68723570860061)) (lf 53332690001951) (lf 3260747)) (node (node (lf 1859747) (lf 864783493874843688) (lf 1859747) (lf 1859747)) (node (lf 12953559217) (lf 8191291192222633558024) (lf 12953559217) (lf 12953559217)) (lf 131956832010408) (lf 3375485))) (node (node (node (lf 1335443) (lf 1135014319756378152) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 846775145632071692) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832738501) (lf 7674728318260832927758) (lf 14832738501) (lf 14832738501)) (lf 8389566557)) (node (node (lf 10671480967) (lf 1135017070347386952) (lf 10671480967) (lf 10671480967)) (node (lf 1564857) (lf 936838887815667748) (lf 1564857) (lf 1564857)) (node (lf 117661972889752) (lf 8191147092427720228900) (lf 117661972889752) (lf 117661972889752)) (lf 3457315)) (node (node (lf 33537051025421) (lf 1080959578549895196) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 8190984947447971807240) (lf 139100906021021) (lf 139100906021021)) (lf 9371950412022486253726) (lf 3277149)) (node (node (lf 99517413499013) (lf 963864884700430380) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868501719538221060) (lf 108861046964236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1974481) (lf 774702703288090648))) (node (node (node (lf 882795696314450053) (lf 1135014320024813612) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 35737416622125) (lf 12013649934) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448463) (lf 96768029491236) (lf 14027448463) (lf 14027448463)) (lf 17114816703)) (node (node (lf 1450125) (lf 16106913803) (lf 1450125) (lf 1450125)) (node (lf 4362543145) (lf 882808885621522483) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 7674728336952530599984) (lf 16846151899) (lf 16846151899)) (lf 3424565)) (node (node (lf 52228882915343) (lf 837756398552432670) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 108860778528776) (lf 4362592315) (lf 4362592315)) (lf 6778560549) (lf 3359079)) (node (node (lf 15503532199) (lf 864793391090106426) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768159698950) (lf 8117306059743079727116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1728691) (lf 878304192388087836))) (node (node (node (lf 13356032135) (lf 1026927929504596020) (lf 13356032135) (lf 13356032135)) (node (lf 16174686381) (lf 12013830180) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 120958896275516) (lf 14698586323) (lf 14698586323)) (lf 3326211)) (node (node (lf 2080563207) (lf 138554572824700) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559963) (lf 990899682174271556) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 8191291225207982391364) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3506497)) (node (node (lf 122606218076303) (lf 6862972514117985091624) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 7231916385199915925512) (lf 12819226783) (lf 12819226783)) (lf 15504007335) (lf 3482023)) (node (node (lf 11879653541) (lf 9127780360) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 8191246158425383026700) (lf 13490512069) (lf 13490512069)) (lf 16443547861) (lf 878300893987373086)))) (node (node (node (node (lf 548871) (lf 864783491727163403) (lf 548871) (lf 548871)) (node (lf 3288702989) (lf 999897532694511624) (lf 3288702989) (lf 3288702989)) (node (lf 1794253) (lf 7305649321597894688782) (lf 1794253) (lf 1794253)) (lf 17114833147)) (node (node (lf 1206988891270258698) (lf 1035935129564659776) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 134702859460773) (lf 882803943590625306) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134471) (lf 7305757414586021543962) (lf 14430134471) (lf 14430134471)) (lf 3408153)) (node (node (lf 32437673631771) (lf 83570937561112) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311917) (lf 999920069864292403) (lf 68723839311917) (lf 68723839311917)) (lf 69825364418591) (lf 3211601)) (node (node (lf 55528894308389) (lf 92367030583336) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581233) (lf 6051171644292049518604) (lf 1581233) (lf 1581233)) (lf 8389435437) (lf 3539325))) (node (node (node (lf 1089541) (lf 878304193461829676) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 1112496869495832588) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 8117459183229922230286) (lf 5436465223) (lf 5436465223)) (lf 16980599005)) (node (node (lf 9597722761) (lf 1035944475614822484) (lf 9597722761) (lf 9597722761)) (node (lf 1466535) (lf 990882084149420068) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 7305793448880598712356) (lf 6376104027) (lf 6376104027)) (lf 3309861)) (node (node (lf 10537361549) (lf 1135039057962696732) (lf 10537361549) (lf 10537361549)) (node (lf 106115557073053) (lf 6493893499862860808200) (lf 106115557073053) (lf 106115557073053)) (lf 193520556802128) (lf 3277151)) (node (node (lf 8412526040113757855906) (lf 1144008871808598060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172896167502018) (lf 6051225687487578062860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1007699) (lf 878307490654584856))) (node (node (node (lf 1543626759) (lf 900827139535339566) (lf 1543626759) (lf 1543626759)) (node (lf 1369121227842879528) (lf 846775145766289422) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1712209) (lf 114360215797796) (lf 1712209) (lf 1712209)) (lf 17114833089)) (node (node (lf 1712265) (lf 138551552344160) (lf 1712265) (lf 1712265)) (node (lf 8120639529) (lf 891816088298897468) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 8117459201921619902512) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 10551960982613777399830) (lf 900806793335734302) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341791) (lf 7305604282303086018568) (lf 4228341791) (lf 4228341791)) (lf 15369789605) (lf 3506535)) (node (node (lf 8486285992611741450374) (lf 1144019866924875840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 7674638245168773726220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121131109) (lf 954870333855924252))) (node (node (node (lf 40134926082057) (lf 1144021519816441908) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855301943827497320616) (lf 16577331248) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8043744303020015894674) (lf 120959433146436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178761)) (node (node (lf 14429642899) (lf 1144052856904466556) (lf 14429642899) (lf 14429642899)) (node (lf 16845889723) (lf 1112511166905303108) (lf 16845889723) (lf 16845889723)) (node (lf 121510330736797) (lf 8191345269503022563398) (lf 121510330736797) (lf 121510330736797)) (lf 3195205)) (node (node (lf 1302681) (lf 7084360464600666636328) (lf 1302681) (lf 1302681)) (node (lf 35738356260913) (lf 8191147077034557440008) (lf 35738356260913) (lf 35738356260913)) (lf 15504023753) (lf 3506547)) (node (node (lf 12416524425) (lf 738665109102297096) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 84671925010446) (lf 14027399367) (lf 14027399367)) (lf 991351) (lf 954870333990141982)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870334661230632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094009357) (lf 9395658764) (lf 4094009357) (lf 4094009357)) (node (lf 1925327) (lf 7231916388498450808846) (lf 1925327) (lf 1925327)) (lf 17114816747)) (node (node (lf 95118293049477) (lf 954873085252239432) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098979476296319140) (lf 806241101328810020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 8191246166121964421146) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522841)) (node (node (lf 102815008792731) (lf 7084306414808068325404) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187765) (lf 5682227753418909384712) (lf 106115557187765) (lf 106115557187765)) (lf 105785658223678075989245982) (lf 3342673)) (node (node (lf 88255274378863047984037892) (lf 9372080988917983051816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 7674485122781442850828) (lf 680003) (lf 680003)) (lf 200119438573612) (lf 3441023))) (node (node (node (lf 2483134469) (lf 107213927219244) (lf 2483134469) (lf 2483134469)) (node (lf 4228243471) (lf 1112497969007476748) (lf 4228243471) (lf 4228243471)) (node (lf 6375989319) (lf 90170288537626) (lf 6375989319) (lf 6375989319)) (lf 16980549821)) (node (node (lf 11879440521) (lf 117660831187030) (lf 11879440521) (lf 11879440521)) (node (lf 1368215) (lf 999889283538378788) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 7674737337554715590692) (lf 6376087579) (lf 6376087579)) (lf 3457321)) (node (node (lf 121506572230797) (lf 9297915704756752678942) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 7674485120582419595272) (lf 139100905971869) (lf 139100905971869)) (lf 15772475619) (lf 3490145)) (node (node (lf 8412526040113757855876) (lf 1144046258291195948) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 7674539165976971395084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056437) (lf 1135014318682636312))) (node (node (node (lf 9597689991) (lf 131954482987054) (lf 9597689991) (lf 9597689991)) (node (lf 11879702701) (lf 891811142040076302) (lf 11879702701) (lf 11879702701)) (node (lf 184723389923400) (lf 107763951239216) (lf 184723389923400) (lf 184723389923400)) (lf 139654890127552)) (node (node (lf 10109185075051814371347) (lf 125357412778084) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12416622745) (lf 891820490371940420) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 8191345257408394657840) (lf 68725718605909) (lf 68725718605909)) (lf 3391803)) (node (node (lf 10671579279) (lf 1026907584512950302) (lf 10671579279) (lf 10671579279)) (node (lf 8523341855) (lf 6493992579054663139336) (lf 8523341855) (lf 8523341855)) (lf 15369543845) (lf 3260781)) (node (node (lf 31338833158153) (lf 109959216627784) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 7305757406889440149516) (lf 1646665) (lf 1646665)) (lf 8389566549) (lf 131951864864796))) (node (node (node (lf 9740205152083657170950) (lf 963877535123947578) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 417827) (lf 13288128563) (lf 417827) (lf 417827)) (node (lf 14832804051) (lf 122059079008326) (lf 14832804051) (lf 14832804051)) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 7084261376612771282968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 990900775847247923) (lf 35738222026805) (lf 35738222026805)) (lf 1135028616763703452) (lf 3162439)) (node (node (lf 1581213) (lf 9297969753449839362088) (lf 1581213) (lf 1581213)) (node (lf 1441187619047702576) (lf 7305793433487435923464) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16175112393) (lf 3408249)) (node (node (lf 15772115119) (lf 846775145363636232) (lf 15772115119) (lf 15772115119)) (node (lf 14027399365) (lf 107761669537806) (lf 14027399365) (lf 14027399365)) (lf 2089207) (lf 1035935127282958366)))) (node (node (node (node (lf 1597573) (lf 131954482937896) (lf 1597573) (lf 1597573)) (node (lf 11611185293) (lf 806234502648332300) (lf 11611185293) (lf 11611185293)) (node (lf 1053962173398220994) (lf 8191147080333092323342) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9372081034554964132026)) (node (node (lf 25840603750407) (lf 1026930679290298440) (lf 25840603750407) (lf 25840603750407)) (node (lf 516135) (lf 1112496871106445348) (lf 516135) (lf 516135)) (node (lf 14295834777) (lf 7231916400593078714404) (lf 14295834777) (lf 14295834777)) (lf 3359007)) (node (node (lf 981886983952629915) (lf 6641602571436743295004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399665309) (lf 7231754255613330292744) (lf 103916399665309) (lf 103916399665309)) (lf 1004422578034032798) (lf 3359063)) (node (node (lf 99517413531813) (lf 9297969755648862617644) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 90169349013516) (lf 1728707) (lf 1728707)) (lf 201219084435502) (lf 126456924258315))) (node (node (node (lf 13221568645) (lf 131952938606636) (lf 13221568645) (lf 13221568645)) (node (lf 12819226767) (lf 990890333708189708) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 108861986488346) (lf 6375989263) (lf 6375989263)) (lf 2089087)) (node (node (lf 14027202703) (lf 1135024766928781398) (lf 14027202703) (lf 14027202703)) (node (lf 4362543157) (lf 891811144321777712) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 8191291207615796346916) (lf 14832853203) (lf 14832853203)) (lf 3244337)) (node (node (lf 14832607389) (lf 774706005379743774) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401697948) (lf 90169080578056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6778806341) (lf 3391845)) (node (node (lf 6912598055) (lf 8412580087702768582708) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768226848834) (lf 6936714439023520940044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2056419) (lf 774704902311346204))) (node (node (node (lf 10134610055) (lf 878307492533633076) (lf 10134610055) (lf 10134610055)) (node (lf 12953460911) (lf 1112503466699915278) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 122057602613296) (lf 5839167571) (lf 5839167571)) (lf 16913400000)) (node (node (lf 945853788618670227) (lf 126456924405862) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 864792845361676440) (lf 936856486645727300) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332555767837) (lf 7674737355146901635140) (lf 53332555767837) (lf 53332555767837)) (lf 3350935)) (node (node (lf 14966579351) (lf 6862963506918730334248) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 7674584199774221926408) (lf 17114341567) (lf 17114341567)) (lf 6913024071) (lf 3211631)) (node (node (lf 92919941079177) (lf 806222407751811080) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 8117450174931155845132) (lf 44535120437257) (lf 44535120437257)) (lf 7852433461) (lf 1134992876326379548))) (node (node (node (lf 13490266249) (lf 131954483085370) (lf 13490266249) (lf 13490266249)) (node (lf 1466531) (lf 13960110160) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 6493992588950267789338) (lf 16443482325) (lf 16443482325)) (lf 3293453)) (node (node (lf 1261038683667218440) (lf 9297870665461944008728) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504365) (lf 999907975236206643) (lf 33539064504365) (lf 33539064504365)) (lf 53332690034775) (lf 3424585)) (node (node (lf 10699552943005363372067) (lf 1080966176425066536) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575613) (lf 7674737322161552801800) (lf 12953575613) (lf 12953575613)) (lf 131956832239816) (lf 3506553)) (node (node (lf 128655344107682) (lf 891811141637423112) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490495625) (lf 122055320911886) (lf 13490495625) (lf 13490495625)) (lf 1693419988264583224) (lf 1135014319085289502))))))
set_option maxRecDepth 524288 in
private def p27184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a330c661002d345e21d80851a2d34f601f83b28a4b0e6c2924cfd859e34f21eac39d07a90f361ce83cc8c9717dc325446f873e11ba1d8c39b0761037e14080de852b09ec14a4cf58bf233f22b5c5f90ad517762ee8cf487a70e741e943cf873a0f3a29dc3a10a750ebe1cd83ae876f0e6c1db43b587360ed21d9c39b0765125e2fd84969a070e6c681476188e213d2397c7610e5d38e610c8d408ce31bbc3384e37843206c271ac1e70361381e2608e069c67074429e81b09b6b00f46da4dc7884e371a718c4491ae11d8e205841509e91cc639887629c5f03e42524e2d8a9a154c2e44e2b889a12f46c74e29845a1682713c039042a151c3324e258c2a07fa710c0591c41388e0e8855d0b05388602d82ba9c3f36cc03982cd0d953876310853d0b31386e69a85929c3311c470b4e1587b200e470a84568ceb1b7c33a4e17890e03e42514d3f826634fa70ac70f0cf2022a709c3dd08ad38461cd842708fa01141d84e0f8c5613a2706c04d1b6506de0f582ba835f06dc00e81ae9c17178431e4e098c5633c2703c4bf0b911c6621c87188e531ca42cb4e0583de0aea369c2a30dd61b4a34dc7850d3537562c58dd49c070aec030823d015934b625585891a5a15fa700c5890b0e14d42b54d778736109c200803f1aed37fe1cd842107612b4e33886798f0a19e2568cad115a60aea6fec39b008a0eca682c27d1a0937ee31585949bf308fc15d42f384fa0d8c179482b900e20c4124882a9bef09f41794df58b1a17226f9c21f1be306040ff474b8ef61d2a6f7cba9025a31e2361c6df0d8537b623285c88ed71dac2d9442d887210b26ecc02303611a8e39c86a28ea7371465f442d885a318a03cc7530f0a1c3a03bc079000201da6dfc5a7084237b2216cdbf085a18ac63a442d885a37626f6c3f708b910b6211842d1ae7169c6b946ff8ef61bfa6f5c7790e691c8e3bd87229bd306040d94de78742162c20f4de58b1a378e2c585c89bc3169c22e4ddf897a13e26eec1730cb1376e1cd803f07fe0eca38cc433087a33b2347c68f0e31346e68d87529bb310cc6394dd78992047a6eac187040116e62dc85bf0c791ee63dc81730f9537160208dc49ba70e842e44dbf9b7e11045fc4dd1843e35026e7c181035937364c182f712ed36fe0588c630866083405a80bd17c636fc5bf4dcb803604826e4c47109d5370e02081811b851a0636f86809b8f11f427a4dc5843e026a6e1c21f035937061cd84290086155c1d94dbf8062367a6dec4c9023936ee018808c9b731b0438a4db78bf617dc28e4db5830200b26d9c03100e936c6174811e9b5f0e2c32c4dad830208026d5c03f010136a631886370b91369e02e83eb07a1369608484a89b4708746d0c1810361367e6cb808c9b3b18ac10b812d0b2a343c04747298eb21ca26cdc381071a0aea6ccc28104fe00b26cbcd0f0b2936560ea81929b27074412a4d918c421652360c7310d81363e0b1851e9b1b05740b082ba8eb31cc43ac4d8b8852026a292c0450769148629284150a41362620b841d0a3d361e13d82d705291a0e34187830cdd361615582a702d11c2e38584089b071bbc3874d6b8d021b7c38b46738ee619ca3c8cd6b0f2136063428d7f8f0a1d4a171c27505c535f63c987909af712dc0a381129af335d404646ef8f0a1bba6bbc47d076135d634086df0de91ba637486eb0f1d1b1e3bd86c68dab1e4c36a432d825230f2149c5e105b209ec19681a5052535666ac82869ae7100c22e4d718922147a6b7c10702f5356e23b85c89a3317bc1628d5a8d97076c1518d190d6519ae33586ca850f09cc1434d6d8f161c626b5c7930ee935862f78d608d6f1d9c35b4d6989be043c6214d678dca1de63bd87789acb03fc6b1c6690efd0a6613d82989ac307742ff8d5f8d6e1d9c3be4d5d859e17bc13985d30316356e2ff82851ab31b143bb4c3b987604a463347698cd61ba2348c69101fd1d363b3874c8d1f1e2c347466d8cda1da42d946c58f161b12366c66d0d9a0a8a6abc6e50d6b1dec35a47478f261d1a348c6910ef61b926aac60f0b91354e2f482969aa3101c6a7c10701011a561ec89fe8cd319a434a4d4d84fa17dc30d85c89a8717cc2988d429a9709ec149429784f60a5a6a4c60905c309d41704d47831a076a38fc7930e3d35165918b1f07b22c826a1c3bd0ac535060c081fa9a7f130c08e429184f60a4248bc91712de0c044bd4d3d85960b144b74d3b8bc618f269cc34906f20a8c68c86e09a6f12441e74d358eaa1bc63b986f09a07010c68143d1873a0f42699c037040e34c60468d2f849e19e43c286bc9a5b0b746834665811a19ec33286f1075134ae33e87278ec21c9a694c3930a8e00ec1d44d278de61abe39886ae9a4b0b9c0ac811a9a4708cc0514d218c56165a046c0830119347e01d81d507b6347602680748147021405146f78f061bda68dc7850ce134663c986cc9a2f014c0514d158cee344e3c186828d331e0c34c4d118d361e143424d0f8eb21cc433f46ad8ee61ab2686c29d05420dd2685c4dd0bae18b239bc7390e6d342622f848a9a0f17e40e382ba9a0b0d9430d82f29a0710a41d94d0186960de267fc5f719fb072c2b549bf858a0b2c4df4cfb892e03ac2554cf984c633de04a822a99eb0afc139819106120a12679c2bf05ee0dca0cdc19b034200b22fec5ef0bf9) (q (ReplayFast.packedGroup 6 0x174c76a4f778daa1e1a7bac40709513dce01c8d79074d3dc621784569edf00cc7b6c04b00e93dae20e840f013600740ff4f69824e023a7b3c06507a13d960258f248ccb0e4c3324f63809a3c9277fc251085a1b0477f4d1183e2068c0ff475d9a221d727b0ce2101013d7e24b83c9879212aa7aec4330d19398e0258e630ced3d6e10785949eb3051428f4f57825212cc0894f55895e10c436744fb80a60f0a27bc4f7081e13ea7a9c4110401365e6cb80909ea3014c1e04f4f8992056c28f4d6b9ad611627a6c031009635ec0508db300e60d4c071824503761dc27a5c411081e0ba40908f49804e07fa7a3c04d07813d161c984b3010e3c1a7a1cd83074d3d0601c808a9aaf0b1c6ab4f3f8b9e17f279ec6970e75355e0ee8d5706f1184e07180fe8c231844309841e9e770e6c213841e9e7310ac09e84f49e6f174c2ff4df78c1a0b8a1acc3591bed3cd62eb82c9061a0a1a799c5d101fa3cc66b185fe9e5f0d341ba4f2d86960dd2795c4211a790cde19b8d8685e7045c1794f2986963c9e16585ff1ace0dd2792c43508ae3c240514eef810a051c25b8eef014138d602281810aae38d2791c037042a0232790c52908a53c7e781876c844b089404d4f1d86d6192a78dc4f509f612b478cc6211e2f1a343a885949e0312f47804f1582663c4e26184f49e23107427a4f0f8212040c15d4f0d9cc619ba785ce630e193c2634587169e0f1a3438646b18d621d6a782c6750e2d3c0e37d87109e03113428f4eff8e2a115a687c0310b26343c0464efd9ad6023277dc4b30d9d39b60b18e6c9d533aa42454ef9849e029477bcd130d753bd63768d131dbd3bce01080809de31bbc1d34eef8d161c2a76dc5e91db5390672086a6801b003403a467187b600d43384eed87d23702775c6151bed3ba61048ee71d6d349e69381969a3f19d403a46719a3e151c3384ec9898e3b22773c7590d4d3b9636987809dc7131c20f4ee18076151c1d54edf80a610ec0504edd892a0f3a76dc1a91a953b6611980a49daf01741ce83f30e71348e2208d229dab0b142ff4ed389f213d42f186110b913b460318ecf873a0fc439c4ecd8cd60a12765c49109413b262c6841e9d8f1684762c7310d113b0e23e8ec187ce0ec275fc4291b893af62ab81b29d77010c214847d07fa0ec275cc43d0b413ade2a385929c0b078c702410b8216041415d4eb5887a1a32759c3a5111937e611e8df89d6306740164eaf8aae1492756c63f0cb916ce36e85b2897715ac2c0405f80be018415d44b9897212ec23a871b0e051c8622f848b08ea35b43904eab804606ca754c6d30e493a9e0a280a09d4b019c15d4ea3891a11ba750c487078e15742c24e37830238da74fc04b00e53a760fd81ff03860d8412043d38ad20f4a74dc2070119061e0c3853a9d273a4c68b4e998406368274bc43f028e029274ac61505e53a4e342867901193a46340870a9d1f133417881209d1b10fc6bd4e8b83a201d273dc43f1cf53a260c185650a753a1e01381b09cfb081c0ea8e7d1c193a1610381d51b762b4c6d94e8384060232740c157015939fe26585c89cfb2b4c6dd4e7b828e028273cc5eb052939de00c83b29ceb197c32e8e738c1e192a738c16b01591d361b2861b0c950a8e3a682a29cdf061c0ff4e4b8882392a736c44d0a4539ae23c84810b9139a625981149ccf1a040454e6586c237da078c1eb05bd03b607680f10059398e68980a09cc318842cb4e5f8bce121272ec5e70ab5396e1d983b11cb311e42f3854d0b91395e6fb8dd49cab14f41d94e53845a028a728c05d0059393e24d83ce9c9b12441e646718ce20ea2725c04b1a451cfe39f87489c930dd436b86e29c8f12bc3854e458896018c11680ac9c8700740fd45598aa215642e44e418e62168271ec699096638f40894e3f8d3212cc08a8e3d80261a3271dc55d0c7e1672713c5b30dba0b8270fc0310115384e02580a09b6b083c6dd4d7b8096028a6b8c41703f534de374862c9a33112c03180ac9a13041c2544cfb811a00040514cf383da02023c9c2331a2d1e2e0a3875d001602823c4c2330b451e161f883d08f07012c33b8d1301451dce22487728ef7109c69e46d180ba0e746da417f82fe1b423b9c4bd1ae11dc60188e1e8ccb00e4332476f8bf633ea3b6c42f1c251dae2e98d188ecf0e4c713475d810e35ea39cc4491a6d158e2f98562874f0e4c1d343ab87260eaa1d4c3930751122e2fa848a8dd717d468446018bde18022ffc5ef0bfd190e2f88642878f0e541e34115810e04521dfc395077d0f161ca83c487870e541e14113810e044a052c08501490a161398284851309cc14440a1810a02821e0c39507811b7e1a38cf28117020c045408f8106023a048c08301211b7637586dc8d4b1bac35246978dd61a5a333c77b0ccd005e36f80168d631b7c358469d8dbe1a72345c6df0d151b3e3c286ce8d571e1435540d78e72035a38dc7390e3505fe3b3817e8e831d9c3a047018ece1c0239fc78b0ed51cb63c587888e131e2c39f46d78f161b5a34fc7930d3d198e3b986628df71dcc37d468d8f061a32330c7830cc11c1e3c1875c8e0b1e0c39645b38ee216ca381c76f0b651b463b685b288131c1c20446cf8e0a1022353c70908111a36381840885471b4415146678d9e0a8a0bfc6a702fd035e34680d6802f199c00b46638cc6) (ReplayFast.packedGroup 6 0x3dac6e5809aa16735fc35e50b18986047a857c42b026e3e0284cc087213142b61748340a1571c1c35d4f8189f23e0427b4eb183563ac2743c01b1d0d3a2e0248e8b1bb113a6259812909d10f562fc85fb00c60f52854c157023d429e0938b3c9aeb02446ba83a696ab12cc2578b54a14b00e4851cefd08ad428628d84a4a13f17e41ea509d88723d1a84dc431213312dc346407781f2074403b4c9b896612bc64d5097850209f40904e7f87b23dc2266c4cd1cfd39960ff8e6503f54256013811aa1271c3c7f35091803e00ac0d6508f8bf21602846c7070e19421e01c83d9210e3dc2845d0610e19360e1d48d831e41349e01d8d269b2f085c6cb4d39858e34e2777c43f1ddd396e1fe8e5a9c7f021c71f4e3d810e38f2826c5df209933ee21a8cfa9e53173479444ed89da34ea6cec0831b3936560198d949ea310ec7a850458baa411281dc5cf0bfd3da610b8f68993b083c64e40d784f2035a3b5c2730ed540ae162903a89f710ec27d501d86a240aa7e7c21d1f9d38d610c8e349bef0d446fb4ea3898a3a8a70dce1b07513efe215901c8b17010c7df43b788520eda0c3c58b030d3e1e16b8f86866f179419b508988ae421e6c183a8a10b101c2c45083898604cc27c5081895e144a3b0c1290ec11ce61ce87388ec309e413a8e688e2f3f5c3b08f40802f10d41c9808504f209dc02583df006a115c00b87169d8311c47604d8b8086362a795c3eb1a790fee1fd8f2aa0ff01147614d9584ee09cc6ca507d809a3e8283dc42f07ba3f3275bc2091d6d41e625e84f29a4b04c4692507582b641d283bc21b05ca08ec0fc5075899204c408e5073888a3f42838c2331a65042e0858080a0df00ac0fd506d9a2a267a790c4311e4141ae2488e2a9ba70e7c6e9506987fa3702833c0790ed9419601981d51fe5393622484911c9a38ec290506380c63f0a1fcc3f90aae37f2830c395095e10dc346505f898604cc6e3505d895e13aa761c4271d853c4e2158f129a4f349c1d4505b8b563f427a8c3db1ea14166021847d1f7d415e24884a2a0ab10fc0504d1f9a3e1bd275ac4af1d69414e249851ea0a31824316504f8a0e0402826c4df08bd412e2f58d86a093173c823c2cf0bfd411618981910509410e1678600a0530d44814469181c60b243488f2ca0831b546a4503f987204a45d0503d80de077281dc5d3050940e62f28d4aa06f18143214e639cc6387a81ac5ff206718b4818c72d0eed40062209000a05f3c2474b4f278b9a3c9a816c63909f140ae3068642852f0b542f481a5052d40a630685090c85409e02780510ccd40960e58240a04719240b28522a04300f414581e90359407e12782c704a140760a0900c9d3700dc74d501b897a11142914db1898604e46d85019843a06ba6fcc2bb1bf20b940fc501783aa081c12a501580c600b2809c28b03d606b2808ce4b04663bda4cfc43f133d3bde77b824ea01b0104806500f8442026a806c22901350b7616e81f0a01718bc2e44ff3809a0f747f95009856e07c27f9cff30ed9401e16b8290a00b11247265001a002028a783c2ed03f1114e78384529e1b3c340395003809600c422b870f0e1a1c4433c8d130ce6387c0508073024a051407c817a9bb300646ec50018d123ffe39885a29ffb10e47e64e37807a38da7fdc44101453fe602e83d09fef009c0904ff5886a012c22b8ff39e0a01d27f8c3dd0eda3c147064fef8246009c0fc4fed846634be697808e82ab03640aa811c9fd70b541484fe9843a3502695cd2b011d16960b18491015a0f54290822d0aba18fc2d24fe78a5210c422c4fe5807e0ed26cbc62b1b2d1b4e13a834f0da53f8e0de8fe18a62158a7efc43308b13f7617481fc9fa710ec7e94dfd884237f27edc7970c8501e603c85929fb300d41ef83a69faf00e41d34fd587fa11f44cc4fd38dee344c0298f510142121c7ac4fd1884611727e7c18105d207fa7e6c04d07853f2e31085909f93147c7e3c16f09513f16107808c8ec304943b04e67884635ca395c4e91cce1caa7e1c39d07ce1ce27e0c3e91bf9040607486ea81f7040414e80fa87a7019c1e94ea580ca3a927dfc42907613c4e09b8f129f7b1e2c33b4fbb890e38ba7dcc1270f150ede02183b69f6f1dbc2504f37809a0f6c0394de99bd208aa144c2890d8a3cda22fc45f08e93cde3bb8f369d0719e47414fb584be07ea7d9c06308960f3a7d8c7090eed3ebe1f383ae9f5b0f7c22a4fab80323aaa7d4c43308ad3c0e7818456934710ec7a8499f828e384a4ccc427075d24962e885fe9243156402283b6923f09ec4908925133e0c1c48f492592420c0c1808924924309f413d89a313320c544904f9784fa09ec7cb4fa78c6a197a7d2c13f06813e8e66c820d19893e861ef803500e53e7e01c808c9f3b10d40514f9b9496012c4f84f99827e18e427b4f97827e0e2c31c833e9f2b1c3422b478b8d32344c21f878a9e6719e438784569e631554115499d8586038c79949039206267416880ff9e6203fa7c9c2d11e653e46025805316413e3e077802c9f1b06047c5c03d03653e262f58d4d0cb13e1e2f58296993b085c10a8c9c9f0b381c31a847f09ed3e0e31a85e709ed355e1a482490376355a7c0c47f1c0d3dfe6be87328127024c115803d01a534e612481bb1a713df621a84569ef7360c22b4f79841e08241068bbe9dab))) (q (q (ReplayFast.packedGroup 6 0x69e21990a281e3060422580630f0a0fc42b483cf092a03c206bc4d918b6035c03181a70072083c7e2867f0eb21b043988f5b0c421e142ae90b1045a09442cf836d0ce142c606b8ed1034e00e47e2867709b20e4c68c815718f636c462047038b3a19c631f8658897304cc858417f871604c40bd40d789b231cc0d3820f21f20f6c332853f0a8600e47e2867b0ce638340e98f730ce213641c98fc50cf619cc02680730cee1bdc33f875901061bd47ad8ffd213a135c23086070be603940bf866114fa12e406b870282ff09dc0bf50fd8266130c8544e0d87b6383287dc33102f543e626c80b516913bf675b8cbc9bf3164c3ad86811f8927d62498f7489b3069c01c839309b20f5c1ef83d91dfa02d45b4806308960f3c1e887390ad212542ae8b6f086627d4280c083011a19fc33b86790e623d74387859d0a0211624fac9f313ea080c10a821716ae2d940c080f19bf20a2c1c1810901e143b638a90c98e623eea7ebc5e10ab53bf60d384d907ae00e404183931fae018c22583d10aba083c7e2867f0cee19e43ac87310e1e10cc22c90c90896018c1e8855d07263bf2864cf5d1f7616542ce86070462134c7bfc6431efe14aa852c28b05bd3f5e26c83d9016a42e27ddc4330b413bf67ae85010b3901de25580770b11136621981a71f763bf426c84570e1e1c5437787311fae11c4031878507e215742d0822d1a3242660b784aa89b31d9c01c8083072613627f8c43321493bf605a8fbb16811ae677e8f708d1f366c34744d98866115c387870d0e2219e437786f70ce6022c7eb83a90a861b3c23084d918b23fc483d907d059a06f40ed84750e361ae2843c13f09ed1a3e32f865d0c1e192c78e83691a31117e07280fd0d1e117a840c157175d41ae787817a85a70b4c15d500b8a7a16227ddc1a700723f147a9c6790e1e3ea2741c039210e3dc429e870f1d0606c20d3c0b1034d3c0e23884aa9c53402c2424db1887a4262690c44d02c602b25d7cfcf05d22c66098841d023d069e0d38ba88e4b121c0a29080834f02c40d346eb8bf617dc29045a5841a34820d3c3a30b4a0f7c3758431034e02d458d41a787be0f641eb83a30dd62e9c031844b079e0f4424a848f034e15942b480b5164a27741ea83931fce1c3c3868d7f21aa42fc75b8b17163a2c646cd8da902620ba410e8340834f02d44ee844b00c60f442b48565079e123c24a83d5073a069c68c823f1e1e12ac23f85c91c0e163420f8d9b09de05ea0d3c9dd02ae02ac0b9816f1b1a2c5c04384b709563ba423f8b1901be17240f581810b1a0b7c01681a703f51bae1eb86eb00c61ce405a8b268dd702d46a245a58b4a2e82374cf031e8d1a5e37483748b4b10cc2d28063174e3eec87a45a5886643d45d7839308ae1c5438687310b4a3eec84c86970a523ad45d383f111351a5e5f28bb90f0a055c2ae8e288b4b115c38a87310d2e2e9c5d6844b0b491a5e22b870f0dde3f6438886730e1a1bdc01a8ff31e8e41f437581d901ca1c9434b80fc975f43d45d78433004243cc0318e1b08ae1c3437b8db121f243f45e44db1806a012422b87110ce61c3c37783a90a7a0084879806300463a2c87e820308ae1c3c3778fd908e21c543988d7f21e636c45f3844d02c612f429185950c7e188410e85a309e634141168f529b63115c38886731f4203e438786ef1fb211c438686f721f52ebe70d90c9175e10bc876906b17852ebe70d839308ae1c3c3868d7f0dde1bdc7ec847121f22f2484c8baf02ae04cc6d884f71ef2364287cce2b1da2121c7a38bc2a19310cc01a84570e1e1c543778731075214f486490f9045a16842ae878521fa055c09984c3212e05548548d3f06c207cc74381d1036e3fcc51b50fd8726115c38690991f762ed287cd0c909fa115c38786ef1fb211c4386839321fa42647dd8bb508960fc468c83cf07a205bc0ae90f89f77115c386870f0dde3f6423887110ce61bdc7dd50fd82ae04cc3b180aca1f73d1c24384a4a193115c38a873121922eb23c2c44b0f0943e62478f5e8dd73d1c83e80e50dd543262268163097a02b4291822d219143de2618154a11b42342d150f5816a2c52879c1571a7d43c61a181f3067d43b621890eca1df18e432f50ed9c362f22693c62109ed1bd621c868c8ceb10e4367400d806a34a42a3820903aa1bd46938675001943ae3108ddea1d308343158f16a1cf3dec69450dd8a7a4372641c1351905439600681929ba310446e850e3830614ea7ddcf471f7641f286ac08721a943860e8859321bf14f46d050dd83a23686020821f1b41436e31e8656a1b314f42c250d7866606ca679c03d080e33ca86ac4b31eb9434e3ac8598a1a309ec13f81b2a19f067c16a83330521433622b8db99b72093a6afcd5f0c0107a60f481df0575432e20385848217101c08550c98c7e168a70dc03b0a8e082470d4e299c523462863c51b0cb139160a28e44a18b009c0d650c386b634641ae836b0cb10d6e1b4835b0cb143068608a0707b62bd2860c3df07b2280a1eac44b07a942fe1068dfaa17b0f6c6394dcb9b961662857d0af0c5e18d46ad8f129dd30e4c77450b3830242ca85dcf5d0e1906de0f081b6a1730f7c5a350b78ebe168c31f8522a16b021c84d50b385d208740fc4f4b896e144a356c209189d00463568011032d372e8598254826b088417481351e96) (ReplayFast.packedGroup 6 0x32e28c1c21522863c8a696c6491a590026004800f1eb93f2e213847d1f9641e28c0c2151c6a31427e5cfcb133145fe2f485c8a2fb079c1f8838881bb123c06e428d851a15540d7517b8b2a1d6438a876ca2f314f483351778062069a8bad0d50e1945ce10a81a6a2e31d042a54f078eee17f206ec0dd1e0d45be1eb8e10a2db0ff41c4516b8e221db28b4c66d0e7a152a8b3c5571fa945962ab83fd0b11458e02683d90e1e1c3438886ef0dee19cc1d4907b00ea14f42ae81d10b013f2e29e8fca9c870ebc1da84111c85458600d8ea2a2bf07e48aec4110b1a007472d515b806e085404891598cfe1d648abc59322ab14f47ea51538aba07442c3500b8b52402a8a8c2cf03b51ac63588592a29f0e6c01f8d98a29b20b40c78838a297063c3b55149842e08546545147974a00dc62544d989b234a2621c03d225d30ee61d8127025a310a09cc639027145166b5808ca28719fc3ac8592a217048c0a150a7a14e2d0a38bc423220e19dc37687169e0f11dc2374e87835e3a1c8854de384763c1a31dc0dd024118ce261813f05d23e9409086330c76009c06e8de303fd45067128e64a24f110c8935107888a441a89fd12d00b6380289eca5714b2172289dc55d0b0d44e601c9102a26f0614100407787e201da89ac53d21b544ce1fa83cea2631244252512f84f609fc0d6512d8bf2161a895c70f1ef944a6116826e9fef3f3c59e4fdd85d23f740fc841d1fed0b4e13d82d2a24f0fbc22e50db880637d2137c5a904dd0e262d4858884df0e2413743c581760f122dac5b50b7a17dc86d512584fa09fc1005123825a049c64c51218c4235d288fcfbb0e62447638a8fa89fff08b47ff511b82b638c288cc5931a6a0eaa88bc43f0d19434e869867ea22b1c9c27551138a9e443a888c6330c76381c2e48477091e1d8c2378021079d0c8619081fea21f15940c34e3783ca38da786c04b1e19139625784e4a17742ec7d4510d9a2619cc7a6510b86420482884c27b04fa0cea883c4bd1fa544162fb865ca20710d485150ef82b604c41748dd68ee3110402586770cf6344c33980a101461dc403945379d4a1ce21e2c0cd0a6e0f142d4838f21de085459f50ff82b63932877c0390ccb023433f87591e8514de06686650a6e03441e28b490b520e3c1eb81e707b243bc101821704de197432f85870bee183c1b486390396192c4fb8b73092243e678784a8a1df079c2d48039011a19fc3ac90f8a163123c2504537819a14da266c4cd024514de33290b1040614dc2d4838f03ce09bc11d822d07ae197432f85890b0e18fc307854f19fe400432580490e7142c601c908d811a19fc3ac8ff18b520e3c7a1c595166f188432f45378cca0f5c1e289df13c2034459b83d90a6e2cd239fc60b0e7d365e7a184568ccb19940f383c50b520e3c6cb8203019a09bc068822d169210d432e84570c7e42326cbc3c501a203347f88b488ccb0f1429cc0cd16510f260968d96878b03441e483c507be14e433290b1042a313a858c66500960f5c2d4838f00720e8c6dd867b0ce6197c77881d100e203e425584a90bc63e9e23284849de344042f085888ccb0f5c2d4838f03ce1994101826f0cba197c2c485870bee183c1b4864b0a6a072c2b58ecf0a6e0064011827b035919961c78dbb0cfe1d6487f4539878a0f7c0688bfa8a6f16a41c7865f0cba183c0f385890b0e14d42aa85690b9218f42478223095209bc1b48f0e878b03442d4838f078a14dc3b3853921de313a29cc767009600e46dd8f730cee19ec37b867300e603e40d38471095612941f88487134632da29bc3c50a6e08545f84537878a034401c8767034e30421e2c1e70b520e3c29b83c5040609bc116865d0c7e012c80043c58a6e012c0c480d10b52090c01c8dbb0cca3dcc33d853d08e219cc03983c500e914de0f380d10b520e3c29b820304de08b45fd865d0c7e3e9a29bc039034e079c06885a90072023433286770a7a1bdc29b858107e2157429c43c981a216a41c783c9042e3bc41ef90b09de30f2410b80d10b520e3c77890b121df080c01c8f65045a09bc0e88ff4a16343bc6324ef18792085c10a80d1007242c46088c0b1f523e6438784711de142c61e48217040603442d4838f03ce09bc116865d0cbe18fc31c8c651f4f3ea4219908c87930e3c0688039011a19fc3ac83c907ae0f7c858804b07ae00e4046867b0ce619fc3ac85a9071e3e9c1d190ff0cba197c307910103a201c407c84ab095213c40bd851b1e3944062c485870a6a156a87fc3d70b52079c87cc65f1c3a1622858c5a90cbe18842cb85378a7a151c2c481e718210f2601c808d0cca3dcc29e85370cf619cc01c804b00e601d4238876701a216a412183c583a203e402586770dee12942c084870aba0f141e486790e1e3ea4025867b0ce619dc6898af115e611040508d7b0ee3038c1a982350ee1423e116908e8a6f1d9c01c808d0cf21c3c06890b10cca14f42d481e70b12079c2d4838f0a6e423e10c826e8a733ff461645378b52199429e81e7211e3dcc2388f99071e095c0d78e8704f60fc432e865f0b02183c1b4864b19ea072c78790a10a7214dc69f8e64a1633ea46084d5b88fe356a6bac03909e613e423881251ae917c62f885f30b3904e6261813909f137d62d385889bc3108c6f04dd5840237546fa459f83da368a26cc4331ef5)) (q (ReplayFast.packedGroup 6 0xe7c1cd840d09f21212911c39b0ab548862e885fc925724ac49684dd125d487e2fc8584a43b2f7c2a38bc6a06340c48284deb9e7e37ac29745b18efa1ddc3a08d6d0a9616c42394e9f886a3a7a90dc20f04122f1a90cc5891a0e15fa90bc0ef01be11a42504f7f8c0a14241ab8f7e82a313f40a852158ef217fa909c50906ae40da908c30720a1483e2fe8deb0a55481e3e387cf0fc61f6c2e89206a41b1f34016520b859e0912904cc6516e20f7466c52078bfa1e463c8901ca40701f42c250e598ca04ac6204f598816103c2914e67881a106427a4c3b9876399c5d141018a1e04027abc40b07a13d064728eb09ccf30ec5ce812b175538fe27184e111550d6630a83589c4f08341078bd49b9312741e88496838b07148724cc3838602ac1b34b65888e35ca0a1c4911c6205940a14acf810a344c34680a1095a3d623b0c4451ccd1c5e25e87168d3b130c901414387a643e2001c69d0cf21c3c001811587ae3ea2001c67b0ce619dc37b87610062000c0a18115085e0f7402691391e8d045633c870f0cee19fc3ac8cc3085a0452001c0310cf21c3c33e87270cf619cc2948c69025212cc1dc8ecf0922012425484a101f211c403984eb08a2000a0a1c4b3025216a433b8089021a021c2678f5d02861f5a3b0c52918d22b3c3b080cd0cfa1c9c33b81290966021c8f884eb08e2128437a849116e52b3e21986790e1e19fc3ac8677022b04547ad47618cf21c3c33e87270cee04a42598b65020e10cc25581151b911a76094808f1e82463c791820f18aa03345b88e3516b104563b090d480071d8400190d50ced000e09484b3010e022c7a0918f00061c2c22b869d07c63d5c08a86fd0daa0dea3b0c52918d204a4003839507320e5c045867f0cee1cc434c8e3d1c7e1d8422b8145069e0f5c72686230c4e2b3c7135143886a1bb43788d130dee1c4476f89a30a0e1152739c19f1ce543960e0802c9e23070c12046bfa286023a0ccc4111e21065601986bd0d7e1aac33990e4800b066400281948c3b18747325115a22a1d5a902c5b70b7e156a901c39d0886107a153c2b3054e07c27a2c4351e8a115a8c8cf5d2321446e264911a80f301e47ef5183888a11727dec54723053b8e207839b1dc6396a6a3d05502523ef2122c1bb048a351a81cc5bf0b82125c15b856a9ce70b5481c4d5984f60b5415d49af86d239ca1bdc34f1a910dde1bd829b06ed26a61788dd48c3f105420b861e934f174c6ac8ed492cf359c76a494186920d1c4b349399272269c49d850f135d24e64d489390a0a25024d4c5070a1226a2900c0631a41347601981d51a3946261819188a3ff100c255478988821e2275ec0451d79453e1a8914e851b07ac14640dd899603723c2c0630f093b4e20e8ed2a3fb0fdc70851fb888a35ca8fcc6bb049d44e68d880729c2f11f470b4fad897a3ce2785c43500963c2c7d64fe5881e147a37ac3950de9393e1ec913887d70fac02e81ed0aae36ac7958fe50816393a8fbc4070b0d47d601981d500e93dbe215813d1b893c160ea8f6e9d3f115c7828e9ea3e70ff42c351f18c4247be1c785a90cbd47b638784d31fbd47ae1e280d69dcf3b9c2c951e98b26479e6c087929beb14f46fa4d9386da364a8f2c4711e353b662208ed8a3c70fdc82c51e188860fbe1f78de09be308746f851df806e023286bd0d703614776257843f010a3ba21b3c3670481476e10a820f193d47665e5820917813bde77b80a29deb051477a51d78442362a273c529095e139c39387131fcd47561198250a3a7035c06951d180720e4c04191cd89661a3433b90548ee319dc6898e4b0ee147267e180191d85059e0b38522a3671c3c8c9cd7f217d463e0948e1ea317049c5f74e539a26394a755c03d1d5602028a7c60d05c14156094808a88db049c105809081df11b407780de844b01041124f9b809641527bec03722053c7e78f907a93f70f147be91cb019a27ec0188f9b0d0a19e40468e1f042e04948d98ac89f37472c1e280cd13f610d48e78d7a9efb0f148e58a52988747246218a4b231e277c8c9917698870f148e4827f04fa0a0421a8f7d0e1e1c3433c8d1318862a747cd8f25014208b40a2912503f21074101821b0246023c54c812715113e6e024914f1f35310e7be870d1a2610d41e2918b04324734621822d1af627ea8c5d18b239f08b48e6c27f04fa08640fc518b808a0e6c7be870d1a2610d413f82812316028a8e5c04503ce3af28e4c215006e440c52351c780c6112c1e851c5886a35ea8d6c4c904fa0a048d651c387be3ea47848e4aa38300d44f251bf83aa34ca80ac27f05020e7480a51bd820e12aa8c3c133230d46ee24b84a8a3733dcc8dbc471236b041c20384aa816f02dc06b51b384fa09ec1c38223067546c624380f9095146be1fe83b2a35b056c09150c9a19219fa8d5c0450aae06d28d4c70f0e1a19e46898cfaa34f192c32a5163806a458a8d2c3d91c35468e1ec91a180a6467e1198f24a33b0f7c70d519b861625b28ccc0d714e5465e10f9195855e0ab413f827d048207e28c9c3c514a6085471a8a4a9547085455151918e1a3f7a8c7c21918853af613f827b1d79310e0f28c4295af0f7453c46958d2a27ec1ee8ad68d2b0f7c34a4e5184fe0a041ce8e50a31b04dc8c3405780ae453a8c5c049005946262ec9050a30f130c84b51859c6a) (ReplayFast.packedGroup 6 0x288c62a813b071644223c8c7dd0f2216a402b82030412083450f8a99232a169c06b8a9d0fbf04ec6c547dd841e015a3c8c057041e015c101827f04f61e442bc81b5008228623c8c5a900ae080c13f827b035a3af40208a2b232a169c06b47839552085451c477b8ef6085410b8a988ef7287c1098a268c1b18342ca47578f0636ea306c75922390cf610d833c80af16a402b42718f2236d2049c0310126023202bc5a700ad093611984411ded015e02b8a7e81272b4c70640578126074415782a50ae615e42be805703e209348e3919913ca09fc13e8dc1008a09c41d98411040208b412786bd0d8219e438a8dbb0eda28ca126c2af055a090412687570ef6011430683b28ef72aec52984330466012c77b424d855e0ab412089f313be08cc12691f88eaf00d41ef8ff5148d0d461ef8ff484e32afc511405783da015c8cc80c104e20d445118a131456287c36ec0a51d6d0d461388a6b23be19fc33b87590d821cc42ca85d306a1015e15782ad00ae376c120860d88224492052c4330ea21c1c2f8875b0d86344c11987891a460294128901f069a002428690270c163f6a2e9c4330be2344c11987891a460294128901f0c0a0d34004850d204e3f6a1a8ca4b1d6e294a180c03d21a10936119827f04fa344c3838d230f263eec02489ff0aba080420b83d083f33f8c04cc5310e921c242a5409782e63462049ca7f14d6024c13f827b012e3e5c8c381f9024a04f45388a65143202647b486bf0cf214f43878fa907ae09344f2877b14e63adc7c58a66849b07541ef8a671d7a29ca0fcc09314d6025c7cb918704f629c453280990b2a164c310853d123e13dc23881f9143208ac7b48ebd1f1a19ec53989e50de23f620fcc0c1245e27940ea8a668133461c53287510eb6344c3408f69143203044f28e4b0162291a04bc433150a025c04c8a190106367453881f90c4216546cf87510eb61d6400386810e2a3d7404784d51fbd026613e827b013229c41c582210675026654285c30b760bd431590bf0c7a1d443ac8715013204ac53291ad1fce2a1a04cc7dd0fbe43547ae8a65095a425a04bca850b8616ec092824d143204bc09d8a650c7a29c404384b30c5642fc78b875707260e54422872714e629e404c80971d8213aa126c125010636740478a710cfe19dc33c81310e621c3c5328fe71f5212cc71e8a8707ae1bd40a28e4d14f107e613e827b07160cfa049ca6b0b8616ec53f83510ba60bd4049818903f208ac09e863d049a18ac542424d9b9a0c044c541f984fa09ec4af895d05ee0c0c180896081270bd409282af055a10cc36e81f9049a287c75e8a2b0c1a035c77b82410092256c40480931b31093617a85c30b7604f431e8dcd049a1af46bf90bf0b262ac429e922e83f30bd413f827d045a08cc0fc809504563af430646dd811e19fc3ac86c10b2a48c412a460d9426035c51545d384fe09f42e9822d0c1a3e5c09d838b0dba08cc40181f9043a287a401d1250822105c2198131024a09f413d808f0d7e19fc33c853d0eb21c3c2ca8fa90c420f5c19e821d15122ac452591d11ce239dc54e46dd8ba618347cb822d0466291c06b8a73026204ec13f827d0402015c20b8e7100c61b7450589ed13ba27fc25980871d361e4637a86768dbb00cc7f98a788c1b08b41198a4f01ae449456484171d7a015c7388a9913ee018c019860c8ba7049415782ad0ba61b7454c8ebd1592035c1208a4f12b63fb404a8a268dbb174c15782ad04fa09ec7cb813107161b7412080d714ce3af410e8ae7151e2014401833d096610cc78c46dd84fa09ec4b4895b1282259415f833906ea25ac37285d90d8e0a122e9c5d314e118367f98acc8ba734cc0928f97027604c41c58a3f143610cc04384b3049e1af435d8d7f0d9e38f42ca88111e52208a1a8c35104fa09ec81489170602174c18183071225174e13e827b12da0c5448a435184fa09ec410835112f625b448a86510ca626144c0898312fa18142e98ed509c240ca1a8c8210c1a1b743c8891b05360d444d389890ca226523c8c6210ca619342ca8811101e26344c487511bee3b5484d87909237208430686dd123635244c5491b8ca2453c6a489968dbb1b6436e87790f1e3b544c486531236264c8c484e1131d183613d896f12261944329897912ea25dc4b8860d06a2173427082e11eee18b2410c27d04f620844b6834712ea0b2c568c3750dca259e3bc860090430afc4b3834706ea1b9437087790daa35f476a8ad10c4219342ca8821104626543a88df721364072568cd491325259e1b682af055a0a94158827d04f6257c48a896713060cfc919919b15a148ce1b6827d12ce09f413d833f0b860ab44c086590ed6192c0c48ddf085608aa8cdc27d09c225f24b3c2bf0c9a26144c089671e5d40a613e827b20520bec8cd502984fa09ec48982f7122924de029843b04663bda48ec2c5134d0c0613e827b0ca2194c4cb898312ee264c4c883011daa24743ba816d1afa40a449b4195862a06526e6c27d04f63734918c27d04f60bf4186896ca3bf3f148ef8039153948be02090d0a45b10d477b4abf957e27cc915c3dd00621ae2693c67f07561d642388d270b3109161ef8035009610d422b8f251d3e3fd438681bb059a344c12280a10d6648a61a980e30d99489e1ef8e9e9af310442c68e5a875700e46bc83aaa44b)))) (q (q (ReplayFast.packedGroup 6 0x1e0a661c25b1985097612e8e3c8ee300c43b84e8387b23a0a078c3d501e118ce8c386329da710447694e01a25a3802765c03722e53b1e8c690ae8ceb0e5433a4ebd9d7a22aa760c02908320484465887f0fb222c46b487fa82bf1064209815f20a51f0661d87c08fa305dc3e847f5899e12123f7c7f5074a1fba75ec3a511853ace1cd839f1cf317ac242412798c230f40938ba49cef0804739c2211a0939361cd8125081a007c807832c9c7b0da47884e158b1e063c418833310bd38362f4855a933b1fec3d988e5116226744344ad78056007c2f08ad69bff100c8c14df9803e00940bc80809bef106c8374dcd881a007c6e64df1a3b647626ebc8d50b1e239a196c32d17490c5e18b81fe9b9b05dc04d4dc98bc612126d5c3a1073a33d20c5d14d031606344334d51803e00946a84d6d804a104c6b5c173015935962fb860f1ba50a1615f82849ac713743e84d49908623ac18788929a6f207c0c788689a630e6c5bd839b073a33941ee8ce09887071c2b54ad78bca06ca569c32703fd2b3612588a3159315ec40f4abf8bd60a6255dc85f060621c2182ceb311110be618282f905fa211a182c831060a225217fcabb10620bfc42f4abb85f20bdc4164aa3a4521acc0ed4a998876020c70a4a979e1e0b7a54ac89510da0bdc4424a918f9621c41838894951f01748994a8d86d20802544c42708fa3eba07dcf3d01f52a1e0ad8dd6950b00d41ef8d82865b0cb4637446f8032006c247846f082a0f3a394c58b1a0611c429e872909d529e6107824d046600046984a239ace288a4d3c2d1134d29c65ac8f651815299e1148d8a94cb02942ca492f8302087481046c98c2a18f2264c5cd1e4e17fc1508d6482cf1324226816681fb0c2c14386c90d8a19a43718d0d01f9096612c892e94af41043ba4a4f85961802525c4f11a750d8e2198452822f045c1b18468866b0cd47394a27833e3faa511c34906e5287e0de81dc94370ffc6d54a199e66023a404c22101a50b8e30488088297043c17140e79c0a101c7b0405f80be02b204fc09f01ce052a505c7bd0f8a063c3e949ff8be606fc914480989c22022369c0e30da527ee01d8d9693ef392c11984411d8d27ce0d18d4093db17ec25449d1a05e3f9a4e5c16302f5270e1c5865e932f10d48a249959ad63a6a4c9cd6b1f892636689868d001e348a4c5c5fb094126162fd85f90799260e7e28d151a4512fe6e384bf098226067168fd492fb109c25f84c11c5a0ebc241897c828712f40a1497d882a107470385650a76008c1e8497b89ba46224bcc40d082635ca4bbce250b9125d60ea80330d0525c6215809a8db70fa423d89988b5f03ac6e444739ada1cb42d7847285c70d3c171814f0d461b6a4b7c1bb0492076a4b6c3491e4d25ae29484af08a525a610785930ea21d6c68986811a4600047e2496580ba0fd40404961841231524afc20912bb0754808495b87ba39f24a0c43507be3dea497c2d9038607c23aec75d133d24ae2ab83fd0a49187e26386450c3e148a48fc1b503d639e248dc3d91fa61bb22c6c4791bfd0bae2c682eb1be1245e2f28294922b134c7ad468380963db43418d22922714f46fc484588023842411c2151b7520860429116902313747bf480f81fa358c76a447589c20c5423a480985a2200e2e690348e3b0b2c796471b89c234dc79742858bb20c3414245d7857e177c826830b0e3a19ac14340f581ea3e3a234c3271dd50466234811901bd11d62eb82870d9219ac38d878f08ea16be2d7862c8f23046c3958a728f170f6c7e6478387da0f42395ca6b01a21caa3bdc4410e151cae53f8a6b017629ac1e2833d0e56284c4ee804b07be136479291cf143d1cae0638a6a867b0334535411b94d6033408d80d114d509fe2ae8fba823729ac05d8a6b04fe0cf408d8a0514ba472c8d68b0b087e00c4044827d05021e0c04686771a2635ec3bd8f9a823746b413f89fb0f22046c395477b828a08b4091841d22491cae8c3872b0ef60e1c10d91088ef7015c2e185bb0c7a47c4497472b811619fc3ac808902621dec7f844e9895e14a4395411b84fa0a04092811b028a27945238a67150e3c8c68a8f9a867b29ac13f8a7f13f6310c19e878b09d2203a3c5ca6502522a12274c9e509d22a24791821522b113a65238a6723923c8c8368a86867b29ac13f89fb0f22022c33b833d1006204427480890ef620247ea44e994c22a543c584e916212046535827f1886203e56b89e4867b09fc4fd8791011619dc621833d10220f744078af914ae2a4423e8427027e1e2c27a84bd160120467cb8a0a901f0cf413f89fb0f22022c33b827f13f613a44078f9714c1203e407878b1f2e2a52407c27f1622456c55c48098a7a1afa274d1c915090cf61c3827d04f613a4310833c89d309fc4fd8791011619f4393867f0eb2310c40783dd09d2202454444e987ae09fc25984e909d614a42388595042a2a8c7658ab8901f1e44045867f0eb227c4404c2150b29200e13f89fb0f2209fc04489fb0ef6022c33f8759100637ec54648038966170c26785bb0c7a022c33e872700ae09f413d91f10e5613ac00184711256270c4e582f702ee27423eec13f1b8d1e46018803713e109fe0638a1880af169c2d4879100ae080c3ee8a9704fe2aec06b919484ff015c101827f04f646aa3eec7910b52015c10182150426) (q (ReplayFast.packedGroup 6 0x1ec632682430bee106c17a87b1110a186c817886d06120c2c42387e103e6025442d822b049227cc41347b185ee0be4836886c860b040402b864d11d60b2c30087810ed21ddc36287750bee0e841cf839d11b20e9445a830510da17ac6a685c9110a191418982f520960a54369c2ab23750c4e1a38374860b0b2c32685dd108e0c141ba8349068e216c0f98884860b09cc16582f506160bdc3f088850c3607cc179885b0ffe0924413857311c227fc0ba87b68323015c0808191112a445c42683048323222c08088930bde077431085cd062622341d28f3f11121ddc3bf87810d8a1cb4334819110e21f0c2c785eb109e20c417a8a911b0e05ac3d78a270fd63fc430986d303a6204a0c8c88d074a22241d0839f1a9a17ac42f82c5208a1ec442f85cd05ea0c5441887cb012a090c0c843139116173431082430bee0e841cf85fd0eee1b1439688150c36353481785e710be222416284750f961f9417a831310a620c23f2c243205606241048831064633da0eec0570202106420683a1073e0e740ee888b11261f942b6888f109a22542e685fd0eee1b1439688151a9a179c44484f309ba15e42d48813199e0f6c6b04853812a3cc240ac8950b9a21c440a884f20da0be2427c6091a16414444484cf1d65205642f887107420e6c55d897b205622240c48e5c8fcb077444581011126015c1d0839f111a0e942e78889222e225479f87770efe1cb433488150bd63534438858f1062099c3f282f51522412c0b590cf0f5e1fac409806f1fe2184a40ac88b00ae0e9444491171e7e1dfc39b87770d8a22542fb885f0f860b1482283650e9a20c413388148fcb414462a84e106661f2a3e1c85f15761ec62a3902a8d931ec43f741dd80ae04040ee88cd05961b243e188ab0ba217fc3c087690fc921362f08d648fcb0ddc1bc864d06920d1c467885310f20c3c0f988368f87233416583a1073e445c2f388cf1a9a173443c85ff1ace3cf2364c8cd0596015c46183a50b9e22ac88b8f8f0bfe0a7c1a583490eea1fcc42987471f1a36ac45b8d431189077632681dd058e0b2c7f882bf104a23ac3da886b068a220c30482fd06ee1b8c3968d0b11663e1c0cf81a51086163c46b43458bee0e841cf861b1a9a40bc2f5917283bb19340ee83771a020de417a8349068e0d1442d87e5109a0c4430d82f30f850d16080864d03ba0ddc1bc8349068e1b24300877f0e6e0d1468080570bee098440a874d0fd23e347e34815873a13f429683d907be2da43f6c15f0e9738146a846c99a92097642c81f31105077608086e50e961de435a860103ba040446b83a107360e7412e88df0ae633fc41285a90b4e21644b78d5707be3e5a12ec6c907b63f8c12e46c9943e0976412826b0736169c06b825d10b206fc7f083d920823e5c0f68f8a83bb193437287790c0223ac37387370d6a15b446f8579104a06f481e81dd0f6a0f7c0ba852f09c21f6a080c89f1146040444388a50596193445383370d9218043c08769102a1fb479682f5061a412c4304815913e228c080816f066d1b2645288a7110e0b2c44e889709ba24943bf87370d911ec67c684a08d9322741cf839d0a5613f47db43378956221c32688a707420e7c19b830d05fa218443985eb1a990cde45288870c9a229c2e687b1201e1e043b4877d0d6e0b2c1d0839f1e5225b41ba87ed109e0d1c4398cc31a9a07cc2f388148203221c454834d114a19641658ad111522294165805708320e7c209839d22fe442444b89250eea1c7c364833710c20bdc43981170a461fb43b7810111311b2617a8419081a00ac00f80250052483427a830b05f6218443985e50d91442617a802b003e00940149109209648341858860a2ff0e84015801f073e009401484ab0bc627b42e4861510e60bec863920c8dbf3b543c0876905ee1b7c70d876a913f227c32988a2913f227c32888a2913f229c454889d114a17342fe87751afa484c0b987ec9067310c2bf4815914a205444f88332416213c6d58584a2e722cc8adc8a5074a235a8a7c27b0bca17228a6c309105d45162f28d650cb92b4e0f9887e85130ce45694191911a217c1448189032208ac418513398761f3a88ec39b073e121288bc5e31ac944262f190c787360e7c2788484a15f21ac0c788d691d323a42cd88dc9ac30b3c0de8d60a13707cc170880ca12f13f428485050ffe409c45f506f89a61b3a820c3db208141b60d48e0ca09b06f48a8504187b22daa81dc8e710d20c344484a9595762a5281ac8690ed62392819c82d0ed6210a724c3471c920b82706c3a107363832817c3a1073e09ec8bf4abb9eca2aea814c5f70cad310e1d0839d18850a261628288a04f0e7c1ce80f3092d407620c841302b6148a807c2d10bfd3fc616882c911253fb62ec85cd10d53fae44982e111053f6e1cd839d18420f646114fc188360e6c0158df101ae3a72170c609068e0bf41704faf91d640ec46c436783860d9a7cbc547198d3e3e16583790dca1de42ff85cd0b9e23627c6c39f073a03cc86384969f170e6c1ce8ca319420f6464f4f7f9bae21027bdc3a10736172c2ea85cd0ab6235a460c50711813dde0c4855a9ecb0c3417e885c9e7b0d1c17e83729e6f00d479b4f19827e40b204fc353013d177e2ef828692df0b1c4b74ef7889e47aa775c4451b7d3a262a78e889c7b155c7e047838886) (ReplayFast.packedGroup 6 0xe7c1ce82f30bc60c4c1a4865d00ae4304714434985e6194c0a8431386260d2416e82f306df178c1d0839b073e38a21a4c05702a10c4e2fc920313d90bce179809f0202195432c826d01ae0c4a1a2c8ed11b621bc8a5882886370c6c46888c110010c6e18d87f30a0a1fc218dc5090a1e22da189c419081a104c014839d02e60e2c0bb8523023a31a462a8c6509f20f647ed8cdd191e08cc4e8430590b21eac4d3884a86070c6c04d42f3813e106420686550cb205dc27c839d073e1064209809f02e6148c0bc84a9092e0adc179838d04da0e841ce91d30ad637342c2821f03e10bce0bb8179083200a40b9811d04da0bd40128df9018233cc1158fc10f810b7604f839f073a0a7e7db82978832104c84c852282a320cc2c4409f82a2027c4198151013e1622143ce050b1109761d0839f229d054604f815104ba193c448425d82a2213413e809f10fe17dc307902f10d2097417b85e107420e6c7bb876a84bb027c472425b80fa0b720eeccff03f506a612d81fa82a3027c0a888e6832306a4255415182a2176404f88e5058a18043bb86c503ba027c4728151058a18043bf86690cbe064408083df013e05e43d9861302e61fea0eec2f5050d06a620c829e8323027c32f8413081a11740a88c65062a0c0c0bc819102ee1f1a0c8c3a1073e35342f384aa82a3027c434809f032217dc8178645073a054481c8179095106460c8809f0bee077412e885f205e186c438829702a20be40d44297873a0bca12ec19103ba097404f839d052e0bce1428eda852f17dc817861b013e05440d4830f05fa20ba142c2a905aa38020eec19103ba097604f886883bb0bd404f815103530e841ce8cff188622444728857103e09240d2c5cd0596288c2ff4191813e239a0a8c5e90742488c0d28586813f19440c8830504ba0c3417e809f10d60d14441409f82020c140c8825d061a0bf41888285061e07741b7837105ea06a47b2882d0d92186c1b28d0505e607cc3ba810d0fce212c34f8249013e09340a8864a8353173402b85f707420e7c1ce81a90bfe1dd438f82970bd6412c2e482950c8a1b4a0d4c5f7073640bc30d9205035220ba14bc5cd02020e7c1ce8ebd0f62186c17987ef052e0e9426e920f209e13f43b788b8852f20d40f988510492433c40b42858bee0e841cf87c50f8e186c6a6902f0bd60c4a12ec305020206440ee829704ba0d2414285d0853f179c9124285832204040ee8305052e09741a482cb1fda0e4430087750eee1dfc3a3872d0e6e0a143cd87c509c23c9c4b6852f0c5a0a7c1ec84510b5a181c2b18e40850b04040c881dd060a0a5c12e8349059618043bb86c50832103432684f9050a0eec27084dd0f9e48942f385470fa50eee30087770e5a3fb432680570bee0e841c8839f073a18b430186070b920c7c75b847108ea1d442f687990d1a15b422887d50b4e0eec67543498832103432684f9073a23343ed886b09c20afc2d78f2d06ea1ff41a48f8d10b222f46d588df077a43c466e45af857e1b9436385df063e0a1212ec305052e3fb40c885f707420e7c12e85af10d60afc33588831a9a179c46b86d503220d2c1a487fd10b236ac66185848cd70afc1a3866b11ae1b562a382850d8a1b8c1ba466b80ae0e841cd839f0bce17249028189050a19ac3c787f520a116be18282971fda064416585ff04ba0c1414b8fed00ae17dc1d0839b073e1ddc39685af0bce172430187f50c5916be0c88305052e3fb43c388670a8e163c81986d50b5e21723c3c7770d8a0b2c14346d583e625b4425431f9dc234d475b425d860a0a5c7f68101032219340ee83a1073e0c7c1d2825d0bda3af48ad89bf1a9a137430090310f6109760ee8191060a0a5c18f825d0f1a1b1c3bc86c91e6a3b540ba87b48d93293c435425d83220c1414b81dd04ba0c7a2e8c91d10c909767f6857904ba219440584dd04960924828882d109607cc42e425d923a233441284dd049609248c4825d10850c7e7f68243003e00944598863059617fc3bb86c5050a0c7c2bc85a7102e092c41a809523a605d4040431f8a8e22b214bc3050202015c0c882970d921e1c75e85d111660b2c2e685ff0eea1e0436a876905c21ec430d831e8ba304048ad85d1059617fc3ba87770f021b54396876905c2342c3d88603063f0c7c1798f2d0fdd1ec643a83a510f51e1e2fb83a1073e17ac6a685c91d66180c26787870596200a3c3ceb3099e235c2ea862d0f621e1a364c2970c9a106420684f90d92456c75988b28d9306443268297060a0b2c2e685ff0f021da41658419081a13e40808eb31e5a1b22189c7cf074a1f4a14bc3050202064432685f7083210342b6902f0c06191430d829709f20c4c3e185af10f11f0e2e682cb0c021ddc396862d09c21f1c2d7c3471e4d0c4e46687db110613841a387c311be0e7c0128413073a16bc45e83bd19de05bc28387fc852f06442fb902f0c3617a418281dd06261f946c382970666209412588428fcb220c1a387c38f6a3fc41ba86e10f631b547f543138bee40bc30182cb0b9a0c4c2ff87770e5a18b42678eb309550c4e2fb902f0c8a180c2b6839f004a104c2d7831312ce1e32189c5cd0c5a133c75984a0860b064432681dd11d60b2c30087770f021b143b483050f621f0c18988848f870b2c32685f707420e7c30d8d4d205e179c43685df1169))) (q (q (ReplayFast.packedGroup 6 0x20ba181c0a101ee197a0d1c20300f1052e07b80a1152903de0d183030296027c22d849f0afa0f5c328826d00ae0db40508419081a00ac00f8025082600a42b880d702ee13e4183809b04061264203851d02e60e041c6838b063603dc63483130576073c11684691c110c4e0a5809f03461264328817306361064209851d080e116c1eb839d14222c342e88b04860f052c04f845b0779052e0bb81a3013e127c24c80a10606195420c80290f661f640b9838b023a341446588bb10fe1fec0728609060e141c0a54303814223ac0508419081a0c0c0bb84f8860702840d183031d6621b2181c0a1013e068c24c88bf093e1edc07282ff85a2203a0d1c1a30142106420684f302ee0a2404f83d7081a104c1ce8c751ae6101c63c852f16950a7e25290a1204d068e32881a285130a2445a87e109be233a144ce3f1ac61f3a0d1c09f02f20a7c0508419081a13cc32a857d07160e3414485770776068c6d0829083470e7c1ce8419082605cc29180a1081a13cc014801f02ee129424b80e10caa15dc08e838b04da15f41eb802b03660c0c18981a31c3631420d1c177083200a40b9811d0826148c1c581a305fe31a2181c7db0f463e4c3e742ff825631120d1c17706da068c71f88cf212e23ba17dc40d003e0c0a144c36d083200a4060838b02ee05cc08e8c3b22661f4414487b8853f028422d865485131f8c40887e081430284201809e83bb224417d887e815b223c17d887c814302b40ee865d0142106c01582890142106c015829f07760254097914083bb05dc050c0a1081a007c0ee809b013e080c1eb86210c190286056840d003e077404d84510142027c24e8499066217ec20c83a1073e104c1ac901d0a4605cc32e80571b523a5417f920686b3103400f81dd0136031c22880a1013e127424c833108ea3352198c029083213f4813811d02f60cc41ac86531d81028604f81dd081a007c04d820307ae188405085050862115c3878d7f0b2914160508419015a104c28e839d013e077406080c707ae14140b784a508e21c646cb80350b5e2dba282c0a1083202b4209851d08a2027c0ee80c701620f5c3108029023a1414206801f0136080c05880c1073a16bc2d6839d0ac6174601a842f0eda365c38884710ce6129407c907c8b5f103470d8dc516c516b68bd8cee8ac730c47a28c968a5f458c7d445059916335c7a28c1e8143106405684130a3a11440ee80c7016203041ce850519aa33346698c1b16d60c6c21b804d095e02140a280a10a1f19d43424505815a1064209851d08ea0c6c0b7845107360e7c6e484a488eb0774060809f07ae10345c3800d0ea511460ee80c1016211447334469873a3bfc5b78cd11ec6307a228c419015a104c04f84990a3a11c41eb862f08a211a423a8419082614741ce8af514be2c341d38ef5063511d61ce83a70de21c4423a89410eda296223ac39d140627848a18a1088d300d44f444518832104c28e847107420e746ad8ec705620ab48e08169074e0c6c3788a0f161645ac58041dd83ba027c1dec407077716a48e941dd815a07741c7865c8693224c1258824862730e462a812b18b90bfe8728c7883bb0c4c04f40ad8c9a02b42fb860f04ba027c206801f03ba01fc1a482ff0486474c04d817502d6292c4ce42ff8692007c05685f70c1e0974015809f03ba15ec0da807f081a0eec62a91d3054e026c0978dcd08d20bfa1ddc41b005606a217fc2ff10e2453442e4349813e077403f80ad0bee0e841cf834904861cac6d44349881a007c8e9813b01350c4e20391d283bb02b42fb860f04ba42440dc864d08360e84015839d03ba16020dcc3a10371095e42f880b0492212a08bc01f067202546f440ad8bee183c04f83d708361064015802508260e741898095053e474c121826304ae1cac6e98ad70402045c05683c5173e2ea45c58ba71a52246c8a18bac86270c4c32782030bee183c12e809f0692178c31a802907ae10641d2849d02de047468283bb077a21ac45e88cd1126175c3ed43bda4421dd43c0871f0ed20ef422887c510be1f9c17d871c88a31064014811d0dbe1fac4458d690f950ef63f48879209e21da1ddc863116621d436f8888874b0e7c1ce84a502f603cc85084968693183c04f83d70c4210642068d650c7a13d4238840723820e9c37987590b290c4e2fb809f07420e7c6d4872b0486035c121840710110b7669b88d4853f101c04f41a38f721f4428487e283230adc0b441018832104c322851c813f027c0d182dd0af2354204fc1a305ba06441d085e10b4e015c04f8101073e0e7486085c90c5e447414f4191813e064416e430386320c0a0d6c30b0bbd064632c817902ee06420d1c09f0caa068c015841b035a44b416e85e107420e7c00f8313225e25da189c1ad07363bc20dcc39b1fad06b60d682dd013e0e841cd8fd70ca906b60d681a3013e07b432e840d082611746e691d2835b0b741a481ad04860e8404f83131c1a06242c3802500520e742b581b91e820b3c6af91508693027c16e881f06270e841cd82690cae17840f3855a835b068c04f841b073600ac00f81d1035a3bc47da86568347027c32e82dd07420c4c2f0839b0ab6068c896839d1c020e841cf82af0b9205e4317911d09550c4e04f865485e708cc01c8e9285bb0b742d3841305ba103422e42dd85ba027c08083a10736) (ReplayFast.packedGroup 6 0x7ec1308df1013604ec134c09f0736092c64f825d841a32a2125c21312c106a607b855d04961604101841b005609a412e81a904fa07fa0d4c203083600ac0d482da84bb09a4101809f08360e6c015801f036a079c55e8e2504b909a6101802b003e08341048269036a07ac2f282f9052909a604f83a107360e7c54e8ca9153e36a2125c0f704060094015801f00ae15f432686530b5206c413482db0692092c16c888c85b7027c1d0839b073e2af464f8da90426315216cc09f0b9e063414fd0490a623ec42a5426981ee027c40d88251052204c2e7853105960d342ff877d0f021d043b4854b042608241b940f784d20744101815f053e424416d82d905f203dc101841b00560c5c81442f98406106c015832085b7057c47242d984d20a7c0c481bd059e357c101815f004a0f5c04f839b03b62b347138dcd11210a7e0af8269037a0e841cd855b1c1a172c47290470efa1adc14f820d0426454214fc8e51aba21a2134c15f159200920afc5770049048e2d382be823b05048164101826a300a07bc2eb205d01f60528592804b01f402b8101004a10642098db720461fb2012c15f024610640808413013e01f41cd8025073a09a408e85a901a603dc6908163045a0a7c10782d916ee36ec2198679216d0b661cd809f05810a7e04f839b073a2f6c14bc3dd1a89047604f839b00fa09a408081230832103401485a901a639b40b186510c9a0cdc0ba87cd023a377c1964289885e3f4c7ca42698202048c0af807d0832104c6db805700520a7c0f782690c7e1944326851b05120a5c097811c851310cc063809f08320e6c209839d216e168c6bf87310e2a115c07b8d31217e482409d817b09360a2214bc41b005608b473b81fa84d30a7c20c84131b6e01f402b8523052e05cc1b78f8c82bf048c20c81010826027c6db902300fa015c1cd8391073a337c2d48cc70872057c3a58b7904d2013405881ef184e3394042879304661a1480086cf0c7e12cc80e8c92853f10642098fc884d3027c1cd8b79073a337c21c8cc7083200945ee80d31b6a39b4690867f0c7e3ffa091c5a700f9040603e809f0736040409185a719cd048e03e8057013e0e6c2d385a9198e0a7c5ee8269016a35440918c26853f027c1cd8ae3073a337c1c880b1184e02143c9868b03de3394257877a83df04f40f74269813e0e6c5bc8cc7073a337c1c8802917ba034c0418db50cee36c48308c9321e63392080c101090e106c1cd802b073e0a7c25484a102de09a418d84850e9a16dc546864a853f0e6c04f8c70820301f404f839b073a0404671842f0b52332c14f8b7d07ba1ba214fc09f0736030405a8d5117c230ac091c1d114f10406218809f08320e6c1c8802902461e7445b90270fe63f7c14f870f0e1a1b3c7aa90b50a1a325408088d083df106420684f906de399a091c52900fa015c04f8419073600a40f7829f15d216a466482d9192a048c08e874d02ea05dc255836f0cb10b661ce839b013e3384218844f0722021c25b8db10d9e1c3434284570f2634c405a8c28853f01f402b839f073a09a42fd849702060a7c1b784aa853f0e7c1ce8497055617ec20c840d1e3201f402b83a109e63e0423f8177052a19643a68a95013e0e6c630426980fa015c20683a1063617dc32684a902ea3e020f7c16f204e12a2080c74d024503de04f839b073a2d9c66383dd198903ae07b889080fb01f4206898b0826117408080eb095605e432f4101914601f48de826881d701f41cf839d0202374c2f084a109561dbc0758d2d0832104c32e852305b60d7490c41018c1e04020a8c8e910ad040603e84ab02f2197203ec07d11450386168860080fb01f41ce839b013e31aa03ec40d0826038422e807d0202354413441018b12179c1ce849b053e374c0808e01056605e473a407d81c201f404f839b05821034209845d057d038607085e702a10386206841308ba038413484a9053e0dbc14f840d082611741348dd3073a0e841cf865f0caa35343228151207207bc2c34269813e0e6c1ce869515bd07be13482d9083600ac1cf839d092e0adc68840e187420e6c0128cf301c2156c0a840e1803e009404081ef0b76178c2f385eb0cbe19542bf835f1a0e03843d988e505fe21a2160c3dd16890afe04f839b18d90a7e1cd809f14e9064615f82c11025052e0d982dd195d027e04f830281ef092442b40a186221c6a04fc0a101ee027c22d839d053e1c640a585a901ae0f5c32c863f0e9a101c1dd82f908ae1c5438887310ce606440508419081a13cc1ce80f902ea0a241988c2f1e6e2ce2198c30f062700d4913430f8f122db217cc0f70142196420c840d09e6027c1eb82f905120e941878c3285f3025409d82f918c90c3e0508419081a13cc01480f902ea0a240908cf1170a326401a81471e190a7e05080f7013e0a7c32c864508b6106c015840707760254097813b1cc90a7e0a580a1013e03dc32c830f02de0a7a187c4190826147c24e817a8297028407b85a9013e116c06b857d07ae015c187841b08321034015801f08260e74238849f0932101c32c83bb0bee36840c8851f0c8a056c0b58dd3013617ac1108e730296080462a8c65045a10b44fd8a708323106c20c802b00521d340ff8201012a0da4120817b02420642187c3030aee027a183c81f209a237217cc0f701420be44388885061e)) (q (ReplayFast.packedGroup 6 0x27c1cd805708360e84015801f073e080c0af81b111a606342c781fb153e23841308da904d101fe014802500fe15d446e407f8052009403f856f11b901fe03f83a1073a160467a8df680ff25e403f802901d6009404f839b0056007c1ce88dd0aea15bc0a540eb873600940d482bf00fe00a404f802b003e03ac38686f720f623742ba856f03660b745ad40eb822a0afa03fc2bf01ee0094203807f20da0e841ce80d301d60e2c6b6822b047a067c25d407f8052009404f839b073a01fc0638cc511ba15d440f840716ee075410f8cae80ff06a403f40f784ca03ae13d91450cbd01fe2178029004a0f5c04f839b1e3e115c38686f709f602c45994029804a00a42bb802901ee0e841cd88e5108241b443482c51daa1ddc362807f0372156c2f388b10bbe239c43482f520760c541328cf70fb101fe2ae802911ca03dc420906d00fe207c4348ed50efa1adc29e81890ed60c1c07f86210b321d6c3618123112203ac17b8ad2824715741b6864f11d2094207fc86911ce40ec18a81770fb101fe2bd80248053027c09188e511aa173c29880290a961c247834029824615742c0812302a23dfc014818901fe090c11580950fb2239c07b802507ae027c20c840d0736074403f865f119613e41b684e119b62dec0ca825481ff054409188e71efe00a42ae809f083210341cd80ff0b02315467c862b09f23322091c151005203dc012809f07360e7422d857d01fe06a40d68123034a23ac46c88270316173c6b08cc522f609b20d2c62b03b9062e04f839b104e07540d28b78824706b41cd80250352027c07f857d00ae054401480f70246045438786791e4607bc131818b0162095c5728a651851098e0c4809f073608ac58f81d5100d07be04f839b157a33240f78bca835b027c1cd802508b60e740d480ff0afa054401480f7035a077431586290c4a048c08a829f0e1e1c3466286f7085e098a14fc39d0052009422d842d02a215f40d680f701fe06a40ee86250c5218ac08a870f0e1a1bdc131cd7f01ee17cc01283d7013e0e6c1c885930a62152c39e87430e121d1c39b87770bfa1e8441288cd0d9e3f8c29584b509fe19b484e89f884af027c08a87150e621b0438680f70052009422d80ff03520774315839b0afa05440c580b115ca174c61441dd804a0f5c04f839b158e31546328b71022a45dc38a870d17aa1b0439880b10ba630820d6c09f11d6236441385cf053d062e07b809f08321034015801f09e613e423f8095108620e440381b10b9e411c29882990efa062c8b841a9880e009207fc0f70aba16a407f884082a3188407b802502a2116c15f81a5804a0f5c3064151805203dc2ae88e511aa210429885810b9e027c20d833510d20b1476a877d0eee1e043a086c50ed2152c0c48cf90fb206940a891250c9e445c44881ad11610696012807f04b207cc66181dd11223cb43fd40ff84c61602014c0ff0322027c31c80f7083200a44208339064a1f640908e4c8323027c31c802507ae10641d0839b07220e7c209805708b636a45718db715d22bbc29484af0f3a0d8a07fc257004a15740c88189035215f417a80f701fe08b416388431062211c41581a4858f08b401283d7058e3b2c11081150e1a027c20d8419081a0e6c1c8802b04020ba41918bb321aa13e45ef42c7845a00942be845b013e106c20c840d073600ac110820105d22f7418e83231926282c09484f919c903fe012855d032206240d4845b05c6095c2be82f501ee0b6431f80ff0b46127c16d82c685c7027c1cd839d086610e466f42db804a0f5c04f839b0ebe1cc433c87151e463ea41108bdc858f062404f8807108620e44238837106a0b3c16d854509ba11cc3bb40ff804a15f40c482f501fe201c4218831108e1ea416782db0f0213243b481d506ed03fe012857d05ea03fc18e81f3060903fe17a841b00560b1c199820101fe206c41288271026426c2a28cfd242a1b6207fc2f5215e03fc44a8e1511190b1e17c82c7104a209c40687bd10320b8c3d242f9912a224c43887cb0f5e0b8c44542c7858e03fc46b88cd11d61f6c441854509c20d1c34b921081ff0b1c0c482db0f021da41ba83771a1a0d1c0ea88850f5a3dec07f42db9f5e3dec2ff42d984ae1962136c02508b6027c1cd85a9198d095e012855d032206240d4857d08b603dc1eb809f08360e6c015826d0ca2095c16d8cc71d960b645e542db86da00941eb809f08360e6c015859b04a21af436086790e2a3c8c7d48bdd05b3088417d81fe84af0bd442483290689045608a802483533dfc0d483190cbd06a62c0802500fe106c015865f04b208020c8c2f50aba009420d802b03223dfc0d4858104c601fc81a82d5063a07c40e18200835306447bf82f50aba16040cf9034832316a4012857d08b60bd407b83d7013e106c1cd802b073a06a416c8caf1962327c21784570e1e157c6bf85930b2a07ec10085d506320c742a582570e8a064476642d9804a15f400f8da2835300942be80f70056007c11681a9036206cc194802507ae048c2198fa90e2a1cc433885a28353009422d85f307ae027c1cd839d195e2a6c6588c9f085e115c2af85610e1e1c543868d7f0d821cc437b85930b2a094480f85a30baa18141a6854b0e7a35f4366864300aa12241e040f7804a027c20d840d073600ac00f820301ee06a46eb857d0362) (ReplayFast.packedGroup 6 0x46a433c8d7f0cea1b0422c808f0b2a182c128901f0baa028218cc31906e5065e0af8a29085e2e4c3c9807d046624dc344853d03a21cc40cb85a086330dbc1978d7720ca08240af839513ba3f5482f853d162e164c3a88db106310dce0af8ba486df0dbc197815f20ca43d21b7c32f02be2eac0af8b8b085e08241ca808500a6348c3428d131afe1c342ca906f1fbd0d8e30f8e6a81db29ac1fe842708fa0ec40178fd50a9a154c29e898b1c0e371c092813f0116327433f875901d90d760188b3e86b314a45a5434983162cfa1a2cd5b09550cce31c89c281db11f4213898b1c0e03b2197c15f173d0cb60af8ba0864339ac255431d84560cbc19c865e8583057c58a41ad841e428a0afc0c7018206b41ec83dd168a0f5c82c815e835b03040af842b06c604dc6e281ad02be133c1a28333188e136462b41ad82be0d8c09b84c31b8d057e160815f035a03041eb8dc106590b0606382c102be0c72160c359016204bc0af81ad05823afc61442c18182057c1b7832116f5057e060815f06ba0b020afc35d035a0d240588373085e2ca40af8bf686e7014c0978f25045a0c921aec1ad1b820f5c1b741ad81820d740d683dd169506b606380c103590976125825c835b06b41ae82c187b20b020d6c0c106ba0f740d680b1165106b61ae83dd069a2d041b9835d07ae0f740d64377841a2d620d6cb3d168612cc09581ac86e70d741eb83dd1a0604bc6c582030a7a47a45a0436f86ba0d8c0978ebe86bb0d7406080b1165202c45f880c7016241945f9435d818e0dbc1ae80e906410d761b78363025e362c101835c86df46840608b4086d30bc45434363818e0da41b18c3886d30da41b180c701622fca1b4c0c700a60d6409e80c106c610ac1ca8b41062e3ea462b8eef0e1e362c62f8d7f040636446ef436386b23aec1ac813d018210ac26783631b8a0cce21784570e2219cc199807e86c70d6409e80c1048610ac6e28345868a2d121acc0c1018e0d241ac435d87fa45e4681435998ba2d2c02680b1233e2ff21a4c0c706910d5609d8a66869b04ec8eb434986aa0d341a4906918ad0d268d0834901622fba03fc07f18950d561ac8355072a07bc0578bee86ab0e541aa81ef18710d561ca835520ca07bc61b435980a60e540f78f25046630e21aac1ef16790d36063834d063b113c06b831c869b0d24063844f01ae30e48d18bee86930e540f743459682469459f4337871631a219acdc516ad0cce01a804d085e1db47f98d9721121c3438881d90bb61bdc3398f4708be3e82198cb2f01ae2d9a196c3d907ba2dea194d08b1e410c966e88dc486430f747d4870d1a26392c18b8cc882bf00d40af431d98ba468c5fe431b81ae315a18cc42708fa35dc1fe8fd50762262c29e854d0aa6006c70384f30c4216443ac87150eda2c9c751862f13010c5e8d1842f07b23ea438a87310be2136401a801703210476215811c861b086c1748fee860f1c9c3898fde860b04d45fa4303996a02dc60a42fb980202dc64042f9826a31a2171c2131bf50b76595813516610b6e2f985f5077d0b6609a8b748323014c7d4870d1e4a344c0c88ede858f006c77942c58c7e3d6215fc5b306f501fe03f8b44853f021c77d414f8c5613a2074c053010a10bc1ca8fa903de3c944b5870f0e1a08dc33a8d130dee12c476f83c101d2053a13dc75901db3984279401f803e03b207ac01f01e9071600f81c484f3007c7584277803e3662136c01f0c2109a600f8ec884cf007c20f419b803e066a016c01f0059098e2ab859e84c3020c01b82151e46367c33b867923da1bd212bc21718a908f61168fe883ff07b484241efa2ea3ea20eecf811f0a18bc6ad84f4839b0a64803847f0955072605290e083731cc47dd81978aba432a00ac0150d62065a0d9c4b3034b02140d241af841201f20d6c20d0c561ca20d4d0bf041a02920d2c50f0f25067e30e81fe800b0c3400241958dee19cc7a3807307fa385a0c8cf1f037e0f747f98e9f059a2a8a0a7c14f0d421c8c245418b87ba00c40c5418d9a261e4a0afc15f1fe5062e10786b8830704b4707416d895603fc254415f83a2437c844415182620ba4854414b836206bc0c185eb0b91048e75c90ab049d045e13b82790cc1045617a8e6481ff179c6f640f79996035c60f40eb8ab6046c2138e2d1c0e11ec27a40ad803e07240e6802c813f0acc325407f87ba347202ac083122a3d72015c2e9026200a684a8200804b080418e81fa803f009403f8571013e0e6c03f802508b600a41eb839d003e20ec133802b198a331c2178f1f08ae2d9c38686f709f60f0c60b8001015e1ae45e5402b8052237c01588e10b9a01fc00f80250afa207416785ef013e0e6c22d83d7083210341ce80ad06da194446288e301d61f5427c84e119c23394572842f08ae1c5438686c10dee09441e185ff03760d5402a8ee481d7194447188c511c21734012857d103a0b3c2ff87751afa484c0b687f6815b00a446f802b11c2173403f801f107600942be881d111e092442a81f310fa0bf41a38a57208d00ae03f8029003e20ec13388df004a15f440e82cf0f3e027c1c8839d0c4215dc326865311a6238c44788c50b9e41240c8834d0f021da401587d5012a045c11585e50312431c45783790b6210b42688f168057223c1a68f2f06f202b412481f310a9007e012857d103a))))) (q (q (q (ReplayFast.packedGroup 6 0x36407383d707ba38440668d4481cf10bc7d487110ce61c3437b8d130e1e1bbc03a815f22ce0334073804d1e8e121c0748f251dbe0c5c194822d028a2f846c48e3881d31bdc2178f47090e057c0eb8b9281cf3ea438686f71a2601d40af842f072a039c58983c1010a3c9476f8487217608b40a2850b1c72362459340d980b202ec0af80cd01b209ec0c980e917320c5c5ef40e982be03a45c5419382be2c940748b1281b338d403a405980ea057c1ca80d9037206540c9805917222f2c042805307b239fc85d8f250e1e1c34256822d1afe344c37b8edf13460514285848717a60a246c48521081635047f48dad040634142ca813321d5016603a81ed032a057c0e783d9172628ac5178793020e065c3428cf30406389c6bf802300b601646ec9021057614f41be82e50b2218847d2419382be09ec0c9826117220c5c5e5427b889e0ee414b426182be10bc22b81930e1e1c34388804d0dde1bdc339919f07822e4c24381d79fb241f42388e2e8373036403a815f085e113c1ca83b903ae0f5c1ee83d9037235145c98bdf179607b40428793020e065c1a48685058e389c5f0829f20ea2eca0dcc0d903ae0f5c1ee815f00ea10bc1ca80450aae0ecc205840f058207b4180921f03722f445c8808500a6041c1a48cf31d562f4c6ec8203219612a4811855d090e38841e3828b0df231546bf8dfa837301d406c815f03ae0f7416081ed0aae09845cc8793046606e4344426180ea03640eb83dd058207b42ab8045085e0e5413d80850f261a146898d7f0e1a11648378e990b29075e0af80d9039e2f440748b90839f3ea43868d1302be1e4c5c5419382be2c4c8d08b1a81b301d40af844f01ae064c06c83d707ba38440e740d9889e035c0af81d701b2073e05a8b1e81b3113c06b815f03ae3ea438686f7179628bc515819300ea10bc1ca8f1f1e8e15742438e2b17c236c45d981812102055c87e90f31c4e1d34176801b00420364833893922f606dc29e8de903e618840e782d30cb1075e0c98195a2ce01d20c9c15f03260f7487a419382be113c06b8075072a3ea43878d7f03262f7c5e581ef217e2ecc8408bd4832702d403a8557008a3ea438686f702be10bc1ca81d71e8e121c0ca8bd103de2ec40ab83fd07660984205819317a506567d4870d0dee10bc1ca815f00ea075c7a384870aae01140ca807502be0e541fe8bab1f521c3c6bf81ef217e09845dd908118d10986294889b0691075e7d4870f1afe2c9458d81ef217e2c5c8408b1c832b11340b1819387fa3f941d940e780a60334589407f8326167438386a880eb057c03a80e7173d01d60ca82ef04c20dbc0ca807f01ce13f4019804d07ba075c1ce83fd00e603e44f685a9071e19743228074873b19cc8b541d7810a00cc02683dd02be10bc1ca8a2d14523ea479290bb1fea3a7c3868237046a075c68986f71dbe3d1c07184631d510dbe13080e702be0e745d6407587fa090c3c8807306de01d21cec32903290dbe07c81d1095639648b64329810a0f7421783950eda1c3468986f71dbe3d1c283850b08a509860ca826105df0f7426c427b82be2e2a130c1950066039c03f815f1e3e3fcc2ae81d10b5202ec8f98b92832b01fc073815f019a2c52073c07f078a039a0c8c3dd085e3cca073c0e704c209ec03f82430f220bbc0ca83dd00fe03a401883dd04862abc559819085df033459f427b84c201fc121879101ce0bbc066832904f648ac05d82170062020c2178395182a304c60590ef239a3002194c0bb16590bbe1218791072a09ec17783dd0176020c1948c1285df0334041834916c106561ee819484f709ec1b781958062065213dc3dd06dd098662580e784f60bbc03f80e704c20cbe0668b4a85df0f74177431988aa0f74041842f072a44ac33c808b09aa1b3a13dc27b063201fa196c38f1ce90c6605d853884f70f7476540e780fe039c13d82ef842a3df213dc3d704f6109c1218791006e3f5423e85530a9a262c7038dc709e60494045867f0eb2085470e427b87ba03345a240e781ce3b2a0cac04d085e3f5423e83fd0aa615344c58e071b8e049470f8677032a19ea073c3dd00fe02ec1218791019a2ccc4f084271faa11f410a8f230a7a154c2a6867f1c0e09ea03fc0e700fe0cb2076c3950d1901fe0738c4700fe0f643b340e781da039c19740ed82be039c8328b1500fe00ec21783d9236e365a073c42f00fe0f6401c81ac80ff057c03f82ef01da2ef40738b1b07fa00cc02683dd1f521c3438886f70ce644e484e40e782be0c645e88a2514d60e5405a8b91010a0d245e98107016a100401f80e686933d54849431982be2ef46bb8b1b02be28945358fd50a7a154c2a690671c0e1f7412540ed80fe311c076807f04c23172076c2ef00fe03b2177cc5700ff0c641a482ef00fe3a6c33b8d130f260e6e05a8bf680ff0c641a48e9b05de19ec339807e86f704240818e0285df0c641a482ef1d36081c8ac42ef87360dea073c4ab13ea120407383810c92059432e86591eb235bc6ed8e5b0af2131c31882ef058e442a073c03f1af2041c0738e0505520e3416f8a1b04820a64011802487373a6c33b82611a261e4c05a8bfc87230bf4724437b92b609845a543738c42270a1a4c34906310dbe6bb8b3e86930dbc05a834886df2fc4050c20f010610bc0298793046647a434286892002) (q (ReplayFast.packedGroup 6 0x35fc32e90bf066d118e5c18c312386338a228c0b100a9064602a8c7b01620304214819107d238f4681853d08c611445ff8e4b0d0a35fc2d2859318d2080c3ef4463941a2cec0d78b6288a32c3c61a81af19810dce1a68c688323014c0608b83186241a44af8cba80ab0644069805508a2064406b83d515da2f845be8db50cfe1d641f887851f6615a424a8f5b1b362cda02ac45118f6064406983e91f66471c1ea8569092a0154521868e80ab0fa48e385691f66125424785650aba0f54031844b041e0154022901522ca07440f58d8d1a3208b412790ab1f750156107843306e601545888cc11b3600dc33240559b3a31a402a8ab91b36117e6d4865e80ab083c74d80370cfe19dc6cf87590e62138402a8fbb045a39c43eb4373932a264c0188b62832331ec22880b503220fd402e8373020e33cc22a8a4117c2116e1458bc888ab29e40e88233041e25a429e85830aba3eec3af87650cf21a2c67d437386e6093601e81ed0355064605a83eb007e0dcc0d581d1032229e45e4419183a210d404282090466064453c824d049e29045f6800f0d7a41bc5324191841210d40c88459148210be38a842f0e190dce61a8b9b182a083c01b8d9d1b3e0dcc634445397c2035c5cd4451870a31ea145c2090db909b61198fba81ff10a422583e90b16340c03183d10aca3ecc07f849b0aa609b432a86170516099a03cc20900f110be53286c10e62174a20fc67f0e621b0433b8aeb0ba630aa1c2c05318ed0dfe06b8c70831714f40c5419d87e226145478ff9091e15a42b28da90cbe0dfc1c2819c883732d41ef8b6288333f5423e8ec30a9a154c073898b08de1722151cde51e7505a60b4906a837b083c119844112d229e469187890f263b6480f85a1037a3f8c0278357054507fe2ab81fe88273b64206c68b06890f7601c820f21a63f121e1c03507be4222013c4cd004e0e6a0c8c03703210f062558fa71a110efe1f882c1062d0ef6098863a8777123c1e6411f8262047a1d2c03100722de2194c3f306510e7e246839e87430cc463a425d848609721cdc5c107350e7e2268d8e852f17dc14b40e78982039a082c10513e903fe2fd80fe833f10740cf4117885e045a1cec4310a010b0e042898c81e3087407840fd858603f20a1c3f102850e6e2de89a886df0fa44be4345810a1dea19ec2cd20790ce608b8ced087e30b2198cba7025230fa194c10706890c661c0838d020e3d820cacbcd032a333a145c5f70c3217242358467094d03d607a8496835701741f98d4e833b017416083f3062d007e145819d0356007a18bcea51dba0aea180c4651cbd0bbe00d90c485b737bc63242d381de00b2160c5fb213d036e06d8c64852f178c6aa40dba246036c5f4429580c63a02144c22d1ce10a161c7817a84f7121c288421183a201c20edc1470a523c2a0c8c207132d062e0e89084825708441038c54822f10c421a8c30803f007c15d410ba3162fd2076c037189d036e0958bb6814338140854075867243ea02cc0351a3e0ea2029c07501b6459c03a80db1c6a0164029818b18ba0164029803107ba10bc0508191022e0c62050c05900a6062c076812d0252036c03a8e3518aa2fcc8408c3880a7036c02980a100ea45bc5a580db00ea38d406d805307ae01d402285570766104402c80a103b509e61758e6a83b70e540ed867f0cee19e43ac870f168201547ef41db9682083c6ce808f168604a47fb41cf84ae023a029c1db039e014c050919f1681095e5a1812d1695073e0e781db80ea38d406d41cf9ea6016421781cf03b6036c0508059214e2d0c096905f1695079610b820f18a9076e0cb8257011d073e02c81cf03b6023400081e484c304a459e41e58142016403a842f072a2ca47b8870d0dee0f042439081167a04a46d88b4b1c562d320edc0a100b2083c5a041cf8142016421781971681036e06d83dd03b6073c08b8fa883b7064406d41cf80b202840ed81cf01762fda08bc0591b7600c402683dd010601d40c4842f072a1c343888d130dee045c33982db1e99076e06d831701b601641e28ef703162fca0ebc1b70b09036e06d81d700b2393c10183c51532049402983d90142020c1ca8e7f0e1a467c6898d171dbe085c85d822d18aa04447ee8b3c83af01641ec80a1085e0f1401c844f03ad03b602c8031009a0f740418075031210bc70f86770cf619e437b86730e1e3d1c7e68db300e63c840de82cd01ca076c359871f091612c407641d7835a0cc20e7cb450316315a06dcb450143036c05080750772086420381e5007a38dc6e785a90aaa0a1414a40db80ea028471a8075014201641e28e370aaa153c11181e5007a373c49782eb030241dc121833d14ea38842e4827901b60aec11c826e814301d40f681cf0aae211405081d7007a016462e812d1b463152050c0590142073c0eb80750aae07b44228059007a02d45fe812d1b462fd20ebc1cf00ea155c20081ed00b210bc0838cf31bb2080c04786770dee07b40838cf30952012475040ad815a15aa0e7c26118ae073c0eb426180ea07b402c8075007a060474141d787360164217844f07b200e406b81ad17e5073e050805883733fa46824197841e28620cac12d18a9064e0f6803d080e041c6798f6100b60e0c0afc28b152d03a60968c6081cf18bc27940d98a52139202cc3b900ea057c22780590176) (ReplayFast.packedGroup 6 0x1e4834843100a6025422c870f0e2a35fc35586c101be2e0465c820903aa09541a68cdd07fa340c29e80050b31037e21884590e1e35fc02990bf01be07061a68b7281bf10c422c870f1afe42fc38886730e2a1b04029834d195608240ea825506da037c29e8b370b31037e68183d71e0a02c4611409580a6010c214852917022be465c8afd07fa075472d8d030b8216dc2df853d04e206446a58cdd012a07c415b81c1038607141cd80de80f3025c0218ec300f109e61db8e1d09ed03b63c4850d1db101e6076846f012e015400a834d07d2340c2a9853d053209e423a807908f511d61f4858b08e2340c29e81a389ce04940d18d8a84f314f4294847504f211ec10481d5141201f459c447b98262abc6568473841a01f213ccbfd012a11cc5ba4095841a258c04a827888eb14f40e88bfd08ea28240d78b6088eb11cc106901088e732b4104901081db03b404b446f9dda025a235c053174d118e4ca8c4c8833014c6bb8be4812f015400a80970832118c05a8d7700a62f945ca8529095e09ee042827a88d3115460944638862106423184590e2a1c3436087311a2602d40298bf914ee29ec0de4463883235dc029852918e9106601f8e5101410c5e213841883c308b475c41cf9f661c9468c4097802a015404b83fd039e0784213847d1faa12ac4c584a10a9a05d43b785c703b9078602981e117ca14a414bc4af118e09ee464919083c3014c107827b03c219fc65c8b810eb21b0480b836d1e8509ee0f0835c812f015400a83e7012e109c761847d01ce2a2423784ab131638b40bc82ad1ce9025e0e7846707ce025c13d822b1ef226ac069852907aa1e145e38b25147e15a40ea8d9b052e258a13dc3e70716441432f865d062e18c431f854d04f628fc0c88e6b216109ee2188529095e3f9c38680d30e0a09ec7d94097841e07841ae867f0eb21b0421b836d04a208b404b80d2886f197c70e831686bb3a6c62843178b120a5e1538e7483c310c4294899506ba264a0e7c04503c2155c8b383fd12560ecc23c9165082207440298317174e014c10781cf0cfe19e4360870f04aa3f9c1b68af90cbe19742dc8296862f0e2c1738fe8862b083c6dd90a7011d073e1078dbb039d07861f38e3d1256119c2058411090211e48b28e8903d6078418b82ad0b8639d4325838b09da1952173c65f135e1972050c10701423dd2169ce3d08223a24205855707d214948e38467090211e42b4916503d60c5a13cc97312320c2c18a8dca8307060484082d2823f04b4695818282070564173811e81ff465413c40ed8086405407f4015820641a402a80ed02062d241fe8ebb1a0614f463c86ad095e10f4627801183aa00cc00a8010822b10f438287070a26391475c4103820603b408a8e3d08223a2449584790902102c2ab804507d2119c8b2857f03d607842ae8317202a28144fb8a5c862f26142e48463062d04561c2810307d203b408a843714722f1451d81d520222e5c3c28fb30ad2159424784951b36064473a822b054e258a21bc1151b6a19fc3ac8469151214f421b4469822a36d433f875918f2117e2348f5a886f0e142c94115870a2c8c5af8e9b006e19fc3ac85931b3e14f42348fd51709040e0768055022a2d242ab83fd008a0ecc208892b08f245942bf81d103c215742fc8437147211ac25481031e1e366c22f865f0cba13b44d78fe888d7060407a4437806236d433b867b0dee19cc21b8c7288d31884315865f0716319221bc437009a0f1c8d8807084e30aac08491ba8023164c77380110ea904561fe8271084e417c23e83b1003a0ccc07384ab18ca08ac0ba8199022909c6639805501da31e45a48ba9095e020c138425b895615fc2c481c704b503b606080ec83ff11e407a84a881db07fc076445b8106304422d8e9a833b32f48388c3281db02d42348107070a10040768a39014212a2076c03f03560744083840101da3f1433f84a90d820284127823314b902868da803f0356078c02e8d770bf612540508d9b0cbe117c72d8d3b08160672234c0b500aa041c20091b5095211e42388107070a00fc20085fb092e0aac15882b501e63d840e88469175203b47e2867f0cfa1b04393825506da35bc0928b3720b911a66bb8be914f230ca231cd9b08bf191c32e445b887a3a421c2c209041e2f1202ac05518bd0dfe0298cd11f7a093465341918716117a02acc7b032201541c2813d018210ac1bf845b08d6118c2398e1b08d111ce1f883df141a284450781dd0516159420d854f0afd118e0608b3b07be118a235c3f115da2bbc6158b7d03ba0ccc2b28c690b0e08340e8901088d337148e18b6288c7386c215813d1b8a305222dc05308c50e1663d8191070a034c23483f500ba041c679846b14822f8422d8b9a88d711ac22a8c1488d73ef422a8c2a88d3014c5f38aff160630c4671820f1f3e114633f86770d821cc468981bc870b31ec029819101ae2bb45f08aef19c6083c05a8b7d1b6a19fc3ac84670f0a0cde2b48d9b1e85064602a8ebb00aa35dc0698c7b00aa109c8b3847d07fa0ec41c28fb3238e11bc24a8f5f08663e641158f79107a20fc0ba8f1a80ab11440c8805518f6030419b8c3519d2470c5c4433780a6118c1f88b4d08d2012c19b446998560e4c1ef80350866228485d89d509a2365a233c3f10206125425443378466348c80086850c7e))) (q (q (ReplayFast.packedGroup 6 0xd7c0e682a708ce0ccc7888e75071a07c490c82b9240a395c0ee41cd87e2161c778912d0aca3e020d6c3f106be119c215908301ba188431a8ef1030b0a9c0e88f111cea0db41c681f124320ae40c2853d1bca07ec1018dca82b3014c042839302b212b485c90ba82b3014c79c8471168e25047ec40fd818203c604f833323a603f400680d7013e001402a825b01e1042e0298b9481e32e2c01c8f79011a19fc3608431035a0f5c11589ab00d6041c48380f10216248c0b58177039a24f44d2899b0a121a4417b89b71a0a2682078c10713da3de411591870266130c0aa80f102b2248c0b989a5074a0c2c60540fd81fa474a148c053168d03f612d80fc81e304cc69f817b1b260b1a03dc107007a0604368802d00f603c20edc107230e27b40ed82c681fb003402a80d7013e00148e983d1066608ac7bc8107120e0bf449e8d8502d605cc49189a505220c2c4cd80fd1746150c2ec83dc85fb041c48389ab00d605140a48509136e34144d082ff02ee269434882fd05ee0eda17fc107120e35bc1c6829113660bfc4cd43d1866604cc2618155230e08ac7bc82b1127a05640b9822b1ef226944919105074a3de4029830b177e32ac1f9845486170c4418583b7936a266c31a8298874b3de4115854713623e0c2ad85351c0a47da158c145097226ac284874d136d0a1e1078451011903b60f68964801b0edc04f8287027a10ac6e2800c80d30ac4157806904ed003604f833318ca083414380ed001a0fc44fb915320210d7e15282af0b7607c4880400d806a04f421590bd001a2aa455681dd1c9627dc342855d0dde0ea429e818681db03b45a44287a3a603b6076825b83da00f40d581df807a041c6798407004603c2076c0c101ae01540ef8b97178a021421f8ee91d6e1d44689870701d9077e04f80c1070a0304267833303bd07a61998107236a3dd4632847108ee3ee47708497190a04cc87b41df845626ac8da89b308e237ac1d541db83be04cc261815503d2366c0ac8d6e8393392c7848fde80ef11c403b40df87e6041c2548467236a27b424780de820312a423280df9b9203d472f8286813f001406f83a5013e040412d81db01822dec572804b0466400431f81c9041a19741c58cda83930724808425b996608240608b7b03aa40440edc0b11851040602a83a5013e001406f80b10a5223247f3870d0e1e35fc0ed90bf21aa0404610409f84b6027c06b83a500aa037c060805308620d7c59c8c2f006a0f0c1ef8d970a7a115c238871106c319cc03b435f88622d2c01a83c307be43747fa425b874a01541af80df013e014c29480d7086e01048cb821f0302096c09d900d20260c9420584111be60d845fc83f1130a409475283d084b7096c6118b3107e20f7c4ea4437895e10c47f382c30e19096e10689aa83b712bc7f388210e19027e06b83a5013e0d7c0ed8b612386304a0edd19d14120a2c59c409f86be0e9402a80d701be00140ed843704b6076c1c983f1013e0f7c4508348813f04ec4f8809e84b73f9c38786ef08b62d645428fd90a7a11c412d445ba3663f9a12dc3f104b510de7f3870f0dde35fc104919d0a8e3b842cc85a509c62d0c09d82211245076e29480531fce1c3c6bf86ef086e04ec22d8b5d181e076c641445b8412151c770859909c624b221bcfe70e1e35fc0298c4d233a151c2d28b72874b00141d28c6c81e312ac07884a8874b31e41d283b781ae2fea1d2c055095e0d7c5a4816987261034725409f826a0e2c1f884670cbe197488286311de2027c153816886bf030406f42b788223a7207ac65f06be1952078c46501e9037e07880df000a0adc19cc05318d50ade078805501be035c2358431041e00e40298f9f132619fc33b85290d821cc46898afb15ee06f461740f19752083c08a80d71f3e19fc33b86c10e62344c0788b09160e06f461940f1822a01541078f9f01be0e4c06b80830cee1a040784115800a31b2078c4af20c20ce438540df81be001408a80d7056e03c41d2921d147a2e6490d807c874b03c415b811501ae037c02a8431095e3f9c387870d1afe3adc1618b8e81e3093407842b7822a035c07880df00aa10c410780391326428c29483d7049a3ef4234411581e2037c02a8431000a0adc5ef84af1fce1c3408a82c3172504565ef8fe70e1a12bc294844b07ea2a3c08a91c6866f20fc41e9190856f037c02a8005056e31ba078d1d300aa001406f80f101a610c419b8bc117be2c7c10481d50a5212bc7f387150e1a1b043828255049e0db41168d19028a3ab428a433780c6112c218820f066e14a46598b7b1d360754699867f045a0fc43ac8d6b086d0cde4ca899300622d6a078d1d301a6037c02a8005066e2f7c7f3870f1afe28ac85f80f117a90cde02a80df000a083c1ea8431056e2b9c5bd8dbb006219fc851875907ae471c2338336856f020c2188529095e264c003919081bf037c0028055056e0e9406b8317178a2e5c8ee8be8862f035c1c983851f3e19fc33b87591dfa12bc18b845a874b2f746728cb1095e3a6c33b80b5184e0c5e21f82c2856f093406f41c581da0b0a08ac55d090e045206fc0df01a503fe161867681bf001406b8bdd19ca0e947e2867f0eb2117a04bc3e9062d025632e8e7506d605ea03cd1c71f6615942478190800b025c0608004802b154407f4005812e3aec02a8015012e) (ReplayFast.packedGroup 6 0x19dc689867f0e621b045538aab0379027e2a3809e802b030400a408184663a6c699867703a2344c04080558092348a00ac01500aa00140298ed718b1005602a80f1000a03ec76b8053016a28cc51b83ff020e00fc00a840b081e104481180ff040608341048bd7178606044978e9d1ec103fe76b8053016a10645ca8a31014a299485f862113862f5a00ac053172a28c451b83b3076214f403e8203041a08245eb8015178503ee02a80f101f6001207ecafb037903ee02980b51dae2fe46bb8ed700a631d46ce84351dae083c0298c6301d60cc461f808f096603fa078c0051dae03f402a80b500a603ec51b8be517b628c45198b95066604145eb820d051629945e18621007a03c207dc05500a6001476b8c6b000a040419980fa8203083c01c8055000a3b5c07e84fd085a264c29587350ef246d423883ab0a7a3cfc84289b303da08aa07ec005099e03ee083840713da0f042dd8107080e46d4082810081eb0e0c1be82ba80ab030402a40f1880e197c07a8e05063103ae0ad810702fd036631f900080f319dc689867f0e621b045788af30379015662d8079000a3b5c02a8be91aee2f740838407236a11c418f80d91789015603c80b500aa03ac1998c3281d725a40c58a7880ab001405a8ed718ca041c27e842d00aa30cc6bb8c27236a11c4203831f1822036667981ed227d01561058055024a023c33f86770d821cc468985f10f262bc40de405580d60154053879318e5029e119820b0d0a1a246bf86c11eb60c44128407998b6001476b80b500f243bc050cc4118e606cc5fd4055925a0154478407998ca001476b80b500f23194096820b00ee023a03ccb9717c6479c85f40778cfe1d6485f405581f614b2006c0f5234d0016006800500aa01dc62d80790142010c7618c5c8143014c75d8cce80f31e4462d80a707ce162c681847908e2028462a838b220a01e2050c5290c560c1c06c407781420154002800d00ee315c0538c5b01d603c421880351f520f0c6cb87110a7a11c41b040f196da10ac09e84d9066901de02a8005001a028462d84af0a5201dc058827b182d01de62d8529095e029c06b80f11e421c3c38886ef0ce62d0401a8fd900ee360a078c39307be2cbc042919081d70f7c5a040a781ce316a050c0c1001901e62a68190801b001405380a1001a03ac1f3838b220a1e4403c80d281d70014050831b01a5029e053800501cd0286002800d0142029a06fc0531799028619980df0f220284073c05318b1037e029879101be3162053c00518b501ee20584151e3100360028055001a029c03d8c5b18ae1e44075842708fa0f9c544898b01ce034c8e3853503ba05d40b640eb884e014c560847d1faa459c1fe80e70956154c2a6817501d5029e03d8d7718b6014c662807b0f2203f204ac791012d01ee62d807b17a22f2c0538529095e31543c88053179a034c1698094814f14a42578c5500a62f341f58095977a08ac109833680f7316c62a809518b90036006800500aa029c03d40ef8816420a053c79100a6029c5e691d3074603f2053c0d70f22029c8e940778a7a01da053c0530746315405380fd183206b464340a7874604cc261815501fa041c8da8f7508ee125a03dc055000a00348e98c5501ae306c5e781ad191207947cf867b0de219dc1d18791014e0fd403d80f0814f077c0f4409f9a4e3e7a006c0050f22015462d91d3001a0e8c06f409583ca12bc294811e801b014c62a8195179a333c01c814e800b029c058809f014e001431c838b0cb610ac78c813d04421d347b5400581de04540028095001a027c0538053027a10ac6e2825d024e096c0b0ccaf12ba3092093c05304b62dda077c09f014e10ac09e8115000a02540068dc50672420c31a86211e2a130c0aa918708ee07341f8818481570f5c2ae91c6814f027c19982ed000a0034163811500aa029c055805317b6018c2258e71047e05dc73a40ab824e014c5ed8063176612dc0438e2708621f5c4918ee7217608ac29e83d71f6603bc0cd8588814f0bb4002800d058e045402a80951c4e029c092808f0cfe1d64055415da16a3242055c1771e85029e02982b90106389c0938315124619dc11582fd1222029c0b0815d02e602ac4948927049224640d08277036d0bf649687d70a063d72176c2c7022a003404f8005098604cc0aa90a9230e014c15c815705e20bb43258c6b0896380c1c6865c858f034c04ac0c101290ae61ea8ada812b0254199809e83b70e2c10e8632812b00140068115012a027c02a80b503b6389c029803d08620ae45c98bdb176606ac0a381d104663be215cc053049a309466c81ad1921076e0298c6b0da20fcc0ed4095816a030404a42b19db214341614095822a003404f8005012a01520b5c209041e2f0204ac33300d60974115883f012a05ac5d98b9303c712dc0a38412812b097409982b1127a05cc0b7809482d7318412e80530862049c0cb892302d605dc0ba893d134a241c1b886130d261c041f141ad9f7219dc7b4407b83b601ea08ac00d0229056601a835081fb01740838cf301e30fd408391b508ce27b423f910103c638146cd80f509e20252006c09f01e23dbc04f80f1000a035c00680fd02b2014c15c813d085606b215ccb35233a303a0acc09f01e210ac09e8dc5000a027c00680f101fa035c09e842b02b206b60d6825b87e2)) (q (ReplayFast.packedGroup 6 0x19da03bccb7185a01e474d403d80aa00ec200803f020e00f46798eaf004607fa01ec03b016a01540608077022e014c62c803d17ce2f9421b8b9480ef03045d4803b002a015420091b508f209c401f8057020e27b47ba8497056a3d8402780f303a205fc05a8c5b0142067201ec053007e041c1ff803d00ee14a465d8081186101de0298462809f02d4027405d80a62f92027c04f00ab00ec01f801500aa06aa027c03b1aee013c62a80e719a636740608bce80b7112413440558ae615e46d3840b1e55013e01d803f002a0ffc02781ab0ae615e46d3840b1a79013e01d80c1009e2ea420c805317ae28c408a8b95014a42fa027c03b002a10b402b804f00a6318c1ff810713da3dd40298d77041e00fc1d1806b00aa07b4679855703be0c6402d90cb09fa15ac2dc86590a3605ec092808f143219e41f1870f0dfe116439a8d9d0a55015601f8d9d0079013e01d820f011210b46bb83ff020e319402781ed19e6155c02482db011e19dc37b80771eea3a84675404f807635dc632810100ee30cc5848b0708a100f602980fe807700ec05b804f18ad00ee0278c57018200f402a803b009e014c02e807b1799017602a803d0076014c027805d029e316202ec13f00f60174650407b880e041c4f6813f002a015c255838b0c7201ec077405d842a027a01ec0550726013c01e8b9117a2021402980f1179900f60838055009e017401e80ed01cd01760278fbd188d01560278c5a807700ec02a804f020e01740538bbd007a037a053cb91086a439a02ec04f18aa085c8dc403b80aa0f641eb804f020e029c5e6805d19e62ef4255803b0496151c2389118814f029c02a804f020e0f6407d803d01da316207dc015045632747cf867b0de20f5c08389ed07b2315402b84ab08e211fc23b83ab0a7a3b846048ca11dae0dfc6f2910f035a0ca408f8c7e814f015402783d90726029c5c88bcd17a20214078ced706922f4a053c10707b2315401c80a7007a03b41e48cce814f041c1eb8c55193a3e7c33d86f1095611c401c8ee10792329202ac04f179e07948dc804f183600e402781e5011a19fc398875907ae005456180570882165431085930a7a3e5c651803d03da0612027c0b5018201540938053009e07b401e80a703562f6a053c0fb009e0154093805303da00f405381ab1849029e107805303da00f4053821d1b4603c429e8ad500f9029e0f6803d0356083c0298ad515b233641198451011e029c67d412798da015606b8055009e00f407d812703da06ac0c580150182014c51b805702ed062e0f6803d035603040858015046603040298a31146e07b401e8057022a10bc5328fa90c420f5c18c81070cb233cc31f8049200105de03d81df02ee064a093c05501fb03045d4405581ae049c027803d01f607b402a8da31f3214f423880fc80ab005401e805503da00e402b820f011a19fc33c87590e621c3c0d58053085a29647d485950b260f5c310853d030b0c6432c8e3b219501561078039011a19dc689810700aa33ca0bbc4bd2045049e093824d009d053e10e80f0824f2fec1078f9f05e601e2078c3f5027e01ec7cc838b0c722a3c7fc84651f4a0d0c2b28f88809f02d402780f101822e92078c0f1009e049a077c0ef151d049e0608df117ee014c060806b228e0234881867f07c61cc437e874712d229e47f1826c809f013c06091b508e20c7c5cf411f82660bc47a48e8e809f03c407d801500ae049c02e83f5009e04fc03d8f99071618e416083cf01df3fe423285730ad2196476b847f1ade06ac3a6836b003a09046ea404f802a03ec07880c100ae08ac7bc8127009e00e404686771a2619fc36083f501060e4c08391b51dae27b423f847708e237941d5853d221e356c703862f023e0c0c1ce8f5d0aba12dc7fc80ef05f5047e8da81071eea08cc76c8251049e05141b681d11ade432c27783cb04cd013e01c806b020e46d423f847105320eac2a48185011a19dc68990711a46063c0278902820b2a945508451181d03c606080f119622b745708bdd184e114474d40f181e203045e291b7063d03c68da847101820e140788f9e81fb083c1d540fb818202d407d8c6f020a03ec07e8b9300a62f6c21b8ed717c103f607d8bf7020a03ec0298c6b00ba083c0838ed719e6451c04689970cfe14a43ac841f1eb503ee08f810501fa2e64083805317ca017467980fa81fb0414029811f01fa30bc7de824d182503f601c8053029e00f40f681ab1f8a19dc689867f0e621b0457b80fc829f3ef4628411f829e04140bb8107080e46d42548301023d05de5c58b9f142e0a2a0a7c14f02ee09340c2cfbd17e105de0a7810500a62fe20a7c14f007a07b40d58105007205ce0298a7b14ee0a1a0a7c105024e053c1c583f5020e46d47ba8ed7078211c42328dc90bd619643a6833f024a139c7de8c52829f00e47bc89970a523b5c6ce8c68824f014c7de8c4c81ff30bc02980ff19710456106820f17ad0416060810481e319ec3788ee101e23042082cc6d236a041c7ba846508e2041418f8127178904168da8471020e045402e8ed719e6041208ac0b7236a041c7ba846508e20454093ce5f023f041c7ba81ed19e646d42328e791f5504561c2831f196e0bcc6084105870a0c5c1d58547197d040674d8c4e81ff081c7be83d70101037e07680de81f72f1c51e828a81e3) (ReplayFast.packedGroup 6 0xf7c21984d91f521c443398017171e014c5ca83c30a7a00d41ef82191d163b3a00bc43307be3ea438a87310be21c3468984d90096056418980171e4a384c07182cd046e08d43654095886a021401a83df07263ea485d8d970786005c387871509ae35fc39885950be2091200fc0c7003d0206248852680bb11c407c9130803f000c04080bb078a0174219803507be0e4c0298a31146a2e5400f8fa88103000c219808107be00d4844853d22f9020605d8003078a10cc01a83df072613647d48bc7171e2874510801fa112365c3878085048a35fc36784d70b29000e00f808100a62da45b38003012a2db2040c01f18ae02dc75d808081bb0fa44c2836f054502de04091670102007c3c880b7012a03fa05bc0530f22025c5e64081803e000c62e401f8102007c5a24081803e0a4400f8003012a2d2a00fc0c7003d01de23e84271cb645844c0401f81761e44001808118de2e94029803100ee2954612801f181a03a461083f105d6444c076407798de2e9405b8076814f130c099815501b901de02980a707ae01dc6258c6b05d6444c53a80ed827e44446ad908680ef029c1eb803100ee03b463040dd830208646f181332226037476981fb023e08e42e4828d057503b60f382172016343a074c217211902ae0768142814f10cc07e84330062069c7d482170e1a1c445658ac72219020605d8080814319fc33c87310e1e3eec0558fa88103000c3c88081014e0404050810500a6040c07441058142042a00dcfd507fa006a050c1050141006e2a983b1003600747518dd50c2a2602082c4bd07fa371c7e581250eb61a0470f40a180a628dc0258435084e3f541fe847d0a7a154c83c83b10036007475180a1130104060298c74814f029c04040fd870e400a053c791013d020600187910102029c08080fc820708548aa8d0e82031e448b380ff88fa014c1fe8fd5131614f42a685531a1e381c3ee8215042e32aa07ec0a70216012c0298a3717ce417c5da8eef00261d7409284be814f017402980b7230902060018791012e0202050c6210c2a16446ea8e530ea102060508081230200c484640819732012c5f683870b5202048f7865d177218c478e81470ff23bba050c3e701420e3c01891ef0b52197431085b90b6a183c4d78d9f1cd618f410185531c8502865cc804b17b238d48f78bc70c4200cc10980a11a361652001c003014e2d0207dc3fd1c5a0eba078cd9d0d7e367c2ea8623057d039e0978368814f000c07380a70006315a053c00301e20fa47d9848f20c6471c2b485650aba02c407e822d014e40fc07d40a7845a0f543c88157014e31540bf8da906b63c3a07dd0ed1fce03ec5e940a7a1da3f9c0538bd281fb112c14a8d1902de12ac238903f09ce317a07dd0c91c3d03ce1c58da9068103c600180370f220fa4681858b0a7a11c404f8c5f00f714a40d14037889e034a001c07b0522000c03d80bb006d037e0248fc2806f031c3c880df006d03be0248ace81bf027c06f808116aa2d3404184330a523f9c077870d000e3d72077c4590e1e19e482a8b3c806f2c4c3c880df006e027c5934037810a0d247f3800f0e1a344c73d8f9d162e08b401b40df962a36745a1407b800602ec03d40a780620f2203dc0c700f6037c3c880a700620f245fa80310792027c6348e350a52265c10a8c48814f2e2c1f4804b099e38d404f80ef177e31a40198fe7014e1c42077ce3507d2012c5cf84cf006603ba076c5f9200903ae09890ac80f7037c3c880eb013e01ec5cd85290b520a5a03dc791013e01ec52285a9065a086c11d82e501d901ee04285a900f502062d4808081d71e4404f8031070e47bc2d48621220a19746cf89af0e9a080c07540eda0ee45740fe4081870e47bc19691050101027e1f484491f8612444c28067013e059487c40df81be03b2077c2e3014e1d52076c053018e2e9a075d15f03f903a671a8c0e81bf38d40298c4d016f00c400f40a78ce60282040c631010102868f785a9071e19743078d3b0c7a12ac2a980f9042245b2040c1031a4a103c040409f88923f0c2488e310032362477140818036396a03dc52911920d22001c0c7000501e60298cae8007000c5d2404f861a107401540378262086c7ee40038006013c03c8b7116b600dc1e44079809e000c0188077a292423202ac0531b3a3362027c003009e2d6c01b801e809f000c21980310106312c76582151e46367c33b86790e1e116427084d31eba086c41f87bf04d605d4402806f0f4d007e10a908c80072e9400f80bb168a03a40298e1f0cee344c0018c25238a0e3c2d481e7211d000e0748e1f0cf21c3c33f8731086600c47d48fdf07923f9c1eb800318d243fc646401f8f22014c0c0907705d6088c00f8a2f17b6079c889826f07e208e41c48f0f02d9007e5a280bb030241dc111838703ce29d45fb804f231e387c61e81251f9e2ebc17490b306820cec20e8239003e3a1a027c6771a2644a48e2403f9d6e360476c403d807635dc00ac0c1007a005402a846a807b03f400ac03d002a0154073403d98b6005601d804f007e098c00a8053009e030401e80b500aa083c07583a1011e041405a805317f200dc0b94015816a00ec027803f002a098c02a8076802b00f401d8401009e00fc00a8057020e27b403c81ed19e6155c0c9802306fa059486b8d6e80f302d45fd8101031a)))) (q (q (q (ReplayFast.packedGroup 6 0xc12180d300120fa48e3855d0016000c6da867f0e621d6421980371eb6167411686210c7e377468c40098016000c02980090312004c56c8ad517b636d4036805508a23092036cdb50cfe1cc43ac820f0062014c56a8ad919c610c468780511eb608bc2ea8017073a16741cc83970c8245a202ac00b0006014c0098bdb0012062427e8db50cfe1cc436087590cf6083c018808300a62b5456c843322ee343c0288f5b045e08c431085d5002e167431f903702ce1e543cb8c910e1219642a5836d073214cc12a81d900da199c06a86628027002c0018243089e004c0694051841e343c6da867f0eb23d6c2ea87310d82014c7dd824f03a6005a01bc0a11b69004e00580131749005e04c8fe0802710cc031844b0016000c0188db5041e45dc6cf867f002e0282004c4330016000c0b580530012133c0098bdb02c232bc0188db51326367c68791bf0cfe19dc3108545045e1b04398901706da196431f859d1fc21d243a787470dae1cdc3ba82e10a5617f427e874d21fa22040ae40138016000c121844f01a6002c625800b174a00cc031844b0866002c001816b00a10026219800b000605ac029803700122b6456a8bdb195e338404180311b6a264c6cf8d0f00aa19dc29484e109a6150434c8ce31eba43bc0098397192239a40788112806f002c0018243006d0026219800b000605ac225806300122f7c659803100a336d48bb8d9f237e19fc00bc3d70c4208b439891c71ad61574381400987aa0274219800b000605ac121844f002e0bd404d81d5008e405404a800907160f5c8e38fb31da21594247800508a636a42b98529130e01444c7896d13210256219809b00c6112c0058003237e0a2404a409b8016000c5e08031132614a47688cb48013002c00181d5013a10cc121844f1f5243343868711045a19cc90091f508a612bc00440958016000c0ea803302d610cc121844f010636d44c991771b3e19dc1eb84e109a63b448e38f5d000a15cc3dd40178866002c001809517aa00c44c98529002e31a204ac00b000642fc6ce87590e2a3f9c00b8be0810f002c001808f04c20d72028cdb91fbd00fe11681ce804304f44b8401f981a32cc65a85290391005e0058003089e090c76880d28017029c005842b027a371400f800b0042029c7898471063e10ac84186210986014400b89ef14ca3c641bb402180a2008400580a7027a10ac00b8dc5167d008600f8021002e0a2c01f89eb028e2832005c051003e113c12180d7002e029c005812f010e28241458b6105b22824121820d014a01f42ca853d0c420c946d0835b1e21021e00f8021002e029c21b8a0d03520be2005c01f00a2008400b83930016021c5c481e316a5021e1eb801f00a2014c11980850042005c053843307460e4c21b8b5517060d1477490e91c821a2c20d8c690aba3e740208229027601247ab809a80a3113c00f824301ae008400b8b3b014e10cc1c98095167210ac09e808716563c4c238831f00a1021e215824301ae021c25b8ee900a102561a48fe7010e1c3c8c982dc8043007c04a80a700423eb4238810107ae014c18f813d0856005c0818dc516b9025600f80a700423eb4238831f027a10ac227824301ae005c028cdc51659008600f8017014e03fc1198053020a056c097805107ae025401089fd05162d740d48baf16e50146082801f01fe014c1198017223e17cc028911b13f9041600f80ff00a6021400b80a708660e4c00583d7020627f45c08b4f051612cc14f8b5d082643a43af814516e61e2409d82c52019040e39c9005009215746918ec504d9002e00f8233010a005c1c98fa9233e42ec88f870f0e1a002c2f9869b1a26014476c8275141227ac0888e6881ff113c00f824301ae005c07f8b2b2236014c59a40ff889e007c12180d7002e2ce44f089df014e10cc1c9808709663ba48748b2d166204ec806840b081e014c59a80ff08ce408c1c58067036e057c75241018866467c0008d9681ff3b3c59a40fd895a0472010c433200a1ce42ae80211d8a3eea010c02100923a9c6de4017814e005c1ef80350866365c238844f0486035c8e1919d01fa04f42158f39095a130c1c990bb010e371460040fd81fa470c5fe83df1f521c3c6bf91c3217e0c1207ec05323860f7c1c980fd185e07bc60240fd87be3ea401a84331b2e11c438886730e1a470c1c980fd180e36c41f88c3520ae1ce407c80491f4103f61c981ef17dd0146119808500a610cc1c98fa9233e42ec88f87150002014439890891b2e1e242a1853f1fc2118439f40a7889e029c12191d281ef10dc59340ef8386017a076c43508622cea074cda50a6d02de39c849101dd007e00f80c7014f007c00b8003078a2c5204ad11b1701007e5a08017803e113c00180d7012a00d41ef83a30f2202dc09e80e9014e365c22b83c308e21c3429e8f131e7213dc689863501da381c887801681db2934562899f151502de04a801f000600d41ef83a301da029c6cb84711f3200d41ef80b703ca069a076c003003e0254074c4bd01d2005e22780d700a6005c60c40b7889e035c00b8b90812b007c001844f0129029e2278435086203da04ac0d718ba02545f9401f8176031c00183c5016e007c001879101da2e6c50a83df0726014c26c8fa9172a2e3c3868db1014e2e32076c017000503a63c884491b6e050a05bc003078a) (ReplayFast.packedGroup 6 0x2d1c003800b0006005c107801f00023b0c544802f12250006000800906b22d32003c43300a600245a3800907aa001c09280131b8e27941b74013800e0f9c8e3855d1f66123c24a90630016000c00b83d500c6083c0048243089e001402b85690aca095c6cd80131b521964861863f0c96167430c875f02a219e4043400787ce471c2ae844b00c6002c0018017041e023c003867f045a1d643988d6b0b2a16743108670800f002c001820f032e023c1eb867f238e1cc413f4001886600040058003002e014c1078009132a1164003870f0e2a12b433c8d7f0d821cc42c98595011e175426d8125003208b46e38021170100060058003002e083c0048fdf0e1e1c3433c8d13011a00046918b288043112c9008b4d052a12dc59e40198016000c029820f049e07e47dd40078016000c00b8993000e020c8c84017802e00240298b210012014c4fe800b000600645c080b1027a2cd46c58203014a11f413c401980a600244fe800b000602c459a81a90381005e00b8021003200240198b2513ba025a019c01700420064004800b000603dc589401980863b0c00c40259a26071200cc0090016000c00c83e71a0614f4012834d006628242398b748067002400580030a5228340d48c68804b002459d80771671006600480ed0016000c12184590e2a1c343988d13004a0d3400c8b8905620c3a00cc00b0006006421b8c68804b002459d8b3907ce01da010c017003f0fa4004800b0006027c08189de802f0f9c8e383d50896002400580030486113c831803713ba2c9c21980050ada005c592842706de1b6c4cc82670906379200bd1c70aba3f9c29487150e1a1cc4382803f1f75004e0228182802307446e14009889e005c00580030486034c004801300a6005c5d340098026005c004801120fe008400f85291755007e1f48fb3092a01148e3855d0896018c21984590e2a1cc40c0802d242e078414a4011802e00241f491c70896004400580030486113c00f800500ae15b44cc86db0906037200fc01700120fa48e385650ad215747d983d500260044219800b0006090c227848f092a007c0108529000a28fc90d8bc71b3615cc01981d5024608b468c816f1b1a12ac16f84811cd60a0c14c8de50c62009432c817d0c7e01fa010c0170022004c5d6401f802e00241f491c70aba3ecc243844b002610cc22c87150e1a1cc4382801f1f7608b468c8295039e05147a58bb8803f1c5439886c10e1e35fc00b800907d2471c2ae8013002210cc00580031792167410481d50b2a18fc12a862106da196200bc0110016014c058805b002e338c005800300a6309421b806d19c1005e00f8041043e008400580030486007c058805b00f2465c889804b03120fc4029807d1c9627dc119843720021a142ae8ae90c7e35fc03d8cdb041a48b42c9859503a6005a03ec00b0006090c00f80b10022016c03c91972226012c1f88aef15d633a44fb8233035240042ae8c690c7e01ee09d838b0cb237146d4840b0775005e2ea8016803f002c001807b12be0044058805b003e10ac005800300962a7c54e8e4b13ee08cc09e90010d0a15740ee863f1afe061c29e85930b2209743108dae803f002c001895f003d01ee058805b00f3002c5fb405b80f202c4008800b0006014c75d83fd20d2340c02d853d00ee30bc57b81af197101e675d83e91a0614f477680b10022002c001805b00ee01e410481d520222ff203cc00b0006304c557807d041a0d3465640778b1611c4681853d00f5016e005800300b608240ea901117fd016e0058003182a2adc66081a906e500de1fe8d030016000c121844f0f0a15b40024011802600dc0088ed100120fa400580030206284c04f40378022002c001803700b60fc48028ed1015615744fb8a5280b700448e4803680ab12cc7204037806e0044005800300aa0fc40818bf680ab00dc008800b0006090c021842907d20ecc2a9834d00b618f42489005013e0f4c2b682ad095209048928d8902e2197a01bced10023004c0298ba7006e002c001805300220154612806d80da0584104807880db002c001805315aa090c0208fbf1f4601f4808821f030238ca02acebb002300dc005800300a6090c0088c2519c22b540258e4b046606a4342900119b235fc31f813b0716196431085950b22080c104853d195e06046d082b71b89004601b800b0006014c83483fd1a06162c29e854d0aa611e41a6801119ba2bdc2398c2e80230d34219800b0006014c02a820903aa004480884b3227a039c60240558016000c6078aa1035232aa028c26900ed00de009805301622e9a00cc00b000646cc22c40138026113c044800b0006090c06940138016000c1078031011a19fc3ac80890012455c00c800b00060224009820f00620234029800908660ff433f87310d821d64121805100aa32e42c98f5b006e405c310822d06da196431f859d0aba43643a682a70c96170430b8271226e07c202ac00b0006083c018808d0cf21c3c0298fe718ed014600c80890026014c00483fd008a155c1d9841118ea002c001820f0062023433c870f1fce3674634823d006d0066044800b000636d433f87310eb2083c004843322ee343c7ad83d70a7a188401b822d02c61bac690801900460ecc1da84111eb211e4240863f0b3a157429d857f1a9a015c1b14037a37e0142009c44f0016)) (q (ReplayFast.packedGroup 6 0x245eb403f9c961a1c37d86730d0a1bbc01a804b000e0e9c039847101f2128c2438f51174d00be0688007019e11040108393010a2c6c1198403005e446c8028b170aba0152017c0071f222c840d280070466111425684b3162e056c06c8522804300bc775802f007e013c06390690042014c4af811b013e01da029c07d0066027a010c17d008610a404e83b900d2018c0108053034a396c25980e70129018e4af809a809f001c053403f805e05f4097809f00fe0e542208007023a010c2148127010a031c031906907fa396c01f8d03041214f477384b301ce0232024c04b04664002017c007009203b40678b1f009611140688bcb046600bc80084ad096618fc291815b1765012606480ec805f001c4fb81a50aba2f6c013c3ed2009006e2248080800f0124013802f0136001c1e280ec800f03340558031000e047c05284bd088213f4213847d1b8e41e4092808b0cee344c051822d003500be01380cd000e11140248051005e013c62b818307de3162027c031019a001c0138051097a11146db842308820f1453981671bce099c6ad8199024a398c04581450cee1dcc635812d220d00be066802e8093009c22080cd000e08cc10787570156014404480da804f009c06680b7168202dc0278039004e0334003820f13060bcc0248ecf027d02de0278039004e012c4c18c5d009e11048e880390096260c01380cd000e30e488d8027009e00e40258983019a001c0a18445080602dc6238a6914da29bc535809d18b204841ed877102a102de01c804b13060e4c79187670cee0f6c05b8c58809f0334003804f1dd603345a28027009600c44c18c56809f013c06680aa809f013c013c0d101a6033401380d1015502de22080cd016e001a044c0391689009e0688031019a001c0448027011604ec8778128804f033400382430f220f14076809f010e00c422080850cee344c37a8d7b1c2612cc1168145012e00ac1e48122801b169c32e4007800e03440b581490f22001c00680f3013a30e45378c47004e31740b2812182622ebc85982e9043a3f3c1b3815d083a3794090828f05dd059601883c918a9009e53787910846417c78a81db18ae11c423f847703ca3dcc6f283db0d3a3162006c00701a205ac0c4814901e6001c2208c3914d629bc41182150cfe19dc3ab87591a2608b42018e13028a009c2d3800d0c42165c29e90db0afe071c0f882a7071a39d20a4c16b009600c44c140f382d600c4079816518d205247258d1508d905260b2814918bd05960a480f302d6267c342867902a10526068800681e7001c068816b01e619dc689899f1c96317a079c00701a203ca096c3d720b503ce0b5803120aa012c079898318b903ce0b2800781e600ec06a816b000e267c34286791045001e003809681e70354003816b01e600c404b8d4701a503ce8b380d5000e05ac04b80ed133e12dc1c9840c800f0354003816b0062417c07683c50285001e0698007024605ac220812d1cc600c404586771a26392c33e872701363a340a484af010a03cc0ba812d095e0f1431586f501da417404383e91e0503ce1c78031011619ec33986810882398c0a2804b050a03e403880dd014234e43e48344800f001c0b5804f8062050a003c0f3028a090c3c8816b0882001c3ab822d009d001e05281310406001a079c16b08823e6c34286791b76080c731812504861e440528007800e0ba431b815d01e63794737416b815600be017803913c6279c14383c5168100be4f189e7168a10841fb80d116820a1c4b4802f1ca9037e1fb816a80a3111425e8db707ee0142051cd7b0146345c06f8102804f16dc2df82f1004d057e2db815e82d701142c6816a80a341cc02b8423088a01420c1c3db0e2d00ae1748b1900550336066817a82ff0fdc6fe41298252025a0bec0cd0079037e06f807e82f7033c01e4177892e09c480440598a7a074402c41738726391a0b8c03d020504e6211813882db1c1c012416b8ab237f20b3c44504d105962d3833282c342fc3159114804b1104012415f8b860e6a0aec4cb07790566262839e82af0ff4190414ba1a2052a0aac441058505460f28dba829f247c0d841438136028406e8286827f2da450089fd050d036e7e2867f0cee1cc468984410f12009476c863f169a051480d40018002036a09dc00105b504ce0008c9a825f000450241278002281a091c00118c9047e0008a7e823b00045914117800214b208ac00107c1044e00083e482230004663410b8002334a083c00117d104160008bea820700045c3410180022de207fc00119bd03de0008ce481e3000467340ed800231b2075c00115bd03760008a8081ab000463d40d3800231e2055c0011691029e0008ba8814b000454140a1800229f204dc00118b502660008c92812f0004620409580023212047c001152502360008b50810f0004639407f80022dfa03ec001196d01ee0008be280f30004675407780023332036c0011709018e0008b6a80b7000465840538002328a01fc00116bd00ee0008c4e806f00045e2403380022aa2010c0011559007e0008bdc803300045e7401780022fea00ac0011865004e0008a5a801706fc3334003841a2e8a000c0010006113c066803a800700046bb800280132ed48778be6800f0e1c10d80ea8007000422780cd00290006005800100122d12000c0530012) (ReplayFast.packedGroup 6 0xd472586870df619cc34286ef0006002479b8f5107b603941d383a90a861c8200ec01d0043001c012401d818a004601480078076013c3b0800d048605ec001800700760414006801d00222c9c01a8e4b08061a1434386ef0ce61bec0108be707b63cdc7a88e19074d0086001800700764784082401d8076003400180071aee00740828b2723fa257c5e4401d9aee00ec006800700a204744af9167006d0046003803b00062f843b0801e801b000c006801118bd0036006809b0023031c008400d888a0034008842b1ae500460038069001a0064001876117a50036004800700562f44004800701a2041a001c003000e00440334003800e00445d080a700060db40678b15001a0122008c0c9005e0044001836d003a01ac010807f1c9601247df86850c7e048c6bf820d1b221962010c01d0096000c1b68233001a400200ec2430192014a008c00901a6001c0648baa8007002400380031756034c02e80090006034c0038bab004201dc00480071756034c21280111c96257c3448c510d8247546e2820d0656319a001c021000e00ec053801d174a0e4c0348ba1019e000c58a401d800e029c21191fd1aee11f41fb8b9f162a0ec44af801d174216ac22e826504be35c201dc0c90182031c031809a8043008401f803b00823aec076403b804201940658065007a0e4c01080ab009601cc01d8eef00a900ee01d800901a6016409140738012034c2158225026e3bbc04b4065807a008400480410136034c031cf6f00fd01060648020807f0194010403d8042031401080c30079008600380a70102001c01080091756029c01f8ba5072601a45d0800380fa000c039403fa3fa11f41fb899909560b5c6a94021800e0104053803f000e01040538009175600840318b9f23fa2e941c9807d0103033c58a407d800e029c0048bab00963bbc09c8b9c80830084020807d1f7e030403f8063167e478c62580fd02d1018e104806280ff00ec4af80aa80fb0024069801100ef03145a54011801208cc4af8e4b18a21a24360801104a50106004804101a601760658c5c80830084020809b23c6315c1c980c51682012c7778135187101060a082270c720d0a010c00700ba048c5d1802101963152010c0071746048c0048c67084a02741218073040608246248dc50302370c0208137033e008202ec00700ba01a45d0820d00e747540b686ba80d3001c033c0d1014d017602e806501923dbc01d406580120324069405d8012016406980cf1696257c0688c5c80b30164109805d00c6257c06080aa80c70164215843f010a257c8f18063168a04f41c991e5063d018e062805880bb016402e80c9013501760638059800e029c0678b1512be00fe0688ba08057002462e80090196034a014c009000e2eaa012c00901a5008620181811d3a07ac20b8fd10af206d40a7891709e5006e263861704cd002600480c90035002600d80cf00ba00940038029163600840048b268043001c0108b1f0726006c221803f13ba016422083ed130a021425790e90d4e2c7439880f50f12003631f800c8053006c012803f07da110c4c28021000e00a45158bcb00b227dc2ae9005005500a600d8025007e0fb42218985004200a44fb8a6b00b20024015405985560ad403283be807f019c2b487828057169c6b98d9b0cbe0b9c73a84110cba0d946d682a71de100a6012801b0aba1e0c033802307da110c1e684871ece40141c9804b130a133c0038085088200a45358bd3095e05cc204868b0e5e3fec116859b0a2e05140a38bb10b4e366c015815f0cbe382c2bf4029803615741f69005000e05a42578bac804b006c201800700b200a42ae802516422c6c22082330b421d943458792804b0164014855d003600d4031843b07b61e2c37c86f7004a1bbc0e89135007d018e00389f717990166003802117962f6c0d284af00122f82014c00700522c8458d81a5001212bc593402980521bb401a8063000e15fc004853d007e2f345f384af02d100a603180071f22344c01483db0afe01642c340638b4e006a014c0071c962f32012c66f006a3db2010c009003600842218dbe80430094257801b000e01740108b21146628dc5e6895f02aa2f0c3a880df05d642fc5eb402180ba001c7c88025095e006c04286750d0a00840038d231635008604286750df21a141ca844107ee001c72583f90b4e36fc010841702ea05e40b78eef0cba0b9c5d8874d00510176068801a804b006c0038b27004a03445e94025800e257c1fc8bc8804305ec25491ff090e11941e381772275006e02780c70042048c04d803d217e1d44689870702aa009472587931db21e24256817100fe051431f801a8043026c02e895f0882021401e802102e212bc774834d0201017604d803d026a017404a808d00420d540998169013101761198441010a12cc01d83550042017474b868b02e603b202ec10302d203c202ac135012d00fe1ed83a880130024027802180420024017c0c70135008602a802f00420f5c01f402180aa392c34386730d0a1bbc0108035009600bc1d3805d00e50156004824300a705ec055402f848605ec0048021015600bc1ed8086805f392c34286ef006a25d434183a903a214f46d0803a80130324003802f01a2100c5d0802109fa002401fd0050aba27da004ce4b0d0a35fc2208393000e00fc1ed90bf053e))) (q (q (ReplayFast.packedGroup 6 0x6400587910486015c00080b10639006600587910002006405e8209006500660058001016a0a941578791048607c402b80bd025e00cc0ea89628017006405e800102c61bac05a844d09fa124c05d801b09361264058800b003a007c300877d0eee1dfc3c087010d8a1cdc3b48117129e23e401680d7022601bc49882a70af2254c02289cb1296011c16a89430bba24ec11582f50646008a023c0ef057500b600c801b0936058c00584fd089a02d43758001017a124c05d8499003a007c300877f0e6e045c47c894f0f021da43be870101ae044c0378931054e00b4022c38d04b2017a016c1631396252c32e865f0c8a292c17a832700470dd41a38946803f13f42268163016a1bac00080bd0032124c05d801b09361264005801d0162255447e81170e6a1cec36386ff0ed2011c6cd89cb129a007c0f882d5128a008c32e865f0c8a178c278863d05ea0c9c1ba83471291008e2bc89570bba24fc1158075064625641c88948803f254449a806f01ae044a00ec2bd003a045c39a8779003e23f402382cd0592366c0f88988803f0b3c76a8f3f0bfa0b4416588fb0b9a23cc47a88f7052623fa00ec8f905a22552005c1630dd6113400c801b0936124c27e800b057a0a6c14e804b0d4a1cec08b801d0702380a00ec01d139a0b44485401d85920b2c487400b8016058c375844d0032006c24d80b1092602ec05e8001016a13f402286010eea1dfc3c0869f0e6e1da408b8023005a242c1a58f2d06f20bd400f8051003900b62498499089a13f4071804b009e0d5c1a7834b021a26e44e789c5242e02a428c802c808b002c0b186eb089a006400d849b0926000427e8045137a013401189cc809b243c071834b00961a8c3738f2d05ea2afc4e082f7061227240f989ac808b058c375844d0032124c0238d9b0089011e15482b31c05011600c801b0936272c27e81170e661a7c005844d0162124c00080b5008a012c1ab834f069626ec4e989c70152146408c802d83ea07dc0168267075a011a022c0190036126c27e81170e761da405880bb00020a84071890d1e5a0de417a820d0099002e0b186eb0032006c24d80b10926126405d8001016a13f411683531a4201846cd800b053a038c0228601121e243408b873b0ed23cb41bc82f5048e01361158908808b0d4c3bf87810e6e1da408b890b1e5a0de417a8247003f08ac482400b86a6007c35086a50ef21ad439d81170016011482181bb121e27344eb82490679002e3bc82a71ab207c415e8601138209cc00589d90ae6276a005c5f3001501164c780e11201007e1a9804a8037006c05d8068803705640b186eb089a0ff4255801f01f6131c00d8e6c803f04241fe815902c61bac226840f1eb2408c3228f0f00be38b40e181cb0b0900667688019016202f405a80ab0176000425483d707fa035c088801f01fe39f402d401982c61484324844d0dd60dea000c0bd003200043c880eb0486035a000c001008a006424381630dd602d422680b10176474c5a28111003e03fc21c8083041e36d4026867f0cee1d6437b86f50b2642741e384ad0a7a0172011c381004501762ae83d720a6408c0eb404589220002011c38d1c050066011847d008a008c00084910932155c00c82810b8a015c056857e8033058c02e8f590c8a113420790230822155c83480230002126c05d8493092202d4055804508ca121c3758157036e438c8b2814b0aba159c328820305764294091806d009a01ac37c86791afe36ec00c90bf020d01b603d8d9d00f101ae21c83c6804724ac05d806a8003058c375844d0a3e103c26384c501760004011892100d302f40354023817a047a000c06d02c63c0405d8023017a02d4690822d0162113428f84c5095a103c7a7800100d2474c02e801f1cbe121410785eb1a5e074480c400188e2048c000807302c2041a039c47101560004039805d23a603da039c0310246082c048867d0e4e18ac275406d817602f404d402382c6113429080231b123d3c05481b9040101ae06b80ec80d3029c09480d280cf10845b24065884637841eb8d74808702f40214063a0461244074405d8aae01148d740598192005a02ac4231ae647fc0ba876280a7083c006405185ea04ac10280188007000c5c5404f80060532025c00302a501260018c1c8087000c523404180062ffa01fc00317e900f60018c048077000c617403780062fda01ac003186100be0018b288057000c614401580060052014c00314c5009e0018a60804b000c52840138006004a010c003149100761058036802f000c00b400d80062fca003c007001a0cbc0018c1d0172042a006c00300da001c5b680bf1671001e5a5800701a602e4001800d002a03145cc840503da0fe461480211f3d0036069800d01720072010c67f0eb237d42c9401d800600546098b991d3619fc3ac85931d6e14f41fd8c288023000c2d38014801b0314069400980062ff2003c003000e002400a80c5041e2e62004c0b9041e02bc0834007800601b459c820f01662c92001c0090006001c008801d0042109400691fb1711003600680210022109400380030012257c0128027198232cc5588ab50086059c72d4027804a00840088425000e000c00483f923f633a2012c00d13ee1574010800700060024012802718f900960128021002210940038003001247ec6774025801a) (ReplayFast.packedGroup 4 0x19dc0418393087a36c434684ad00160f6c01e844300c9000e02c8002803b005c02980c90005006e00b8423224e169c00b40198ec2005a00acdb50cfe1b0480b81d50cf619cc0188071059236cc107824f04621d642c985410d5e3adc6cf86230c4e19dc6ce808306ea006c37284b10dfe1bd408a401380260004020401380b2000c0088031010612bc21e80191b6a083c6cf867f0cee1a0431386230eb21cc437a8eb502e6164c2f88399001e0e5c29e801522d2004c012817f004100566da867f0d5e083c6ca80151d09006e0188d95202e07543368071049e1b84164823106e90066003800c802b19b437e8114802302ac05e802e800f034400b4001800e000400a800c800f000400d80030032000401b80390022001c1e485a7041e000401f838b0cc9006e064801080333bac008401581a20042003c0070ec200460008016800f000400880070091004600080d10029001e0008015088a006c0018007002200a40138019041e36d4015867f0cee1d6437b85930a7a0074207801f0046018c01d402387b6024c7118ffc803f100c00a401d9bfe0052008c0010021006e06480148033000477580148017083c8908d9e80030004021800a8003002c3c880b5025e000401981d500ae0a94157824303e246b40478163126609f44bf810f1232)) (q (ReplayFast.packedGroup 3 0x35400280110006005c6da867f0eb219dc10780830142037475a8f5b0b260e6400783970c4e188c00a9168800b034c003847d084e0ff400484ab13163f542a68001000a015c0ba81dc800f002c003842301d9001e00380ec8017002c0014011819a004200ac0150026005a005c423000f002c6b94005800e0012001c003000e035a00bc0070135004e05e8002801b02c4001400b888e000a004c0670005001e05d8003802e000c06780130011000e00b800308fa0152001c007006e003400e8003002e033c00b80390106006421180111b6a19dc00f801b006a0f6c37a84ad0015007e00b84230072367c31090831b6a) (ReplayFast.packedGroup 0 0x130002003405340018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27184 : (runProg 6 (evenMask 217) (s27184,get4 s27184 0) p27184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h55 h56 h72 h74 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4252,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5995,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 Z1860 116),Z7054,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z191,(R Z4503 u124 124),Z191,Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6203 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),Z7310,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3380⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),(R Z4945 u112 112),(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨Z1506,Z6582,Z1506,Z1506⟩,Z2385,Z3656⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5360 u124 124),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6850,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R (R u116 Z2695 116) u124 124),Z3864⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4301 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1129 85),Z6047,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1932 101),Z7118,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3158⟩,⟨⟨(R Z322 u8 8),(R Z4573 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1372 27),Z6365,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7503,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3463⟩,⟨⟨(R Z669 u69 69),Z5090,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1533,Z6722,Z1533,Z1533⟩,(R Z2431 u112 112),Z3718⟩,⟨⟨Z921,(R Z5450 u56 56),Z921,Z921⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6905 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R u55 (R Z2829 u53 53) 55) u56 56),(R Z3962 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4356 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u119 119),Z6081,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z7180 u10 10) u74 74),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u55 Z3225 55)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4648,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1396 27),Z6460,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),Z7552,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3550⟩,⟨⟨Z717,Z5221,Z717,Z717⟩,⟨Z1550,(R (R Z6752 u10 10) u74 74),Z1550,Z1550⟩,(R u54 Z2548 54),Z3780⟩,⟨⟨(R u91 Z964 91),(R (R Z5635 u112 112) u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1787,Z6949,Z1787,Z1787⟩,(R u121 Z2940 121),Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4432,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1237 72),Z6146,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u57 Z2070 57),(R (R Z7238 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3317⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R Z1469 u21 21),Z6539,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2345,Z7735,Z2345,Z2345⟩,Z3614⟩,⟨⟨(R u80 Z758 80),Z5316,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1590 91),Z6800,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u55 Z2613 55),Z3823⟩,⟨⟨(R u116 Z1019 116),Z5960,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6996,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z2977 121),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4260,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u54 Z1108 54),Z6005,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u53 53),Z7083,(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R (R u37 Z1888 37) u38 38) u53 53)⟩,(R u57 Z3112 57)⟩,⟨⟨Z247,Z4520,Z247,Z247⟩,⟨(R Z1331 u10 10),Z6238,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2188,Z7335,Z2188,Z2188⟩,Z3388⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4963 u124 124),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1511,Z6607,Z1511,Z1511⟩,Z2392,Z3668⟩,⟨⟨Z883,(R Z5370 u124 124),Z883,Z883⟩,⟨(R u128 Z1647 128),Z6869,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R u116 Z2699 116) u124 124),Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,Z6061,Z1138,Z1138⟩,⟨(R u101 Z1938 101),Z7131,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u54 Z3176 54)⟩,⟨⟨(R u72 Z332 72),Z4588,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1380 91),Z6370,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7512,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3488⟩,⟨⟨Z680,(R Z5144 u56 56),Z680,Z680⟩,⟨Z1537,(R (R Z6731 u10 10) u74 74),Z1537,Z1537⟩,Z2437,Z3747⟩,⟨⟨Z927,Z5487,Z927,Z927⟩,⟨(R Z1735 u38 38),(R (R Z6909 u10 10) u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u128 (R u116 Z2903 116) 128),Z4064⟩⟩,⟨⟨⟨Z88,Z4368,Z88,Z88⟩,⟨Z1206,Z6113,Z1206,Z1206⟩,⟨(R u101 Z1995 101),(R (R Z7204 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4659 u56 56) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1400 27),Z6494,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),Z7646,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3569⟩,⟨⟨Z742,(R Z5255 u124 124),Z742,Z742⟩,⟨(R u27 Z1558 27),(R (R Z6756 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2561,Z3786⟩,⟨⟨(R u91 Z977 91),(R (R Z5690 u112 112) u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z6954,Z1799,Z1799⟩,(R u121 Z2945 121),Z4147⟩⟩,⟨⟨⟨Z139,(R Z4456 u56 56),Z139,Z139⟩,⟨(R u72 Z1244 72),(R (R Z6185 u10 10) u74 74),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u121 Z2100 121),(R (R Z7243 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3337⟩,⟨⟨(R u27 Z531 27),(R Z4720 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1481 85),Z6548,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),Z7754,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3619⟩,⟨⟨Z776,Z5329,Z776,Z776⟩,⟨(R u91 Z1597 91),Z6820,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2630 116),Z3833⟩,⟨⟨Z1029,(R (R Z5964 u10 10) u74 74),Z1029,Z1029⟩,⟨(R u116 Z1847 116),Z7010,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2981 121),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4271,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1112,Z6012,Z1112,Z1112⟩,⟨(R u101 Z1892 101),Z7087,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z272 u38 38),(R Z4540 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1354 u74 74),Z6258,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2201 108),Z7353,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3434⟩,⟨⟨Z622,(R Z5069 u56 56),Z622,Z622⟩,⟨Z1516,Z6654,Z1516,Z1516⟩,Z2403,Z3691⟩,⟨⟨Z901,(R Z5401 u112 112),Z901,Z901⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u55 Z1157 55),Z6065,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u37 Z1960 37),Z7140,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4608 u56 56),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1385 91),Z6378,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2281 37),Z7523,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3496⟩,⟨⟨(R u80 Z700 80),(R Z5201 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1541,Z6737,Z1541,Z1541⟩,(R u57 Z2490 57),Z3756⟩,⟨⟨Z932,(R Z5495 u56 56),Z932,Z932⟩,⟨Z1760,Z6920,Z1760,Z1760⟩,(R u57 Z2926 57),Z4084⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4388,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6129,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2016,(R (R Z7209 u10 10) u74 74),Z2016,Z2016⟩,(R u128 Z3299 128)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4672 u112 112),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u27 Z1404 27),Z6510,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2330,Z7655,Z2330,Z2330⟩,Z3577⟩,⟨⟨(R Z748 u16 16),(R Z5274 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1566 27),Z6771,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2577,Z3810⟩,⟨⟨Z989,(R Z5748 u56 56),Z989,Z989⟩,⟨Z1814,Z6976,Z1814,Z1814⟩,(R u57 Z2949 57),(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4472,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,(R (R Z6190 u10 10) u74 74),Z1254,Z1254⟩,⟨Z2117,(R (R Z7252 u10 10) u74 74),Z2117,Z2117⟩,Z3352⟩,⟨⟨(R u91 Z555 91),(R Z4917 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1493 85),Z6569,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2374,Z7803,Z2374,Z2374⟩,Z3635⟩,⟨⟨(R u80 Z809 80),(R Z5345 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1617,Z6829,Z1617,Z1617⟩,(R u116 Z2679 116),Z3841⟩,⟨⟨Z1036,Z5974,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z7039 u10 10) u74 74),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 (R u27 Z3012 27) 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4288 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1122 85),(R (R Z6034 u10 10) u74 74),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1898 101),Z7109,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z293,Z4560,Z293,Z293⟩,⟨(R Z1358 u74 74),Z6358,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2251 108),Z7371,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3441⟩,⟨⟨Z650,(R Z5084 u56 56),Z650,Z650⟩,⟨Z1528,Z6717,Z1528,Z1528⟩,Z2420,Z3708⟩,⟨⟨Z909,Z5431,Z909,Z909⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6895,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R u54 (R Z2779 u38 38) 54) u56 56),Z3902⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4348,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1175 85),Z6070,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z7176 u10 10) u74 74),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u72 Z386 72),Z4628,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1391 91),Z6382,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2294 37),Z7533,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3514⟩,⟨⟨Z707,Z5214,Z707,Z707⟩,⟨Z1546,Z6742,Z1546,Z1546⟩,(R u121 Z2529 121),Z3763⟩,⟨⟨Z936,(R Z5535 u112 112),Z936,Z936⟩,⟨Z1765,Z6926,Z1765,Z1765⟩,(R u121 Z2932 121),Z4124⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4412 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,Z6136,Z1232,Z1232⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7229 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u65 Z443 65),Z4688,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1425 91),Z6535,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2336,Z7688,Z2336,Z2336⟩,Z3593⟩,⟨⟨(R u80 Z753 80),(R Z5310 u124 124),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1580 91),Z6795,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2587,Z3816⟩,⟨⟨Z1006,(R (R Z5844 u112 112) u124 124),Z1006,Z1006⟩,⟨Z1819,Z6986,Z1819,Z1819⟩,(R u57 Z2953 57),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4488 u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6198 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2145 108),(R (R Z7266 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3373⟩,⟨⟨Z565,(R Z4930 u112 112),Z565,Z565⟩,⟨Z1502,Z6578,Z1502,Z1502⟩,(R Z2379 u112 112),Z3644⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5351,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6840,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u116 Z2686 116),Z3860⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5989,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u116 Z1856 116),(R (R Z7044 u10 10) u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4239 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4253,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,Z5996,Z1095,Z1095⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7058,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z3105⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4504 u124 124),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,(R (R Z6204 u10 10) u74 74),Z1307,Z1307⟩,⟨Z2160,Z7311,Z2160,Z2160⟩,Z3382⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4953,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1507,Z6583,Z1507,Z1507⟩,Z2386,Z3661⟩,⟨⟨(R u65 Z866 65),Z5361,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1644 80),Z6851,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u116 Z2696 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4303 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,Z6054,Z1132,Z1132⟩,⟨(R u101 Z1933 101),Z7119,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u54 Z3166 54)⟩,⟨⟨(R Z323 u8 8),(R Z4576 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1377 27),Z6366,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7504,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3465⟩,⟨⟨(R Z670 u69 69),(R Z5098 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1534,Z6723,Z1534,Z1534⟩,(R Z2432 u112 112),Z3719⟩,⟨⟨Z922,Z5452,Z922,Z922⟩,⟨Z1712,(R (R Z6906 u10 10) u74 74),Z1712,Z1712⟩,(R (R u55 (R Z2830 u53 53) 55) u56 56),Z4052⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4360 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,Z6082,Z1201,Z1201⟩,⟨(R u101 Z1985 101),(R (R Z7182 u10 10) u74 74),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z391 72),(R Z4652 u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u27 Z1397 27),Z6464,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),Z7634,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3551⟩,⟨⟨(R Z722 u74 74),(R Z5240 u112 112),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1552,(R (R Z6753 u10 10) u74 74),Z1552,Z1552⟩,(R u54 Z2558 54),Z3782⟩,⟨⟨(R u91 Z967 91),(R Z5648 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1788,Z6950,Z1788,Z1788⟩,(R u121 Z2941 121),Z4136⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4436,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1239 72),Z6148,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u57 Z2076 57),(R (R Z7239 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3321⟩,⟨⟨(R u27 Z518 27),Z4708,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1470,Z6540,Z1470,Z1470⟩,⟨Z2348,Z7736,Z2348,Z2348⟩,Z3615⟩,⟨⟨(R u80 Z759 80),(R Z5323 u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1591 91),Z6801,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2618 u52 52),Z3824⟩,⟨⟨(R u116 Z1025 116),(R (R Z5961 u10 10) u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7001,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z2978 121),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4264,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1109,Z6006,Z1109,Z1109⟩,⟨(R u101 Z1889 101),Z7084,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4528 u112 112),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1344,Z6248,Z1344,Z1344⟩,⟨(R Z2193 u44 44),Z7338,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3390⟩,⟨⟨(R u108 Z611 108),(R Z5005 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1512,Z6610,Z1512,Z1512⟩,Z2395,Z3670⟩,⟨⟨Z894,Z5371,Z894,Z894⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z6884 u10 10) u74 74),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4316,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1147 u118 118),Z6062,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1940 101),Z7132,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u54 Z3178 54)⟩,⟨⟨(R u72 Z334 72),(R Z4596 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1381 91),Z6371,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z7513,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3489⟩,⟨⟨Z681,(R Z5161 u56 56),Z681,Z681⟩,⟨Z1538,Z6732,Z1538,Z1538⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3749⟩,⟨⟨Z929,(R (R Z5490 u56 56) u112 112),Z929,Z929⟩,⟨(R Z1737 u38 38),(R (R Z6911 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u116 Z2904 116),Z4068⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1212,Z6114,Z1212,Z1212⟩,⟨(R u101 Z1997 101),(R (R Z7205 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u72 Z395 72),(R (R Z4660 u56 56) u112 112),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u27 Z1401 27),Z6495,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),Z7647,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3570⟩,⟨⟨(R Z745 u16 16),(R Z5261 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1559 27),(R (R Z6758 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2565 u52 52),Z3787⟩,⟨⟨(R u91 Z980 91),(R Z5703 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1808,Z6972,Z1808,Z1808⟩,Z2946,Z4148⟩⟩,⟨⟨⟨Z141,(R Z4460 u124 124),Z141,Z141⟩,⟨(R u72 Z1246 72),(R (R Z6186 u10 10) u74 74),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u121 Z2102 121),(R (R Z7248 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3339⟩,⟨⟨(R u91 Z548 91),(R Z4724 u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1482 85),Z6549,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),Z7770,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3620⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5338,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1598 91),Z6821,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2646 u119 119),Z3835⟩,⟨⟨(R u116 Z1030 116),Z5965,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1848,Z7011,Z1848,Z1848⟩,(R u121 Z2982 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4272,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u54 Z1113 54),Z6030,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 Z1894 101),Z7089,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u72 Z285 72),(R Z4544 u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1355,Z6262,Z1355,Z1355⟩,⟨(R u108 Z2203 108),Z7354,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3436⟩,⟨⟨Z640,Z5075,Z640,Z640⟩,⟨Z1518,Z6713,Z1518,Z1518⟩,Z2404,Z3692⟩,⟨⟨Z904,(R Z5415 u124 124),Z904,Z904⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6891,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4332,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u55 Z1158 55),Z6066,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7146,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,Z3194⟩,⟨⟨(R u72 Z383 72),(R Z4612 u124 124),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1387 91),Z6379,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z7525,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3508⟩,⟨⟨(R u80 Z701 80),(R Z5204 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1543,Z6738,Z1543,Z1543⟩,(R u57 Z2497 57),Z3758⟩,⟨⟨Z933,(R (R Z5503 u56 56) u124 124),Z933,Z933⟩,⟨Z1761,Z6922,Z1761,Z1761⟩,(R u57 Z2929 57),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4396 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6130,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7210 u10 10) u74 74),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u72 Z402 72),Z4676,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u91 Z1421 91),Z6512,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2332,Z7661,Z2332,Z2332⟩,Z3579⟩,⟨⟨(R Z749 u16 16),(R Z5292 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1570 27),Z6773,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2581 116),Z3811⟩,⟨⟨Z995,(R Z5751 u124 124),Z995,Z995⟩,⟨Z1815,Z6977,Z1815,Z1815⟩,(R u57 Z2950 57),Z4168⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4476,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6194 u10 10) u74 74),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2138 u44 44),(R (R Z7257 u10 10) u74 74),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3353⟩,⟨⟨(R u91 Z557 91),Z4921,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,Z6571,Z1496,Z1496⟩,(R Z2376 u112 112),Z3639⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5348 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1628 u64 64),Z6830,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u116 Z2680 116),Z3854⟩,⟨⟨(R u85 Z1070 85),Z5982,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1853 108),(R (R Z7041 u10 10) u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1123 85),Z6038,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1899 101),Z7110,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z298 u69 69),(R Z4561 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1363 27),Z6361,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),Z7372,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3443⟩,⟨⟨(R Z665 u69 69),(R Z5085 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1529,Z6719,Z1529,Z1529⟩,Z2427,Z3713⟩,⟨⟨Z910,(R Z5439 u56 56),Z910,Z910⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6896,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u55 Z2824 55),Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1176 85),Z6072,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1971 37),(R (R Z7177 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3203⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4636 u56 56),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u91 Z1393 91),Z6454,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2296 37),Z7534,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3545⟩,⟨⟨(R u80 Z711 80),(R Z5215 u112 112),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1547,Z6743,Z1547,Z1547⟩,Z2537,Z3764⟩,⟨⟨(R u27 Z941 27),(R Z5539 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1771,Z6927,Z1771,Z1771⟩,(R u121 Z2934 121),Z4127⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4416,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u72 Z1233 72),Z6137,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u72 Z2056 72),(R (R Z7230 u10 10) u74 74),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u65 Z447 65),Z4692,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1426 91),Z6536,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2339,Z7691,Z2339,Z2339⟩,Z3595⟩,⟨⟨(R u80 Z754 80),Z5313,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1584 91),Z6796,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2592 u118 118),Z3817⟩,⟨⟨(R Z1011 u52 52),(R (R (R Z5847 u56 56) u112 112) u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1822,Z6992,Z1822,Z1822⟩,(R u57 Z2954 57),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4492,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6199 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2148,(R (R Z7267 u10 10) u74 74),Z2148,Z2148⟩,Z3375⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4931,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨Z1503,Z6579,Z1503,Z1503⟩,(R Z2381 u112 112),Z3645⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z5352,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6842,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u116 Z2689 116),Z3861⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5990,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1857,(R (R Z7045 u10 10) u74 74),Z1857,Z1857⟩,(R u121 (R u91 Z3041 91) 121),(R Z4240 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4255,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1106,Z5998,Z1106,Z1106⟩,⟨(R u116 Z1863 116),Z7059,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4508,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1329,(R (R Z6210 u10 10) u74 74),Z1329,Z1329⟩,⟨(R Z2168 u74 74),Z7312,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3384⟩,⟨⟨(R u108 Z600 108),(R Z4959 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1509,Z6584,Z1509,Z1509⟩,Z2388,Z3663⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5362,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u128 Z1645 128),Z6857,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R u116 Z2697 116) u124 124),Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4304 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,Z6056,Z1133,Z1133⟩,⟨(R u101 Z1935 101),Z7128,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u54 Z3167 54)⟩,⟨⟨(R Z324 u8 8),(R Z4580 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1378 91),Z6367,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7506,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3467⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨Z1535,Z6725,Z1535,Z1535⟩,(R Z2433 u112 112),Z3724⟩,⟨⟨Z924,(R Z5460 u56 56),Z924,Z924⟩,⟨Z1726,(R (R Z6907 u10 10) u74 74),Z1726,Z1726⟩,(R (R u55 Z2831 55) u56 56),Z4060⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4363,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1202,Z6084,Z1202,Z1202⟩,⟨(R u101 Z1986 101),(R (R Z7183 u10 10) u74 74),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u72 Z392 72),(R Z4656 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1398 27),Z6476,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z7643,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3564⟩,⟨⟨Z724,(R Z5244 u124 124),Z724,Z724⟩,⟨Z1553,(R (R Z6754 u10 10) u74 74),Z1553,Z1553⟩,(R u54 Z2559 54),Z3783⟩,⟨⟨(R u91 Z970 91),(R Z5656 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1789,Z6951,Z1789,Z1789⟩,(R u121 Z2943 121),Z4140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4444 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1241 72),(R (R Z6170 u10 10) u74 74),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u121 Z2093 121),(R (R Z7240 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3322⟩,⟨⟨(R u27 Z522 27),(R (R Z4712 u56 56) u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1475 85),Z6545,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2350 u38 38),Z7742,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3616⟩,⟨⟨(R u80 Z760 80),Z5327,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1592 91),Z6818,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2623 116),Z3825⟩,⟨⟨Z1027,(R (R Z5962 u10 10) u74 74),Z1027,Z1027⟩,⟨(R (R Z1844 u44 44) u52 52),Z7003,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z2979 121),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4268,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u54 Z1110 54),Z6009,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 Z1890 101),Z7085,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4532,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1348,Z6250,Z1348,Z1348⟩,⟨(R u108 Z2197 108),Z7343,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3408⟩,⟨⟨Z618,(R Z5009 u124 124),Z618,Z618⟩,⟨Z1513,Z6612,Z1513,Z1513⟩,Z2398,Z3689⟩,⟨⟨Z896,Z5372,Z896,Z896⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6885,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u101 (R u85 Z2746 85) 101),Z3876⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1148,Z6063,Z1148,Z1148⟩,⟨Z1958,Z7137,Z1958,Z1958⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z352 u69 69),Z4600,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1383 91),Z6372,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z7516,Z2276,Z2276⟩,Z3491⟩,⟨⟨Z691,(R (R Z5174 u56 56) u112 112),Z691,Z691⟩,⟨Z1539,Z6734,Z1539,Z1539⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3750⟩,⟨⟨Z930,(R (R Z5491 u112 112) u124 124),Z930,Z930⟩,⟨Z1756,(R (R Z6912 u10 10) u74 74),Z1756,Z1756⟩,(R u57 Z2923 57),Z4076⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4376,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1223 u56 56),Z6124,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1999 101),(R (R Z7206 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z4664 u112 112) u124 124),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u27 Z1402 27),Z6498,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),Z7652,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3572⟩,⟨⟨(R Z746 u16 16),(R Z5265 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1560 27),(R (R Z6759 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2570 116),Z3789⟩,⟨⟨(R u91 Z982 91),(R (R Z5735 u112 112) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,Z6973,Z1812,Z1812⟩,(R u57 Z2947 57),Z4152⟩⟩,⟨⟨⟨Z151,Z4464,Z151,Z151⟩,⟨(R u72 Z1247 72),(R (R Z6187 u10 10) u74 74),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u121 Z2106 121),(R (R Z7249 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3341⟩,⟨⟨(R u91 Z550 91),(R Z4728 u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1487 85),Z6550,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2372,Z7771,Z2372,Z2372⟩,Z3632⟩,⟨⟨(R u80 Z806 80),Z5340,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,Z6823,Z1606,Z1606⟩,(R u116 Z2674 116),Z3839⟩,⟨⟨(R u116 Z1031 116),Z5966,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z1849 108),Z7022,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2998 u124 124),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4276,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u54 Z1114 54),Z6032,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u101 Z1895 101),Z7090,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u72 Z287 72),Z4548,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1356 u74 74),Z6270,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2205 108),Z7356,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3437⟩,⟨⟨Z643,Z5076,Z643,Z643⟩,⟨Z1519,(R (R Z6714 u10 10) u74 74),Z1519,Z1519⟩,Z2406,Z3694⟩,⟨⟨Z905,(R Z5416 u124 124),Z905,Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6892,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u55 Z1167 55),Z6067,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u37 Z1962 37),Z7158,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4616,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1388 91),Z6380,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2287 37),Z7526,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3510⟩,⟨⟨Z705,(R Z5205 u124 124),Z705,Z705⟩,⟨Z1544,Z6739,Z1544,Z1544⟩,(R u121 Z2516 121),Z3760⟩,⟨⟨Z934,(R Z5504 u56 56),Z934,Z934⟩,⟨Z1762,Z6923,Z1762,Z1762⟩,(R u121 Z2930 121),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4404,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6132,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7227 u10 10) u74 74),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u1 Z417 1),(R Z4680 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1422 91),Z6533,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2333,Z7662,Z2333,Z2333⟩,Z3589⟩,⟨⟨(R u80 Z751 80),(R (R Z5295 u112 112) u124 124),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1571 27),Z6774,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2582 116),Z3813⟩,⟨⟨Z1001,(R (R Z5770 u56 56) u112 112),Z1001,Z1001⟩,⟨Z1817,Z6982,Z1817,Z1817⟩,(R u57 Z2951 57),Z4172⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4480,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6196 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7259 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3359⟩,⟨⟨(R u91 Z558 91),Z4924,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z6572,Z1500,Z1500⟩,(R Z2377 u112 112),Z3641⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5349 u124 124),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6833,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u116 Z2683 116),Z3858⟩,⟨⟨(R u85 Z1079 85),Z5984,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u116 Z1854 116),(R (R Z7042 u10 10) u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 (R u27 Z3015 27) 57),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4296,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1126 85),Z6045,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1901 101),Z7112,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z300,(R Z4564 u112 112),Z300,Z300⟩,⟨(R u27 Z1365 27),Z6362,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),Z7501,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3449⟩,⟨⟨(R Z666 u69 69),Z5086,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1531,Z6720,Z1531,Z1531⟩,(R Z2429 u112 112),Z3715⟩,⟨⟨Z918,(R Z5440 u124 124),Z918,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6901 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R u55 (R Z2827 u53 53) 55) u56 56),(R Z3946 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4353 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1186 85),Z6077,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z7178 u10 10) u74 74),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4640 u124 124),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1394,Z6456,Z1394,Z1394⟩,⟨(R u101 Z2304 101),Z7540,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3546⟩,⟨⟨(R u80 Z712 80),(R Z5218 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1548,(R (R Z6748 u10 10) u74 74),Z1548,Z1548⟩,Z2541,Z3775⟩,⟨⟨(R u27 Z945 27),(R (R Z5569 u112 112) u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,Z6947,Z1773,Z1773⟩,(R u121 Z2935 121),Z4128⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1234,Z6138,Z1234,Z1234⟩,⟨(R Z2058 u112 112),(R (R Z7232 u10 10) u74 74),(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u65 Z450 65),(R Z4696 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),Z6537,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z7699,Z2341,Z2341⟩,Z3596⟩,⟨⟨(R u80 Z755 80),Z5314,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1585 91),Z6797,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2594,Z3818⟩,⟨⟨(R Z1014 u52 52),Z5954,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1825,Z6993,Z1825,Z1825⟩,(R u57 Z2955 57),Z4181⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4496,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6201 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),(R (R Z7278 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3376⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R Z4934 u124 124),(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨Z1504,Z6580,Z1504,Z1504⟩,Z2382,Z3652⟩,⟨⟨Z830,(R Z5356 u112 112),Z830,Z830⟩,⟨(R u80 Z1635 80),Z6843,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u116 Z2692 116),Z3862⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5993,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7047 u10 10) u74 74),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z4244 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4256,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,Z6000,Z1107,Z1107⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7062,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4516,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1330 u10 10),(R (R Z6214 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2170,Z7334,Z2170,Z2170⟩,Z3385⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4962 u56 56),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1510,Z6605,Z1510,Z1510⟩,Z2389,Z3666⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5366 u112 112),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u80 Z1646 80),Z6858,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R (R u116 Z2698 116) u124 124),Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z6058,Z1135,Z1135⟩,⟨(R u101 Z1936 101),Z7129,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u54 Z3175 54)⟩,⟨⟨(R u72 Z331 72),Z4584,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1379 91),Z6369,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7507,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3483⟩,⟨⟨Z679,(R Z5111 u56 56),Z679,Z679⟩,⟨Z1536,Z6726,Z1536,Z1536⟩,Z2434,Z3746⟩,⟨⟨Z926,(R Z5481 u112 112),Z926,Z926⟩,⟨(R Z1734 u38 38),(R (R Z6908 u10 10) u74 74),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u128 (R u116 Z2902 116) 128),Z4063⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4364,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1203,(R (R Z6102 u10 10) u74 74),Z1203,Z1203⟩,⟨(R u101 Z1988 101),(R (R Z7203 u10 10) u74 74),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4657 u56 56) u112 112),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u27 Z1399 27),Z6493,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z7644,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3566⟩,⟨⟨Z739,(R Z5251 u112 112),Z739,Z739⟩,⟨(R u27 Z1554 27),(R (R Z6755 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u54 Z2560 54),Z3784⟩,⟨⟨(R u91 Z971 91),(R Z5660 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1791,Z6953,Z1791,Z1791⟩,(R u121 Z2944 121),Z4144⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4448,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1243 72),(R (R Z6178 u10 10) u74 74),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u121 Z2096 121),(R (R Z7242 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3327⟩,⟨⟨(R u27 Z529 27),(R Z4716 u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1476,Z6546,Z1476,Z1476⟩,⟨(R Z2351 u38 38),Z7743,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3618⟩,⟨⟨Z765,Z5328,Z765,Z765⟩,⟨(R u91 Z1596 91),Z6819,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2624 116),Z3830⟩,⟨⟨(R u116 Z1028 116),(R (R Z5963 u10 10) u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u108 Z1846 108),Z7004,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2980 121),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4269,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u54 Z1111 54),Z6010,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1891 101),Z7086,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4536,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1351,Z6254,Z1351,Z1351⟩,⟨(R u108 Z2198 108),Z7344,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3433⟩,⟨⟨Z621,(R (R Z5039 u112 112) u124 124),Z621,Z621⟩,⟨Z1515,Z6653,Z1515,Z1515⟩,Z2401,Z3690⟩,⟨⟨Z898,(R (R Z5400 u112 112) u124 124),Z898,Z898⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6887,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u54 Z2771 54),Z3879⟩⟩,⟨⟨⟨Z35,Z4324,Z35,Z35⟩,⟨(R u55 Z1155 55),Z6064,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u37 Z1959 37),Z7139,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u72 Z380 72),Z4604,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1384 91),Z6377,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),Z7522,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3495⟩,⟨⟨(R u80 Z699 80),(R Z5188 u56 56),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1540,Z6736,Z1540,Z1540⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3754⟩,⟨⟨Z931,(R Z5493 u112 112),Z931,Z931⟩,⟨Z1759,Z6918,Z1759,Z1759⟩,(R u57 Z2924 57),Z4080⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4384,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6126,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2011,(R (R Z7207 u10 10) u74 74),Z2011,Z2011⟩,(R u128 Z3294 128)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4668 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1403 27),Z6499,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z7654,Z2329,Z2329⟩,Z3575⟩,⟨⟨(R Z747 u16 16),(R Z5270 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1565 27),Z6770,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2571 116),Z3791⟩,⟨⟨Z985,(R Z5737 u112 112),Z985,Z985⟩,⟨Z1813,Z6974,Z1813,Z1813⟩,(R u57 Z2948 57),Z4156⟩⟩,⟨⟨⟨Z161,Z4468,Z161,Z161⟩,⟨Z1249,(R (R Z6188 u10 10) u74 74),Z1249,Z1249⟩,⟨Z2112,(R (R Z7251 u10 10) u74 74),Z2112,Z2112⟩,Z3351⟩,⟨⟨(R u91 Z554 91),Z4732,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1488 85),Z6552,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2373,Z7782,Z2373,Z2373⟩,Z3633⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5341,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1608,Z6824,Z1608,Z1608⟩,(R u116 Z2676 116),Z3840⟩,⟨⟨(R u116 Z1035 116),Z5973,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1850 116),(R (R Z7037 u10 10) u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 (R u27 Z3003 27) 57),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4280,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u54 Z1115 54),(R (R Z6033 u10 10) u74 74),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1896 101),Z7108,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z290,Z4556,Z290,Z290⟩,⟨(R Z1357 u74 74),Z6354,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2222,Z7365,Z2222,Z2222⟩,Z3439⟩,⟨⟨Z647,Z5077,Z647,Z647⟩,⟨Z1527,Z6715,Z1527,Z1527⟩,Z2408,Z3696⟩,⟨⟨Z906,Z5417,Z906,Z906⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6893,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4344 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u55 Z1168 55),Z6068,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u37 Z1969 37),(R (R Z7174 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u72 Z385 72),(R Z4624 u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1390 91),Z6381,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),Z7531,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3512⟩,⟨⟨Z706,Z5206,Z706,Z706⟩,⟨Z1545,Z6740,Z1545,Z1545⟩,(R u121 Z2525 121),Z3762⟩,⟨⟨Z935,(R Z5505 u56 56),Z935,Z935⟩,⟨Z1763,Z6924,Z1763,Z1763⟩,(R u121 Z2931 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4408 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u72 Z1230 72),Z6134,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7228 u10 10) u74 74),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z429 u10 10),(R Z4684 u124 124),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1423 91),Z6534,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2335,Z7673,Z2335,Z2335⟩,Z3591⟩,⟨⟨(R u80 Z752 80),(R Z5300 u124 124),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1572 27),Z6794,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2583 116),Z3814⟩,⟨⟨Z1003,(R (R Z5771 u112 112) u124 124),Z1003,Z1003⟩,⟨Z1818,Z6983,Z1818,Z1818⟩,(R u57 Z2952 57),(R Z4175 u56 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4484,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6197 u10 10) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2144 108),(R (R Z7260 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3372⟩,⟨⟨Z560,Z4926,Z560,Z560⟩,⟨Z1501,Z6577,Z1501,Z1501⟩,(R Z2378 u112 112),Z3642⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5350,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6839,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u116 Z2685 116),Z3859⟩,⟨⟨(R u85 Z1083 85),Z5986,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 Z1855 108),(R (R Z7043 u10 10) u74 74),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4300 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1127 85),Z6046,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7113,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z3155⟩,⟨⟨Z317,Z4568,Z317,Z317⟩,⟨(R u27 Z1371 27),Z6364,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2264 108),Z7502,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3460⟩,⟨⟨(R Z668 u69 69),Z5089,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1532,Z6721,Z1532,Z1532⟩,(R Z2430 u112 112),Z3716⟩,⟨⟨Z920,Z5441,Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6903 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R u55 (R Z2828 u53 53) 55) u56 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4355 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1188 85),Z6078,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1973 37),(R (R Z7179 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3211⟩,⟨⟨(R u72 Z389 72),Z4644,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u27 Z1395 27),Z6458,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),Z7541,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3547⟩,⟨⟨(R u80 Z713 80),(R Z5219 u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1549,(R (R Z6750 u10 10) u74 74),Z1549,Z1549⟩,(R u54 Z2547 54),Z3776⟩,⟨⟨(R u27 Z954 27),Z5602,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1786,Z6948,Z1786,Z1786⟩,(R u121 Z2939 121),Z4131⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4428,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1235 72),Z6140,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u57 Z2067 57),(R (R Z7233 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R Z455 u74 74),(R Z4700 u124 124),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1446 u124 124),Z6538,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2342,Z7733,Z2342,Z2342⟩,Z3613⟩,⟨⟨(R u80 Z757 80),Z5315,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1586 91),Z6798,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u55 Z2606 55),Z3820⟩,⟨⟨Z1018,Z5958,Z1018,Z1018⟩,⟨Z1831,Z6995,Z1831,Z1831⟩,(R u57 Z2956 57),Z4183⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4500 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6202 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),Z7308,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3378⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4935,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1505,Z6581,Z1505,Z1505⟩,Z2383,Z3654⟩,⟨⟨(R Z852 u21 21),(R Z5359 u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u128 Z1636 128),Z6848,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R (R u116 Z2694 116) u124 124),Z3863⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5994,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z1859 108),(R (R Z7048 u10 10) u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z3076 u44 44) u52 52),Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27184 ok27184)
