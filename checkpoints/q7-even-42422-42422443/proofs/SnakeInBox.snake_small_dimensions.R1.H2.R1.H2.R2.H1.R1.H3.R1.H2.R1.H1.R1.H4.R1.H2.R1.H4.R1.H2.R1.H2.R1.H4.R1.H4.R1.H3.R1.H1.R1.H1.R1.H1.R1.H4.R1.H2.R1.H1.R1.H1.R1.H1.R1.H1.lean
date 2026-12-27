import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17180917768) (lf 57349) (lf 57349)) (lf 1369129474381430824) (lf 15504023779) (lf 3309861)) (node (node (lf 13892837519) (lf 693635711844433940) (lf 13892837519) (lf 13892837519)) (lf 68723570860061) (lf 132507192090799) (lf 3359091)) (node (node (lf 8043618172539877081226) (lf 127554355527716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 7047094281) (lf 2023655) (lf 1080962874132037660)) (node (node (lf 1017911383462019235) (lf 999920069864292432) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1108003719927611542) (lf 70927023808577) (lf 135800424103968))) (node (node (node (lf 1335431) (lf 90169349013516) (lf 1335431) (lf 1335431)) (lf 103915996881045) (lf 1099005867797004452) (lf 3424565)) (node (node (lf 29138736029715) (lf 1062930883168305172) (lf 29138736029715) (lf 29138736029715)) (lf 4228341807) (lf 62129856913457) (lf 3309953)) (node (node (lf 51131384602653) (lf 1062958370958917674) (lf 51131384602653) (lf 51131384602653)) (lf 1925315) (lf 17114816747) (lf 8855247895680004816936)) (node (lf 8412526040113757855876) (lf 16846151899) (lf 141303419248833) (lf 129750358917200))) (node (node (node (lf 1006706695) (lf 1062926485121794060) (lf 1006706695) (lf 1006706695)) (lf 1368215) (lf 7315742763) (lf 3260747)) (node (node (lf 2080563219) (lf 999883785980477466) (lf 2080563219) (lf 2080563219)) (lf 35738222010417) (lf 140753663541484) (lf 954857689203769368)) (node (node (lf 88521357582479) (lf 1044957166320730160) (lf 88521357582479) (lf 88521357582479)) (lf 6375989263) (lf 141304224719085) (lf 1080966176693944378)) (node (lf 128105521160357) (lf 1008927827197329612) (lf 3244301) (lf 846761396367736840))) (node (node (node (lf 1269899) (lf 999877188910448654) (lf 1269899) (lf 1269899)) (lf 16711622809) (lf 139104127590573) (lf 3514795)) (node (node (lf 87971199107220) (lf 130852622024736) (lf 87971199107220) (lf 87971199107220)) (lf 1859779) (lf 7852433461) (lf 810740295393411100)) (node (node (lf 10625612834976808796184) (lf 15570108496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1744981) (lf 115457138711704186634616894) (lf 1144046261780856944)) (node (lf 129754989961356) (lf 9371954918371161194702) (lf 3277083) (lf 5369053192)))) (node (node (node (node (lf 155655) (lf 122052099571720) (lf 155655) (lf 155655)) (lf 434227) (lf 59930162520101) (lf 3244331)) (node (node (lf 10738581644) (lf 9932455956) (lf 10738581644) (lf 10738581644)) (lf 11658900736126696767540) (lf 140203773485231) (lf 3375481)) (node (node (lf 51129505521691) (lf 1062939679261327396) (lf 51129505521691) (lf 51129505521691)) (lf 647179) (lf 141303956283577) (lf 1035933474257109020)) (node (node (lf 10773348927599102173218) (lf 1153042459476590672) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 696345) (lf 70926621089857) (lf 655411))) (node (node (node (lf 1597603) (lf 9395634188) (lf 1597603) (lf 1597603)) (lf 9002839869819446395028) (lf 108203214755541699262988326) (lf 3473719)) (node (node (lf 83418980840616371656237074) (lf 720660608143589402) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 12953575611) (lf 62129722695761) (lf 131952938975299)) (node (node (lf 51131384569869) (lf 1153049056546455594) (lf 51131384569869) (lf 51131384569869)) (lf 14832738445) (lf 16846119099) (lf 8855301938875533361192)) (node (lf 11342766215) (lf 9224371956933029675162) (lf 9482770504547611443392) (lf 9395339272))) (node (node (node (lf 10134610055) (lf 693632413309550606) (lf 10134610055) (lf 10134610055)) (lf 3825639465) (lf 16846266603) (lf 3211601)) (node (node (lf 14429659287) (lf 9445777885523826507802) (lf 14429659287) (lf 14429659287)) (lf 70922862469153) (lf 111830139851395718072385586) (lf 8855301930079440338968)) (node (node (lf 122608365609119) (lf 120958896275516) (lf 122608365609119) (lf 122608365609119)) (lf 13893165199) (lf 141304224653501) (lf 136354475638904)) (node (lf 127555698237604) (lf 1135030266232471756) (lf 3162383) (lf 10737680392))) (node (node (node (lf 147336437276682) (lf 122055320911886) (lf 147336437276682) (lf 147336437276682)) (lf 94905178124558541550665754) (lf 8855504637150434525356) (lf 3457383)) (node (node (lf 1269787) (lf 990879885126402080) (lf 1269787) (lf 1269787)) (lf 127008023044231) (lf 16712114357) (lf 123156576927772)) (node (node (lf 10805829785) (lf 127558113624156) (lf 10805829785) (lf 10805829785)) (lf 121510330785941) (lf 141304358887647) (lf 108863664209928)) (node (lf 26941189349391) (lf 9371954918370892693662) (lf 3440927) (lf 5369102344)))) (node (node (node (node (lf 548883) (lf 140746078945288) (lf 548883) (lf 548883)) (lf 1466531) (lf 128108474425509) (lf 3440943)) (node (node (lf 1812111379) (lf 8560136008302017871892) (lf 1812111379) (lf 1812111379)) (lf 139100905971885) (lf 9372026984762366017710) (lf 3375485)) (node (node (lf 33537051025421) (lf 122052099309610) (lf 33537051025421) (lf 33537051025421)) (lf 12175328519692063621130) (lf 1121531563521933496) (lf 1080989262411497500)) (node (node (lf 95119098552453) (lf 1153043558988234832) (lf 95119098552453) (lf 95119098552453)) (lf 6376087635) (lf 141304359002353) (lf 14765416540))) (node (node (node (lf 2483101701) (lf 122055186694156) (lf 2483101701) (lf 2483101701)) (lf 1515687) (lf 131407143526599) (lf 3277117)) (node (node (lf 117110136316053) (lf 108861986488346) (lf 117110136316053) (lf 117110136316053)) (lf 12819325087) (lf 70926084153425) (lf 94568200765464)) (node (node (lf 52229017165839) (lf 14898937904) (lf 52229017165839) (lf 52229017165839)) (lf 5436465223) (lf 70926889492573) (lf 8855464068462118993960)) (node (lf 8486285992611741450374) (lf 1567303803656110108) (lf 3383707) (lf 78068144259080))) (node (node (node (lf 13356032135) (lf 6936714440123032567822) (lf 13356032135) (lf 13356032135)) (lf 12953526453) (lf 68727060930661) (lf 3195229)) (node (node (lf 1253401) (lf 10737811488) (lf 1253401) (lf 1253401)) (lf 141300197728441) (lf 2056419) (lf 9150539907251877609496)) (node (node (lf 122606218043535) (lf 8707755018878469062716) (lf 122606218043535) (lf 122606218043535)) (lf 7583965263) (lf 139104127525053) (lf 9298239972726016966702)) (node (lf 10994736881380117200906) (lf 12913148743045081579550) (lf 3293455) (lf 846766893925957640))) (node (node (node (lf 918828891447050372) (lf 990869989521752078) (lf 918828891447050372) (lf 918828891447050372)) (lf 1126004373065261234) (lf 1957999) (lf 3260781)) (node (node (lf 85232590831888008332066826) (lf 1153009474127659040) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8486466157489704943750) (lf 16443547861) (lf 102266124582940)) (node (node (lf 1008911880453079192) (lf 140753058660456) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 134154714497172) (lf 140203773386943) (lf 98415686582284)) (node (lf 91277957943849737030778894) (lf 141302345490593) (lf 3244321) (lf 1044938474622779400)))) (node (node (node (node (lf 1204357) (lf 639588118269378572) (lf 1204357) (lf 1204357)) (lf 93091568025198314593337380) (lf 134705812644005) (lf 3260721)) (node (node (lf 14161191059) (lf 130851816718356) (lf 14161191059) (lf 14161191059)) (lf 1135011022429913260) (lf 9372022478413690945710) (lf 3408255)) (node (node (lf 33537319477269) (lf 15570108458) (lf 33537319477269) (lf 33537319477269)) (lf 1925325) (lf 17114833147) (lf 123156846411816)) (node (node (lf 8412526040113757855906) (lf 9445777921807710224476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832853203) (lf 141304358904033) (lf 122053777408080))) (node (node (node (lf 10000375941) (lf 891789697402585100) (lf 10000375941) (lf 10000375941)) (lf 1466519) (lf 57731273498665) (lf 3162439)) (node (node (lf 954862087049461892) (lf 140747824168986) (lf 954862087049461892) (lf 954862087049461892)) (lf 17114325151) (lf 132507192107241) (lf 1080947480969052184)) (node (node (lf 88521357615255) (lf 122052099571760) (lf 88521357615255) (lf 88521357615255)) (lf 6375989319) (lf 114852675792889672658288700) (lf 864790096044884020)) (node (lf 57727649128485) (lf 123709890978005) (lf 3260681) (lf 1044913185854963720))) (node (node (node (lf 221195) (lf 78070694625294) (lf 221195) (lf 221195)) (lf 12953526441) (lf 1639378441600868452) (lf 3342685)) (node (node (lf 2214797333) (lf 10738073632) (lf 2214797333) (lf 2214797333)) (lf 1153027620231151776) (lf 9224480056518695862450) (lf 94568603435036)) (node (node (lf 8191210140077751713934) (lf 130855172161606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14698586323) (lf 9335178535360133824700) (lf 1117015865776078912)) (node (lf 130304812884109) (lf 123710025162911) (lf 3277077) (lf 990882084149297160))) (node (node (node (lf 9961593105863866925062) (lf 1071934784022380558) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 35738222026805) (lf 110621361578709332567638062) (lf 3285391)) (node (node (lf 837756402512576650) (lf 90165322580004) (lf 837756402512576650) (lf 837756402512576650)) (lf 581641) (lf 1040503) (lf 131952938975260)) (node (node (lf 6644129827) (lf 1153030364848586822) (lf 6644129827) (lf 6644129827)) (lf 122609976631495) (lf 9445881518900173848766) (lf 12013748250)) (node (lf 130854635823270) (lf 1153045214564941984) (lf 3178789) (lf 14898937864))))) (node (node (node (node (node (lf 155653) (lf 108857020432392) (lf 155653) (lf 155653)) (lf 1369155862660497448) (lf 15772442787) (lf 3326245)) (node (node (lf 7600842271574514024582) (lf 7305631310497920057364) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 35738221977629) (lf 132507192058031) (lf 3391859)) (node (node (lf 18143888236565) (lf 130852890460196) (lf 18143888236565) (lf 18143888236565)) (lf 860169) (lf 2023639) (lf 864793387331960860)) (node (node (lf 1351717) (lf 1044956066809086032) (lf 1351717) (lf 1351717)) (lf 1108007568553853078) (lf 70926889590897) (lf 12013830180))) (node (node (node (lf 1597575) (lf 738667310071709708) (lf 1597575) (lf 1597575)) (lf 6936804533563976614036) (lf 1099008067021611172) (lf 3359031)) (node (node (lf 46732801155093) (lf 1071938082557263892) (lf 46732801155093) (lf 46732801155093)) (lf 4228341791) (lf 70926084202577) (lf 92363473354780)) (node (node (lf 33537050976269) (lf 120952453726250) (lf 33537050976269) (lf 33537050976269)) (lf 1925339) (lf 17114816731) (lf 1008908582387138600)) (node (lf 3154452519) (lf 14967070875) (lf 9482770506747171700960) (lf 135805524607056))) (node (node (node (lf 4764803079) (lf 1071933684510752780) (lf 4764803079) (lf 4764803079)) (lf 2023591) (lf 7449960491) (lf 3293515)) (node (node (lf 10268893331) (lf 1062934181703188506) (lf 10268893331) (lf 10268893331)) (lf 35738221944865) (lf 140753663541480) (lf 123156846280728)) (node (node (lf 122606352326807) (lf 1071978764487606320) (lf 122606352326807) (lf 122606352326807)) (lf 7449731087) (lf 141304224719069) (lf 123159530799188)) (node (lf 101166412513444) (lf 1135030266232520916) (lf 3260685) (lf 10334978056))) (node (node (node (lf 1155085) (lf 103363622961166) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 130307497500845) (lf 3375461)) (node (node (lf 101165338640532) (lf 140748226822176) (lf 101165338640532) (lf 101165338640532)) (lf 1630279) (lf 16980582645) (lf 837761893560287260)) (node (node (lf 1297071879269629980) (lf 15838576720) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 6241820755) (lf 115457138711701987074490430) (lf 1135043460572610680)) (node (lf 1062952877763625100) (lf 8265145767599913156766) (lf 3293467) (lf 127550328487944)))) (node (node (node (node (lf 286727) (lf 127550328799240) (lf 286727) (lf 286727)) (lf 483379) (lf 59930430971941) (lf 3260715)) (node (node (lf 1310862) (lf 81369229508628) (lf 1310862) (lf 1310862)) (lf 11658900736126696767516) (lf 140203773452463) (lf 3449251)) (node (node (lf 15944730714125) (lf 1071946878650286116) (lf 15944730714125) (lf 15944730714125)) (lf 745539) (lf 136905641238713) (lf 1080969471201902620)) (node (node (lf 10773348921001831055364) (lf 1044957166320730192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8120868889) (lf 14167680482238421401664) (lf 1466448))) (node (node (node (lf 7158066364012550996100) (lf 108861046964236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 93696104730989123072213014) (lf 131407277777123) (lf 3359035)) (node (node (lf 83418980840616371454885892) (lf 738675006653104154) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953575599) (lf 62129722695729) (lf 131956428636171)) (node (node (lf 85837127663781805736280076) (lf 12616958000) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 15906480269) (lf 2072701) (lf 8855392010868080934952)) (node (lf 15503532199) (lf 1810525) (lf 9482761497348356702400) (lf 76971182751752))) (node (node (node (lf 11208351879) (lf 6936696425724523053070) (lf 11208351879) (lf 11208351879)) (lf 4362543145) (lf 16040943843) (lf 3293521)) (node (node (lf 14429642899) (lf 90170691190816) (lf 14429642899) (lf 14429642899)) (lf 96718788228421268288241696) (lf 2056437) (lf 9298023787849274884120)) (node (node (lf 87421577519247) (lf 122058407919676) (lf 87421577519247) (lf 87421577519247)) (lf 16040845519) (lf 141304224522429) (lf 1144046258291196016)) (node (lf 10994520702000933650442) (lf 1826911) (lf 3211535) (lf 87966299193352))) (node (node (node (lf 1206980094170578948) (lf 127552879132686) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 105016045559963) (lf 9298240007368015970476) (lf 3178861)) (node (node (lf 32437673631771) (lf 999887084515360800) (lf 32437673631771) (lf 32437673631771)) (lf 1035945575865442498) (lf 16980549861) (lf 1080956277062172700)) (node (node (lf 12953329823) (lf 130856648556636) (lf 12953329823) (lf 12953329823)) (lf 134705007206549) (lf 141304358887615) (lf 12013142024)) (node (lf 61026184060971) (lf 9371950412022486253726) (lf 3490079) (lf 122052099309576)))) (node (node (node (node (lf 548899) (lf 1044957166320730120) (lf 548899) (lf 548899)) (lf 1466515) (lf 130307497681061) (lf 3178801)) (node (node (lf 1812127763) (lf 9932767252) (lf 1812127763) (lf 1812127763)) (lf 864795044787683500) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 51129237069837) (lf 13288128554) (lf 51129237069837) (lf 51129237069837)) (lf 1695949) (lf 8523849851) (lf 1144046255204073500)) (node (node (lf 125905692598437) (lf 1062977062656868432) (lf 125905692598437) (lf 125905692598437)) (lf 8255168603) (lf 141304359002337) (lf 16577839214))) (node (node (node (lf 1409392645) (lf 127552744914956) (lf 1409392645) (lf 1409392645)) (lf 1515671) (lf 131407143297191) (lf 3309885)) (node (node (lf 810731505810817156) (lf 10335420442) (lf 810731505810817156) (lf 810731505810817156)) (lf 17114325179) (lf 70926084153393) (lf 837753097467166744)) (node (node (lf 52228882915351) (lf 15570108464) (lf 52228882915351) (lf 52228882915351)) (lf 6376005711) (lf 70926889492541) (lf 9298239969427482083368)) (node (lf 1384489) (lf 1567320846287716380) (lf 3178761) (lf 846754799297871880))) (node (node (node (lf 9740061028098481635332) (lf 90169483231246) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12416622761) (lf 1639371844329750628) (lf 3244381)) (node (node (lf 1677910037) (lf 103364830920736) (lf 1677910037) (lf 1677910037)) (lf 141300197728417) (lf 2056403) (lf 9298113859841822457880)) (node (node (lf 122608365592719) (lf 8560280145480326545468) (lf 122608365592719) (lf 122608365592719)) (lf 184725470322766) (lf 9445872513900345131196) (lf 8855301948771138011194)) (node (lf 103915460010125) (lf 12913288357382577569822) (lf 3178773) (lf 11006148616))) (node (node (node (lf 1171471) (lf 999877188910710798) (lf 1171471) (lf 1171471)) (lf 1126003273486450842) (lf 110621361578709332567834702) (lf 3309933)) (node (node (lf 85232590957989897477251082) (lf 11006197796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 663623) (lf 16443547829) (lf 105564659515420)) (node (node (lf 1335331) (lf 990900775847329862) (lf 1335331) (lf 1335331)) (lf 134155184283796) (lf 9445881521099734106334) (lf 98415820800014)) (node (lf 131403384938639) (lf 141302345474209) (lf 3277089) (lf 13288128520)))) (node (node (node (node (lf 1335429) (lf 666609716033650700) (lf 1335429) (lf 1335429)) (lf 93091568007182266614972436) (lf 134706081079461) (lf 3309873)) (node (node (lf 10403111059) (lf 8707754996888236507156) (lf 10403111059) (lf 10403111059)) (lf 1135012671898681516) (lf 1974385) (lf 3441023)) (node (node (lf 51129505521685) (lf 15972810794) (lf 51129505521685) (lf 51129505521685)) (lf 1679499) (lf 16980599019) (lf 1080958479844114472)) (node (lf 8412490009117514285188) (lf 16846135515) (lf 141304358904001) (lf 135804584968272))) (node (node (node (lf 11074117765) (lf 990868890010124300) (lf 11074117765) (lf 11074117765)) (lf 1564839) (lf 9150666052579048063144) (lf 3162443)) (node (node (lf 954862087250813060) (lf 891797393983979546) (lf 954862087250813060) (lf 954862087250813060)) (lf 9371810785588751483038) (lf 141303419363565) (lf 1143997876691763224)) (node (node (lf 88521357615247) (lf 127550328799280) (lf 88521357615247) (lf 88521357615247)) (lf 7449731143) (lf 141304224768237) (lf 1080962878159061044)) (node (lf 57727112224777) (lf 139103322218715) (lf 3293449) (lf 9932275720))) (node (node (node (lf 352267) (lf 990869989521440782) (lf 352267) (lf 352267)) (lf 12953526425) (lf 139104396091627) (lf 3162463)) (node (node (lf 1677893641) (lf 120957017227296) (lf 1677893641) (lf 1677893641)) (lf 1153027620096901280) (lf 8389599349) (lf 783713199668314140)) (node (node (lf 1318945) (lf 140750776959046) (lf 1318945) (lf 1318945)) (lf 14295916691) (lf 9445872510601273245884) (lf 1135030264285593664)) (node (lf 103365704188044) (lf 123710025097375) (lf 3326229) (lf 1153011673150554120))) (node (node (node (lf 9961593105864873598986) (lf 1152999578523009038) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 35738222026781) (lf 110621361578709332299202606) (lf 3309935)) (node (node (lf 981871590588432522) (lf 999889283538354212) (lf 981871590588432522) (lf 981871590588432522)) (lf 7047012361) (lf 974951) (lf 138550008840220)) (node (node (lf 11208532131) (lf 8707863110767084290118) (lf 11208532131) (lf 11208532131)) (lf 118211661586583) (lf 9408965512754617893054) (lf 84670381948954)) (node (lf 130853629116558) (lf 140752589668512) (lf 3195173) (lf 15570108424))))) (node (node (node (node (node (lf 286725) (lf 1062958370958917640) (lf 286725) (lf 286725)) (lf 1369155863667154990) (lf 8634112179769926238370) (lf 3162411)) (node (node (lf 10805698701) (lf 720657309608706068) (lf 10805698701) (lf 10805698701)) (lf 68723839311925) (lf 140203907735759) (lf 3424627)) (node (node (lf 18143888236557) (lf 140748495257636) (lf 18143888236557) (lf 18143888236557)) (lf 745551) (lf 113643749955258445950943288) (lf 1080966172666970140)) (node (node (lf 55528894308389) (lf 1062970465587003472) (lf 55528894308389) (lf 55528894308389)) (lf 712729) (lf 70926889590849) (lf 1466416))) (node (node (node (lf 1335443) (lf 9395585036) (lf 1335443) (lf 1335443)) (lf 9002857885867424759972) (lf 1892455) (lf 3408183)) (node (node (lf 83417800140907063963435012) (lf 1153002877057892372) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8523341883) (lf 70926084202545) (lf 107215269134364)) (node (node (lf 51129237020685) (lf 122052099571754) (lf 51129237020685) (lf 51129237020685)) (lf 8634058124478226382986) (lf 17114816699) (lf 8855274917277769089064)) (node (lf 6912548903) (lf 14698569883) (lf 9482770506747171700928) (lf 130849266335795))) (node (node (node (lf 1543626759) (lf 1152998479011381260) (lf 1543626759) (lf 1543626759)) (lf 9076653869361316282518) (lf 16040960235) (lf 3342667)) (node (node (lf 10671562903) (lf 1071941381092147226) (lf 10671562903) (lf 10671562903)) (lf 70922862567473) (lf 140753663525096) (lf 7822284261949826400280)) (node (node (lf 105014166282383) (lf 108864268189756) (lf 105014166282383) (lf 105014166282383)) (lf 14966972615) (lf 141304224719037) (lf 123159665016918)) (node (lf 127554691580068) (lf 1135030266232520908) (lf 3293453) (lf 84667764260872))) (node (node (node (lf 1206980094170578948) (lf 108861181181966) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 33539064422427) (lf 9298240007368016167116) (lf 3391845)) (node (node (lf 101165808427158) (lf 891800692518862880) (lf 101165808427158) (lf 101165808427158)) (lf 56630687948871) (lf 16712114405) (lf 864783491727163420)) (node (node (lf 1297071879269629976) (lf 15972810832) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 7852499029) (lf 141304358985967) (lf 1466376)) (node (lf 1433647) (lf 9371954918371161194654) (lf 3326235) (lf 129749620178952)))) (node (node (node (node (lf 548871) (lf 129749620490248) (lf 548871) (lf 548871)) (lf 1482931) (lf 13134604255219359170596) (lf 3309867)) (node (node (lf 1310860) (lf 9932505108) (lf 1310860) (lf 1310860)) (lf 11658900736126696718364) (lf 140203773255855) (lf 3187075)) (node (node (lf 33537051025429) (lf 393258) (lf 33537051025429) (lf 33537051025429)) (lf 876611) (lf 141303956185273) (lf 1135012667535654940)) (node (node (lf 10773348927599102173188) (lf 1062971565098647632) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 6376104027) (lf 14167680481138641338432) (lf 974928))) (node (node (node (lf 872488965) (lf 9395896332) (lf 872488965) (lf 872488965)) (lf 1515699) (lf 131407277777095) (lf 3506491)) (node (node (lf 83418980840616371656237060) (lf 10335158298) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 17114341567) (lf 70926084186161) (lf 131956428636227)) (node (node (lf 1302559) (lf 13288128560) (lf 1302559) (lf 1302559)) (lf 129757137707148) (lf 70926889607277) (lf 1080987067146436648)) (node (lf 11745419399) (lf 68725718556701) (lf 3227907) (lf 1062926485121237000))) (node (node (node (lf 13355835527) (lf 720654011073822734) (lf 13355835527) (lf 13355835527)) (lf 8120705081) (lf 16846282987) (lf 3342673)) (node (node (lf 14429708439) (lf 10737762336) (lf 14429708439) (lf 14429708439)) (lf 106115691421857) (lf 2007267) (lf 1008922874964770840)) (node (node (lf 105014032031887) (lf 127555966140476) (lf 105014032031887) (lf 105014032031887)) (lf 14966972559) (lf 139104664527069) (lf 8855274920576303972398)) (node (lf 10994736874783047434250) (lf 69825364451359) (lf 3244303) (lf 90162772344840))) (node (node (node (lf 11610988677) (lf 130851414065166) (lf 11610988677) (lf 11610988677)) (lf 138001394393243) (lf 9298226494919463764140) (lf 3195245)) (node (node (lf 50031738724379) (lf 1062937480238071840) (lf 50031738724379) (lf 50031738724379)) (lf 963883583311200390) (lf 16980549845) (lf 1144006672784883740)) (node (node (lf 15100813471) (lf 127558247841886) (lf 15100813471) (lf 15100813471)) (lf 134155184283858) (lf 141304358756543) (lf 7986610184)) (node (lf 61026184060943) (lf 141302345490653) (lf 3178785) (lf 12616957960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1062977062656868360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1482805) (lf 134706081112293) (lf 3211569)) (node (node (lf 10134659219) (lf 120956211920916) (lf 10134659219) (lf 10134659219)) (lf 1135012671898730676) (lf 9372026984762365821102) (lf 3359103)) (node (node (lf 51131384569883) (lf 655402) (lf 51131384569883) (lf 51131384569883)) (lf 1679555) (lf 8389615675) (lf 6862945487022662680606)) (node (node (lf 125906229502117) (lf 1071986461069115472) (lf 125906229502117) (lf 125906229502117)) (lf 6376087579) (lf 141304359002305) (lf 122052099571763))) (node (node (node (lf 2483134469) (lf 130851279847436) (lf 2483134469) (lf 2483134469)) (lf 1564851) (lf 9076870068535266394278) (lf 3350935)) (node (node (lf 954846693886673028) (lf 120956614574106) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819226783) (lf 62129454063665) (lf 963853888912588824)) (node (node (lf 52228882915343) (lf 15972810800) (lf 52228882915343) (lf 52228882915343)) (lf 7449747535) (lf 70926889361469) (lf 123156980662318)) (node (lf 26940786663433) (lf 12839492372788973043740) (lf 3211529) (lf 9529573384))) (node (node (node (lf 106507) (lf 846754799298101262) (lf 106507) (lf 106507)) (lf 12416622745) (lf 1639378441600868458) (lf 3277149)) (node (node (lf 18143619768329) (lf 8560136014899087638560) (lf 18143619768329) (lf 18143619768329)) (lf 141300197695649) (lf 2056371) (lf 9371900836136794882072)) (node (node (lf 8191210140627843104918) (lf 13288210502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1728595) (lf 9445872513900345000124) (lf 9298023806540972556346)) (node (lf 130304812884133) (lf 12913288357382309134366) (lf 3195157) (lf 891802890870751240))) (node (node (node (lf 9961448981879698046982) (lf 1044913185855504398) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1126004372998078618) (lf 110621361578709332567834670) (lf 3342701)) (node (node (lf 85232590957988797898440714) (lf 90165322530852) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 7047094343) (lf 16443416757) (lf 116559775957020)) (node (node (lf 2885984291) (lf 1062958370958999622) (lf 2885984291) (lf 2885984291)) (lf 1761367) (lf 9445881521099734106302) (lf 135799216144398)) (node (lf 131404458745999) (lf 140752589668572) (lf 3293473) (lf 655368)))) (node (node (node (node (lf 1138823) (lf 693631313797922828) (lf 1138823) (lf 1138823)) (lf 103916265447573) (lf 1099008067021611234) (lf 3326257)) (node (node (lf 14161240211) (lf 990873288056635412) (lf 14161240211) (lf 14161240211)) (lf 4362592315) (lf 62129856946257) (lf 3506559)) (node (node (lf 33537319477261) (lf 17180917802) (lf 33537319477261) (lf 33537319477261)) (lf 1794255) (lf 16980599003) (lf 6862972514117985091624)) (node (lf 8412526037914533249156) (lf 14832853147) (lf 141304224686305) (lf 129749620490291))) (node (node (node (lf 11074183301) (lf 999876089399083020) (lf 11074183301) (lf 11074183301)) (lf 1564823) (lf 1925227) (lf 3195211)) (node (node (lf 1237015) (lf 8707755000186771390490) (lf 1237015) (lf 1237015)) (lf 1581121) (lf 141303419363561) (lf 1008893188150378520)) (node (node (lf 105014166282395) (lf 130849266335792) (lf 105014166282395) (lf 105014166282395)) (lf 5302181903) (lf 141304224768221) (lf 864793394579767354)) (node (lf 57727649128457) (lf 139103053766869) (lf 3178765) (lf 81369229328392))) (node (node (node (lf 1155211) (lf 9529851918) (lf 1155211) (lf 1155211)) (lf 16711688377) (lf 139104127639725) (lf 3277151)) (node (node (lf 2214797321) (lf 122056528871456) (lf 2214797321) (lf 2214797321)) (lf 581699) (lf 8389566565) (lf 1134993975837704220)) (node (node (lf 10625612834976808796184) (lf 14764703824) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 14698602707) (lf 2089087) (lf 1117024664016584816)) (node (lf 129754989961380) (lf 140202699612375) (lf 3162395) (lf 103358119886856))) (node (node (node (lf 10671480967) (lf 8781650056275731136526) (lf 10671480967) (lf 10671480967)) (lf 68723839311931) (lf 132507192090855) (lf 3342703)) (node (node (lf 981886983952621706) (lf 11006509092) (lf 981886983952621706) (lf 981886983952621706)) (lf 860241) (lf 2040055) (lf 139649520484380)) (node (node (lf 15235063971) (lf 8781713137456840015942) (lf 15235063971) (lf 15235063971)) (lf 122609976533143) (lf 2105473) (lf 12013797408)) (node (lf 130854635823246) (lf 1859683) (lf 3227941) (lf 15838576648))))) (node (node (node (node (node (lf 548869) (lf 120952453726216) (lf 548869) (lf 548869)) (lf 1369155863667154984) (lf 1876069) (lf 3195179)) (node (node (lf 1163404) (lf 738671708118220820) (lf 1163404) (lf 1163404)) (lf 68723839311901) (lf 140203907735727) (lf 3252619)) (node (node (lf 33537319477275) (lf 999889283538616356) (lf 33537319477275) (lf 33537319477275)) (lf 876623) (lf 141303956283625) (lf 963875879145439260)) (node (node (lf 10773132748219717271556) (lf 1071977664975962192) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 8120885273) (lf 70926889525313) (lf 13289021510))) (node (node (node (lf 1597587) (lf 76971182997516) (lf 1597587) (lf 1597587)) (lf 9002857885867424759956) (lf 108203214782563847118798886) (lf 3424567)) (node (node (lf 83418980732527781374738436) (lf 87971265249306) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8523341855) (lf 62129856716849) (lf 131948912074780)) (node (node (lf 51131384569877) (lf 129749620490282) (lf 51131384569877) (lf 51131384569877)) (lf 15906611405) (lf 16846250171) (lf 1008911880922071080)) (node (lf 11342766243) (lf 16846119067) (lf 9482770506746634698944) (lf 130849870561360))) (node (node (node (lf 4764852231) (lf 666610815545278478) (lf 4764852231) (lf 4764852231)) (lf 4362543157) (lf 15906726115) (lf 3178833)) (node (node (lf 10268893319) (lf 1153006175592775706) (lf 10268893319) (lf 10268893319)) (lf 70922862567457) (lf 974965) (lf 8412580072309605793816)) (node (node (lf 122606352326799) (lf 12617121852) (lf 122606352326799) (lf 122606352326799)) (lf 16040714439) (lf 141304224653533) (lf 131956429127792)) (node (lf 127555698237606) (lf 1135028616763703500) (lf 3326221) (lf 1044919782924828680))) (node (node (node (lf 147335430619140) (lf 9530114062) (lf 147335430619140) (lf 147335430619140)) (lf 67623924883483) (lf 9298240007368016167084) (lf 3408231)) (node (node (lf 101165808427156) (lf 8707755003485306273824) (lf 101165808427156) (lf 101165808427156)) (lf 98531217821735768159698950) (lf 16712114389) (lf 954855485616750620)) (node (node (lf 1297071879269613592) (lf 17180917840) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 6241820693) (lf 141304358985951) (lf 2023432)) (node (lf 26941189349415) (lf 9371954918371161129118) (lf 3490077) (lf 393224)))) (node (node (node (node (lf 286739) (lf 130849266335752) (lf 286739) (lf 286739)) (lf 1532083) (lf 130307766132963) (lf 3326251)) (node (node (lf 1204243) (lf 1044916484390125588) (lf 1204243) (lf 1204243)) (lf 139100906021037) (lf 9372026984762366017742) (lf 3219847)) (node (node (lf 51129237069845) (lf 5369102378) (lf 51129237069845) (lf 51129237069845)) (lf 876635) (lf 1153058410315284664) (lf 1080980466318344220)) (node (node (lf 95119098552483) (lf 1071978764487606352) (lf 95119098552483) (lf 95119098552483)) (lf 6241869851) (lf 141304359002361) (lf 2023504))) (node (node (node (lf 1409359877) (lf 120955675049996) (lf 1409359877) (lf 1409359877)) (lf 1564857) (lf 131407277777063) (lf 3178813)) (node (node (lf 117108257235091) (lf 103364428267546) (lf 117108257235091) (lf 117108257235091)) (lf 12819325103) (lf 62129722499121) (lf 756688302966538264)) (node (node (lf 52229017165851) (lf 655408) (lf 52229017165851) (lf 52229017165851)) (lf 1695823) (lf 70926889558125) (lf 1135030262674980904)) (node (lf 15503581351) (lf 1567320846287716436) (lf 3318163) (lf 738668406630367240))) (node (node (node (lf 13355901063) (lf 738668407033200654) (lf 13355901063) (lf 13355901063)) (lf 3825541145) (lf 1941613) (lf 3178845)) (node (node (lf 14429642887) (lf 87966299275296) (lf 14429642887) (lf 14429642887)) (lf 141300197744801) (lf 2007251) (lf 8855392002071987912728)) (node (node (lf 122606218076303) (lf 140750105870396) (lf 122606218076303) (lf 122606218076303)) (lf 16040714383) (lf 139104664395965) (lf 1080987067549089838)) (node (lf 10994736881380318601226) (lf 12913288357382577635406) (lf 3260687) (lf 90163174998024))) (node (node (node (lf 13758734477) (lf 140747018862606) (lf 13758734477) (lf 13758734477)) (lf 855787295844221082) (lf 9298240007367613317292) (lf 3244397)) (node (node (lf 85231410240267290920763402) (lf 1071944679627030560) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1035941177349128326) (lf 16980549813) (lf 98967589650460)) (node (node (lf 12953329817) (lf 130856782774366) (lf 12953329817) (lf 12953329817)) (lf 120960574963860) (lf 140204578824415) (lf 16576544776)) (node (lf 61026049810447) (lf 123710025212065) (lf 3211553) (lf 103359462211592)))) (node (node (node (node (lf 1106053) (lf 1071986461069115400) (lf 1106053) (lf 1106053)) (lf 33538661720085) (lf 130307766132901) (lf 3244337)) (node (node (lf 10403094675) (lf 127553281785876) (lf 10403094675) (lf 10403094675)) (lf 1135012671898730668) (lf 9372026984762097385646) (lf 3383707)) (node (node (lf 18143888187405) (lf 14898937898) (lf 18143888187405) (lf 18143888187405)) (lf 1794253) (lf 8523833403) (lf 8855220868584682405918)) (node (node (lf 6641602578041397330052) (lf 1153051255569743952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14967087323) (lf 141304358969537) (lf 122057803939920))) (node (node (node (lf 2483200005) (lf 140746884644876) (lf 2483200005) (lf 2483200005)) (lf 1466535) (lf 1908841) (lf 3375425)) (node (node (lf 954862087250813074) (lf 130852219371546) (lf 954862087250813074) (lf 954862087250813074)) (lf 17114325167) (lf 70926083956785) (lf 123155503087640)) (node (node (lf 86441664369572614550765582) (lf 17180917808) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436465167) (lf 68726792364093) (lf 837768498280611892)) (node (lf 26940786647049) (lf 1567320846287667228) (lf 3227913) (lf 78070694395912))) (node (node (node (lf 122891) (lf 9529802766) (lf 122891) (lf 122891)) (lf 16711622837) (lf 1639378441399517284) (lf 3293533)) (node (node (lf 18143619751945) (lf 108862389141536) (lf 18143619751945) (lf 18143619751945)) (lf 869299194305118368) (lf 1859795) (lf 1144037460855996440)) (node (node (lf 8191210140627843072142) (lf 122059079008326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14430150867) (lf 9445872513899808129212) (lf 1080987068757049408)) (node (lf 130303739076749) (lf 123710025195735) (lf 3227925) (lf 90165322481672))) (node (node (node (lf 9961593097067773902854) (lf 1062927584633421838) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1548349) (lf 110620845065368920025317422) (lf 3211631)) (node (node (lf 85232590957989897410068490) (lf 11006246948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5436399625) (lf 991351) (lf 15033794588)) (node (node (lf 2886000675) (lf 1071965570347958342) (lf 2886000675) (lf 2886000675)) (lf 6376054855) (lf 9445881521099733975230) (lf 12013699092)) (node (lf 104465350049934) (lf 123709958095008) (lf 3326241) (lf 14764703752)))) (node (node (node (node (lf 1204359) (lf 720652911562194956) (lf 1204359) (lf 1204359)) (lf 101716973625493) (lf 1062977070778040484) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 999880487445594132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8523358271) (lf 62129856946225) (lf 3211649)) (node (node (lf 51129505521677) (lf 108857020432426) (lf 51129505521677) (lf 51129505521677)) (lf 1925327) (lf 16980598971) (lf 1008905283852206120)) (node (lf 8412526040113556504708) (lf 14967070931) (lf 141303956250849) (lf 129754385449040))) (node (node (node (lf 1105927) (lf 1044912086343876620) (lf 1105927) (lf 1105927)) (lf 2023615) (lf 7449976939) (lf 3244363)) (node (node (lf 2080579607) (lf 990876586591518746) (lf 2080579607) (lf 2080579607)) (lf 35738356260913) (lf 141303419347177) (lf 8412471985918548705304)) (node (node (lf 122606352326811) (lf 1044956066809086000) (lf 122606352326811) (lf 122606352326811)) (lf 7449862223) (lf 141304224768189) (lf 123157785968698)) (node (lf 128104447402149) (lf 9298167940976811344076) (lf 3195149) (lf 738675003700232200))) (node (node (node (lf 1171595) (lf 78070694674446) (lf 1171595) (lf 1171595)) (lf 12416524441) (lf 139104396091565) (lf 3318163)) (node (node (lf 828750302635278484) (lf 127554087092256) (lf 828750302635278484) (lf 828750302635278484)) (lf 1630403) (lf 8389566517) (lf 94569274605596)) (node (node (lf 1297054836638056472) (lf 14898937936) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 14430134419) (lf 70927023726687) (lf 1135039062526099568)) (node (lf 129753983254668) (lf 122610245099679) (lf 3195163) (lf 344072))) (node (node (node (lf 11745353871) (lf 84672327663636) (lf 11745353871) (lf 11745353871)) (lf 33539064504349) (lf 140203907735787) (lf 3482023)) (node (node (lf 981886983751221386) (lf 122056797306916) (lf 981886983751221386) (lf 981886983751221386)) (lf 663561) (lf 2089207) (lf 1080959575597105180)) (node (node (lf 15235080355) (lf 9445795924111591833670) (lf 15235080355) (lf 15235080355)) (lf 1108007568553951382) (lf 70927023841345) (lf 98417028759584)) (node (lf 62126769446959) (lf 6913040483) (lf 3260709) (lf 15972810760))))))
set_option maxRecDepth 524288 in
private def p17658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c12482a101e209940498372804f28ec19d833d06720cc419780270f3a1e8c4c687a110ee26544768a0f058604b40a781511186041c12788410652288c4e688a10a5627542ee868d124e18bc519424f820e0b0c1848305140217142de85bf0cbe1a34347861b0bba17bc102820701e203cc0ae81a30542024c132824f06e708ac1b981f0804f28ec19d833d06720cc419783071482115433586710d1a19e42ee8631104e017419485910eea1dcc4398879109a0e5c2b48a0f05860f8409680cd1446211c08c89d50516212413180ff078a009c04e8543149d16462c88a6491df0b0c02e820503ca020c00f8557124a09944604591860e115433886790c6219b434786150bde19ac34685dd06760cc4197839714d223bc2c88569141e0f84096814f02a2140c5118a110586274a508c107023222024e9c28b02ba274c44080d70f89274e4ea826511151646161832f06120c14103880f036e242c01d8591025a053c462810714aa03c4146815d1146023c5134591942216442ca875691df0cec198832f0f0223bc507812d029e05444548a23110a04344ea4827860e290422a86730cbe171451d833d0662274c4138819140221324e9c339066220f450088ea904f28ec1838a4108aa19cc32f85c514de19ac34685dd06620cbc1848305141e04b40a789d31402207408380f304ca209a4e9c81f115204444e94a6f86760cc44778a011085290651d833b067a0ce4198832f0a5602341948a41011a14ac51d8a6914c929b619c895e94d7041c1e2839d118129a6194832f139a299e19d833112c929063ba887310f20e5c5204a6586720cc44af4a618ad22982531c66d0d1e1922530c5a70b46097416b815303ea0f9c191849494bf079410249cd941e05444e64a5d8b6a175634785d49337266c12d8a5b847a0b5a4e7c503139d296606c80a694af1a1c2eb4271841e09c252ac0d713aa294e0ae8a518bba1a342f645f78c6a17da527ca4d064927361cb83ed0ad20efc1f0850313992936226844b09b1292e0a38544949325d429b8972948f0b0c0b149d9872e2762522c2cf048a14342d54a43802e00840f0819a9483283c2b483bf139e0f8251fc21f048928f625e84948a8b0fc42a245718ae20f9a51dca0912a928e62b48494946f138c2ac4a358a3e09c2519c265051528c61328a15145f0a2c516c6050d1a18ba4e9c309060a274a50ac309060e28524eac309060a2752441c107021a220a515c8e5020e22ea2e3c6350b8d28a61448165144f085406880b294030c245004a258592058a511c569072e0ca41f683c1143e0f822f9c6790be5288630a82048c4f181434686128c431a3c32844c78c4e188411584c70435287e1b48380943b005c0108a029437140c1c04a198ce2285e4dd83b2942b09940e74a13872e0f9a507c3970ad2283a508c397141f0fb41f34a0d87de0ca41cb83e707820f142b78a0b89da154a504c2ff0fe5281e0308a05812e155a4fbc02d13ed280e146821503c2065a500c11d00d127fe04b83a301f527f61f3875708ff11fc26049fb805a019a4fcc9e10c9527de18389f093eb140c27f83ea8bc3140c27f83e08a17142c26c436f8cf21782060c0f301ea03041b781368a8b15a41f3453f8a7e151426c449983ee12624f9c319062612f4216848e93a719ac339868d0cbe17742e289d293e3279c03349ef8a6e04a44d0c455134201a24f6c45513d7277432b42cf859e0b5412249e98426084401549e7934211524f2c02d037a270a4f1c42d05dd278632f861a822f051c1f1406580aa00cc08b806493bf00cc03589a108a5277632f867287d3097c07243e587d20c741f24485863e0c8c1f1447f890a11fc19240cb81960dfa2bbc4ff0aed276e147851f0aa517262e4868d0b6527661f783c48c8b191418846958b8e18d4326450f89fa143a2dbc6870b6d1a06340869493af1a3c3364269841603ac1344697841609a231bc6370d2e1a524eac09101e1274e032800301e1274607889a50b79273e06689cd86ae0e024e5c68b0c4118ae34b862a938f0ad40fb499f881e1362365c2b709250dbe115836f0bd11a2627f85190ae51a0634b86888cff1a3c2f746698cfe19a22d8c5b10d021322311c5b10c4608aa364c4f304511b1e10786c6844b08341124229841a08a2363c525133d07f6220845483f707ec11d81fc81c7030c07141b182f606c22ecc6790bb1156e1ab83708aaf0e7407d4223841a088a211c55b0996155a064c50301920d5c1bf426f841e09ba20fc6c90d8e114436542db89fa271a073c41f099a108a070c0e70466038216cc2db045e0b6220ec4f10839272612f81c686e718441b7c68b0c4d0bbe16f82ee86db0dbc26783728393132c269836c838b071411881c8938f098428849c5806a270e0338203138316fc3478614839b016c0e649bf8d1a18124dec5c3137719e432a45af8b5e1832300c65f0c0126e61cf84d88c0f1a3c30349b783da01e24dac0791347268c30349b387460c92033c05500cd26c622181eb039901e602b80788c731a3431c49af893e114a4d6c44108a526ae302868d0b79011e02380789353016c03c83070399269e34685c8934b1a342ee49a38d1e172a4d0c6730cbe17122fec6870bf9267e1598274933b0d3c041499b84b605bc072442781920dfa0c8c3ff084d063e0c781910055) (ReplayFast.packedGroup 6 0xcc410d805f06720cbc1848249107a1e5c3cd898d13ee01a429585330b8a264432f83f30c36081410381e5037a020c4c5804b009212f416785a70ad62912124c33104360cbc50789630662017c1978307049e05864fb84550cda19c434786790c2a18c4102820703ca06cc0db8083143a208a060c02314760cc410d805f06120c1c12480c10f56201c4f7880c818328ec011805f04360cc4124833906120c1c0b08a3b0046017c10d8331065e092415f82c1058a0af40ad833d06720c241828289051a1e743d08841132e15a4525806906460e8c2e285bd1186197c34685910c36177406081b504060bec0f28a3d13250a360118a3b06620cbc4fb884507e215a452583a105421564271828d0b510a862d3828d897a0bec41f4289866214ac1448537132e0fc42b485a7097a0bec4c94289866226241f88569077a169a124c2c506720cc419782491012283c4084249857e0b0416282bd06720cc41848289107a26344c889f7005a0fcc034852b04fa16f42df85c10d1a1a3c34385dd0b6a175c12488c1073a0f0c2ab817106c2023c04b80d1014e227a124c33106721e643ca804302b60cf4184830504910a261628331065e283c4b3421b80be0cec19c833106120c1c4ca8843131e051c4f789870436044409182e484370c1c198833b132a210c1978339131e051c407802d00ce171432f867308a6101c2e086870bae16fc34785b50b7a1a342ee861b13ee0c244f7898700be086c102820703ca06cc0db80831486242a10dc33906760cc44c783ef00861e943d3815b067a0c2418282bd058209f415f82850436092606081b500a603440b8421b918a155c0b882e5011e0344052420b897a14342d241a385f21fba011ca3b0662008c4a3415d8d061322011ca3b06720cc4011895e81470c241828826804728ec011837281270be44064023811a008c51d833d06620c1c182820b05861204096809310e214dc09084550cda19c434786790bde18c432a828d05160ed410a8361034607c442380a302b907c601c80970171068e19e83310511024e2408331029e024c0838121117d024e240814f025a0b0c1988307060a17b422a866b0cda19c4346868f0cf217742f786150c621954145851f01260ed206ac7c504ca1f82049c2c3051a1384145833b067a0cc4102820702ba028c06a876d01261f1206ac2490542068c10480d5036e086c263861f0d161a4c308862503e208ac132877a8bdb0b0c18483050a6e22fc28f80f30bba1a342f681628903017419e8331060e0c142f5848110e214dc50c84548bd7041c08c81210b1b22fc4ff889c89030b0c02e833b06620c1c2c683a30bd6120422a866d0ce21a3c33c86150c620a2c1318101003e297c4ce45eb85860cbc18389870a6e115433686710d1e19e430a8631040a0a2c0f282630106007c080458d85860cc418383050902115433886790c62195414583b30a3f22fc132892289030cc429b847f85f2201a1dec4bd05f6260a1c3c115024e22a44ff88848417082c51d4161930220f44f7898c804f1a7433085ea8047008c28f83fb14760dcc51d8023011a147c16c820b05860e5c02e833d06620c1c013887b0a66115433686710d1e19e42f7869f0c6216341de812d07b2058408381191092211c04b803901fe098c5144161877a04b40b083870e0d0ef602e83bd020e04644248a05108d0ef602e83bd05150a264778848804f28ec046851f05b2082c1618331060e009c0838289025a053c463853308aa1f1433680dd0d1e17bc0b242898232041c161839700ba28ec198832f060e27d423e853308aa19b4338868f0cf2185434f86310b1615741f582891422155c15dc09d01360e02144c32900ba00e44268071041a0854102828903ca098c04182bb0096012451f81dc88fb229450288c685cb231450288a2804f28ec011808d0a3e0b6410582c3072e0ca402e832f004e11fc1ec86a50e161c1c19282e508fa1c2223fc2c3072e0b64194805d13ea1a94385832508fe120422683eb010601241c084cf06ae154c1e3484d80ba00e410281e50106007c0248a1f0171147e51d802307da2992013c4c10e15008e51d833d06720cc4183802705b2023402e8329004621cc43b884d10f60e5c161853308aa19c433c86310ee6041c08c83c50782212442384ed012e154c28f80fe8ee70ce4198833d10e60e5c19d88790ee61dd4194805d065e0a2c13189cd124e21224e6c331067a23be1328858877b098c42c826501fa2122011c08d0652017416c833906620cbc1838023132226344758533058a1154335866d0ce21a3434786790bba185431888ef025a0ef4083811914d6230444f839d0072025c1e0807101fe13b44ed43bd86720cec198898f065e0c24182828b051a08544e6839d11822754078889f011e00e405c83bd0e192736131879b0f2e0ca402e892504ca2304493c70d0d4a03fc1e08325013a13b452648ef80ba08140f28083003e23bc0838557118123be477828a8047008c1b94827851603cc4d2862e8b23099449343738662258a011c397011a0ca416c8331065e0c1c10582c3049e1154336868f0c2a008c0a78373020e22ca1b9c2c306520174197870b09821c3435283c1064a13b422685528047297c02e8083004627f2127c3310a66259a105c33111b1024e0d1833b067a0c24182828b051a)) (q (ReplayFast.packedGroup 6 0x1aa0ffc347064902fe1cd80be8343017c14641998cbe19ea0b5c55f08f1045e1a6839707de045a0b1c5370765009e06e81668047009c4a38023066212bc4a84151838209120a1c1a10036066205fc39909b1009e0118027017e29b4013802312aa02fe1988333095e25ea049c5af0bc5009e02f80230286024c0a38085004e108c1de833102a209240b181e10df5009e0498085028e056c0a183cb00e6017c011849b065e15f41f8816b049207fc19d82e50ad2151419183a30742078410d826f057605bc36c86fd0d621bc405f82a309f2009a15dc5a7146e16a20ffc05f028e092424d832f06120b3c41c8a490ad2151403483a3060e171448f88bb03fe197c3068a1482d7024c1f88085028e008c24d832f066212bc167854506460e8c0f08921043609bc24088bc8127050c0118093077a0cc426382c302a2058c09082d908461c320b1c5350a6e265a0a8c985095a2622049c14300be05441988093070e053c16b4093870215a40a8833102860c14049847d057604b40a7816b076a058c1a883b282d7233c0b588a8857711f41988321057511fe34785de86430cc418283b50766195c328865f0d1e18cc2f7828b02ce0c84131805f01aa03641d18101012e1ef215dc05f065e0c143c088e90766195c32f86330516098c467826511520e8c08082bb07d511f619882c311b1024e19883b50a6e024a1dac33108fd0e1e1c38115024222a21c3c8e9020e22fa16bc5eb070e23a212cc25905ad0e06533815086430c14190437382ce0d4633f865082a3050c182815111ca29244b982c30242200c190c3b30ca2037434785ef02cd0c1e19783230746125445d81e51462247a0a8c3510045050e0118143077a0dcc01183bd095a0cc40a84143865e0e5c0a1802314960c1a0a1c02302860ef41988373095a054617c8810828702341cb805f0046126c19783ed070215a45078a61076a0f84096814f02a201f429585430a7a140c511847d0662050c27083210a3e1f1444080d701c21b0a28fc2c3014603541328a5511150c862818321065201b41e0835713d22932270c50306521dfc5268357078111f6011847d1456220c25788bc88fb11f425788e7117a201444d82c314a9131e47684ad11e1050e281831907820d5c0a18a4d14221dfa240c2650e7d11f647288bb123e0b0c0b543bd877a25d425b897e877b12b42578978876b15a4507807f09290e06011830794ce0b3a172c33b12c90b3e1678975066a25f2167c49f095e25da160c68f0b7d064e0c981c4857f0b244a742a180c227fa013c563004e04da146c13b14090a26291857684b714dc22a424f9382081210dc56b03ea12520d1c25b14b6037a0b5c2650145050e1ab836b070208e4086c4d9149a0b8419240c18bba029c34685d280930b0c10240239476008c19881a28047008c51d833b067a0ce4198832f00921dd4439887910ee030409f8143109205ac088810d022a2064423887114460ca41f7839707820f1427683690aa60e042b783e082d70cc419e833910e604fc424812d06120c1c182816b10e214dc22a821b0cd505ae198833d067221cc19d8879049e04fc4248143025a1dd4197830706520fbc4ec852b08aa19ac338868d0cf2177431889d5108e288c43d816b058a1dca127c13f109204b440c8309060a01a42de821b8d1a177447780f2818328ec19d833d0662012443c833910e6008c19780c10436206402e816110e20454093884913fe211a10dc111024604a44248847140e21c2060ca3b067a0cc40248877067621e419c887300460cbc18380c110320584438853708aa19ac338868d0cf21814318821b00ba0e8c07e854504c621ec162828a84370cc419e8849043621ec16288ef0515086e198833d0f6e0cec43c833910e60cbc2b485450646086c24a84bd05f621d210dc84903ca285442c4161941e2832060c309060e03044f7887081830cbc1848307141e058443d4049804602140118a3b06720cc4024812d028e04ec460883d02220c2418280690b7a1a342ee80f304ca2492024ca3b0046086c02f83390662030412780490f56044409187c5140a1ef2127c249130204a441e4249849220ec08a8127103a27fc40d42498222048c094858c8093092402f8049107a044409188c1140a227a024c05f05120cbc1f78397141e27d42b88049049d0a2642081110246230c50288a080930cbc183853308aa27dc33a8049043f18d430e40498ee2017c102820703ca06cc0db80831046007c00b80210096012407d8245103a07840868197043e206a127c8450222048c23e4249865e0b1412487ab101220440948a0f100d092614382c5065e093c124828913ee04a44c242899076211408a8a4b07462072127c83d13ee2632124c32f141e21144fb89968183008c51d833104360ce4184830701821eac404880d049227bc4034249865e0c241838a0f1022058629989a08183030451d833100460ce41248161130220f44c6853713ed058651d802301820924198821b00be0cbc18481610f3e1e8c4c2884100d2171432f861b0c66081410381e5036606dc0418909002e00840258049140614d44cb82cf0511058651d802301820924198821b00be0cbc183816106620cbc1848307060a14cc29b883b131201a452585c50b7a0e8c32f868d117e147c30685dd01ea248c00781d08493) (ReplayFast.packedGroup 6 0x2426164816691e30d5c3cdc0cd05ad1d2620b84668d4b1e6c034404f809e1a923a1c25f01bd1bbe10b86ee87171d241c5874291df1ff417f896283ff0b7c0ff48ed809a0d2417642eb868e0baa010c23d045e039200bc01700411ce6012819c8b1b04d42c64737865201c213cc7370e721bbc13c86f28e731cdc13d827f0e71231e0488033118e03d2474c42d092607dc02682d705e11cde378873705061cf2472c20f041a2392114c2ff018f0be44aa40b1816208a2061c0c7018600aa45ec33700f10bd617a88bd0fe9239e2a583c291cb0b4c2a582948e6306e43984873897621ca05fc40f017d0c76191831d097a10ac24948cf895612d44b148c786de170c035422989ea08a203ac04100e9230e19b807a917f12d437548bd85f6255217ac2f506021fca45dc50109fe123a454c04f05dd229601e80b2914310fc19a833c913b12bc1a943d5825a0dd41ea489b85a605c23cdc9bd07610f2602d879a87870f0c18b83c8910716bc0e7488193ce01aa30fc38f0c3d18c61b3863090f71a541a9461d8c3a03ea43cc44103a111be184837f045e132c287446788ce0c64237451d874603f228dc51b0a3a0c9243bc1eb039d21d619483c0859715fc14f82ca90e7111423548718a3215da426c39706960c92424c03500cd211e15c8330890b10f4295846a87c30c7c24283e105720cba3bac7750b510f8e1cb83e290830c8c234483f873a0f0241dc323078120e61f68624904f00e4038462586961892076c60705820154220838700d2019c076800503a1208e4dd83ae903b04fc2d4481989fa10ea33fc46f08d2146c33f480d8a8e0fcc1e2832308c9201e06d80a6895312a4402c4410816114c40184e189c219d2401c17503150f8e1a683e28fdf080c03d87ab934e184a3d3c00b0f291e962d785d100e90a860a782a08f470c7404085a88f3b13cc3ce47a183ca073a3cfc44106791e760ca82248f3711041c3479983da01ea3cbc1e90f2b11040e6469381fe1a4c07d4781868626da3bfc531076d1dee12081f88e7f0f141e084ed0a361362292c0910e7d0ace29282b3065d1dd615880fe8ee7014c10a81b3032d1dc621f89ae8bdb0e3c39f89a50bd9196619f833c898f131c32c468386d21a0a3b6c32501fe149c138473f825e1c261ca80f08e0f110c0e6415f94a2057a010c02103391bf61b38a588df7268c03d468b85be1a2a352c051048901de1a080768d4302440534077826201da34fc3270a9a0dac1e34611888a0184308469d878e03fc349c2b10aa51a3e0f48175135102860ba818701420052346c32b03ae00ec038468b888a07fa336c4e90cd91a1e1a0813500f51a161f983c48d07112433fc44709b119ee05980b50cf313d411245e5888605d42f2464580aa110c4fd85c70c8919ce05f84d908920c922c8c445068e12e42c845c98bd61724029466d84ae143a05dc025033502de05d8019016d19a609d80828ccb0e9426c4661855e154a32fc54109b119762a384648a8b17142de85af134e151232dc00b00f1195601a817500d619464d584f8844f094c27a82268c870cc42d346418936119231fc5bd00d518f61598525066118ee20a899e845719a4115463586ae0b5a2f5c3430bd518ce22284b908d118c61c683b08c5315a44f946258ad20f8230fc091021e03c230ec13d01fe09c42a984d309960dc41e3461b82ea0732175c42d05d518461a589b28c1f0c8c27d460d8a6212b422a460583d2180c2e580788c07181c02b844103d20e1c00981cc8bf707a44da857282c30d2c0b045ed8c9e0ec22f5c041136d10460be84108bcf057433345e583de07322efc349009a0794041417b82f600aa2eec125006601aa2edc455061e0eca2ebc3a309f516fe2b485a68b5b26941c780f100220cf22d4c09701f51646216849284930e54124458d808201da2bdc34705d91046208842b060915e61a4804d010515d604b80b48ae711040f481ce8ae314941598270808f07b40234563887e07b423c456187de0e5c1a583e68ab3013429e4557884a0bba2a2c07900160732282c05513bd0926019824884370d3c10d44fb869615120e5c05b0395074602d81d0832313ec0c8442989f610a20e7c05b039d13e602d89b089ef13dc28242e789f2158210cc2dd05cd03de02c80f681df016407740f580b203d2079c05901e503c602c80f080f7015c03d42098412086203ac05700e901de02b807680d30154034406b80aa01aa2a9c20f146914f61a389e28a3f0d2c50743bd8d160ef2288c6350c1d138631a8602899318d42f244c78c6a176a1c3c68f070d120634785fa88fb19842f3415d8d26057221ac6930cc9109e32f86a0802b1a1c00a433d8d1a0cf2202c68d0cb50ef634284c88623190418843b58c7e0c421c3c63d06210d7e3218310867b18ec188422b8c5208aa00ac5ad0029011e19e8057008d032e1af80ca870701842ab40fd80c203f207cc06101f103fe03080fe8203018408042f185be0bc2175c2df05d50e0602f899c8107017c041437f89fe15ca13ac20f04e909ce1078272866313fc2bd432f89fe15d207dc06101f501c602e8070864313f4288430989fe15e204fc213013d089e1068226860f140421a42ed85be0bb2182c2e108090606108818085cb140c21342d78a060dfa167c50307050a3633c865c84930154085809113a2))) (q (q (ReplayFast.packedGroup 6 0x2a6620a867295230bfc54843b782420eda54bc26512292a56053800f0f292a4e27984d895230bf43fd4a8f86062582546c0e10d6102fe20a80be9517053c0414a0d8a8e2832080c175148221e40f282630202020a53ec0cb07051c4617987f48e0f0e3c0848a7c876f14dc1db470185f21fd2079c1250bba03cc2e145e38886178c383467b8e221bac0c28700814b00dc08c821701490746179882a81e726ec31840c5818a19ea077c0ef01e6003c18781d09513023c4ed4a87813a0dc2535c0f5001e074243ec33510f911b62a8832708d90ac615880fa910b22144a348198376200a0cec819033a083453541b182ea21e2025c04b03612a161d483249507013c1be82f0843b0874122401b804a006c05c4a8189a60dc22a2c54500cd196e03385c50b7a16bc4d3865b0f292686132863f8222268431f4a7f809a0bb2082c105025e289253ec531076528a61108a2894f70fbc1e14a7980c6023253bc1e5138929d613289a094e7277c2a583fa94e30e74508405986720162537c5c50332289a170c2e102fa00aa0b2c2c902c929b643d806694d709441224a69867e0162533c0db021e029a4f3c26512f5122e1a681470105121e243848b0875140e1ba812d13cd0f9628184ff07c91e7e02d879e8a1709140a8850b0875299611080b694c704ec1c14a6183be0a6a528c35705ca02ca501c107140629444e6490b893e1dea1b9c90b02420dca529c12f14a6149252fc119014d288e21f833b0679008e0f28a23004518662f9861886130ab4184414b807a052a293c52704e5296e21982f0940709945014a59872e2962521c333148529661f683c08cb3016c32c4a558aae289a527c2c30ef528ae0f58a2a949706cc0ce470384ca041c3814a49885a0bc22edc5370242176a522c19d004a02e23bdc1eb040908f611e877a948710fc02c49cd825e2732520c4410c350c461c78115062128fe0668154944f110c5134197804a065a4e6c107148d054e0a981f50af1052e02f8a07012e02e40a5814d139928561a48a14947b0e3c51e44578882200c2708456932f07ac23c469d83e20ca41ce89f7132e1a72519ca3308b128f608483b0946f007c03e8382946b074c4bc4151837e0542217c32913bd06c621781b08183035c292810301220302049c10704ca25ec0498a0287a304bc1ca83d0946728c410349ed921614dc4f64a3193ae1852515c2c3020e099410289a10c2528a604b88a4940b0e7407e405980b22812513c1eb08ed288e0968578943f0b2410341ff865207fa4bfc39d12fd221608e8123110902ee00c80ba943b0e3c08983b28203007c0804a19862e0c8c2354a158a02140c02682f0942304ec07e4a0f864e119c22d846c8e0f05d43834673864e19ca506c32708ca0c8c1df49f3862627ca502c395067919661c684430cb1280e1ca812f01e5083e109820f01fd280604b803d044202e2332c3a70cc925fe02f897f140d27fe1938551078d27f6026834905dd231e26584d1084120662808818901b0c9c2a889d882d70cfc0b545ad80b216b237dc1ef0df517b608588c68ac70c9c4064517821217b2173c49f0ac505261f8814884a7004c129429f853e0b9a152c2a50a2d249e21c892691cf0fcc47345d7827e175a15bc34d02a60adc04149f78652209a4fac32912f902c612a80b08823112c20840cb8a06032a4f9c31f08d52656193899483ff0e740ff49ef873a0f124f3c38d07a11b2e365848e92f300f44bc49e381ae02924efc39d078d276e09f89d5874603ea4e9c34506491e9e32389a70c92181c0f487a712ed27462fe8608939b05ec51f4691872214e62d886910a711a761948097073a1a742d4452582061492350c1030d4112a601884a893830b741c68339067912a60dd84a8903b0e8c40e49b781ae1aba4d9c329107d1a3e2d989a70b6a181c3474497871a1962147c28f0cc1124624b831f092126c61958070891b025c07c417b85be01440bd44898912123419249af819a0562112c4ef044926ae28a86968aff0adc18442e78afe144c17342af852a0abc13a49a9855e12524d0c9bf134a073c0e5830f001e03d237dc3430df617924cfc3ef02e126762a583c48a2f145c17344e989d2095c190499785220f1a4cac55108d5264e00680788adb08144e0806a85b7139c16d41498ada05241f3458b858a14d42c54991823e01a2125c203049608124c6c17509f1262e026802a930f035c0db8052930b17ac0f687aa8b1b0d042c6498383d225dc3d5c7ab040525f601d897c930307a4101497f829a025c3b6402785860484013497d83a601c2185c2c5061525ee22188768cfb097c0e1447b8482070a050c05b014111ce026864b08f6066418784728bc711dc186c5110cf90c2e29a828a84a70c2c008830d04a609942f185af03a1094e132811501e904e604d813901f5088e129822292f308840cb497783d201e24bac41b0826136223dc3490c96191c0cc840507a60f3c096837501060bc40f2842508f525ce0b6808292c70ccc1a94951866a0ccc4b74841862e2102493c1a508530ffc2144923869e013421882ee92430cd424e835286df1114193884d05120c921afc4170656075c319431180b21104132831106be0dbc2d7891f81ea003c43c490b82420e340b145e7895e11041a98a6308a506462f3819088b70c9c191845b078d) (ReplayFast.packedGroup 6 0x12221b7c2df06dd146e16f851a8d0f0b7c426447f85be1db2192c2df0649063e16f818e81030b7c4bf8081140d03de0f480f6839722f44fc835281ef09941ca81350d0e172c23f8607039603da294c2f311ad072e00781ca84e714a41394311871a0eca129c2530621189e33b8a2688fb0e5c41c43db858a1ca20b1c12902c509a60f788b50bc9055e26783a8815b07ac0db862681530a441124003815a000c05440c585be0e7404b86930eea281c19480390eda0f143d183db02da22bc06281568217042c31589aa825703ac095847d04d1217e4398941037a06ec47d468190e624ca27bc2d30b55136e0ad808c849b136c12684f70d020a7a29dc4170a75216642f81ed03d6216242fc85f03de243a0e3c2330482071a16fc2df0931297e0178a5e87c30c8c1f04a538472294a29dc4490a7515d601c8574809707cc02543df86ba0f7a028c34700a102862fe80a094a708cc541473f86321cfa37ec11b0df918961f6862493c700bc4f14a1b8206294a163c2c71255274e4a38a971165234e49682f3125d199e33388d3156e07bc48648d390ae07ac42e47118e2224ac16488d28e230b1416388d08a030bcc3f9449984521c443f940ef84ca03ba121c2ff100108fe280823f048613fc24c49cf869a017c1d08aae938704fc28e4387870e19224d1c2d713a6286a258c4b1126d199e49a8ab710d90eee1dd86928c0b0d041c68604848f127c33381ed0002270a104c3a3069a273a0c2c247030a08223cdc4410f3518b61cb83c488fb11f4316404f809e0bc224ac1b700820cdc4c1433d836e1ba20d7c48f035e12520d3c44100b617142de85af034e0cf232dc4450972123a086c36906d6043229dc4bf0a761192002c1e90cb611040028001039a268c4bb4ab783d207b448d4a6d8b8a2122525c173149528e60a381708ebf0cdc536475d821628e43e145858eba1d7c2c28756933b0fcc4ce4563837e12fc2b1487b90f6212234ac0670d2a22722b1c0bf0ac529be33b816a801b269c21f833d001a1e0251cc2ff021622ca505c549097e119a457c233045e055a1d7c38d0a620eba3cdc8af040509660e182588d3f146c505423b847608bc0e343df87be1e6a242c27505290e1e3108387090a0eca2e3c7710cd619d44d385c70f02000403343d387a607942ae84948d0706dc51c43dd86ba0f741d4443386f20bc2177c3230d3e1a0a028c05108660bba2f1c1eb0bc5291653780668c4f189c4c64a39893e261212dc44104b51e1e3c380668b1f0d2c25d8a3889bf163c4384285844200f4522420989be0a141044ab589ce156a235ca850d1211aa551c1d90aa22a8a559c01901f50aee2b482ba956300b428885c114cf295c52dc09114cd1eae1a683ef028e284a333c1ed06861eaa21ac3ff0cce10d420648bd858a081245ac9a3117922be30a86070c351cae54f878a875b0f7414443158e560eb4399402b86360c540154269854609a2453c32b08c90f9e45383e711b6041c45a48a7929222bc08488d287cf048408a88a686270c4c18b83e68e8701441a38a5a89fb2a444b0449d89fa13fc2d1447b835224d424e892e835312bc24f8964805706a4015425f84be11ec3a14a67805e0d9c5334aaf889a0c92556c607079207ac0d3c0130f2900ae0d3802a955702bc0714a858a420dfa494c42513f920ee1f985470785206618c883a831b00c40294189831a00140c4440389ae13441d442e984ba0c82167c031103100a6014818109ae13442018a84819f032c01582e9019e0b3a464c94f1192099449441c3847608bc0e14aa9899219d2270c80309c226b21c0c1f5070103fe1ad835901fd209e19581d9104d297e06b8a5e846308c412080e490eb0134245808c8d0b1a14439c1b7037a2402342c7f103721f420dfc3270d09012e0df804a80b30b7402c41ff80c207fa060c02f01810b9e1a182e68efb0fbc43a441388261df23bac0970ee90f661958872819b03341ec48e9868e23a23b6c0610ed911ce19f84728e7f0c8c39f457f8e9e15fc3b04a998c26080a43ac39710e901de1a08057134e0cf4006807694470b7451147918f2227f24c5c40f15311df60be843113151286250877c954f1b2c0fb4aa5885a1a2c50fc48f0d960a22259c4b3143d1e661a1879887b30f6431a47ab8f5601e2342c5470d092a8e50c83c49543098c4bd465b83d2196a4e9c3a300c20b7c4e94a7793c20812535c43f093e096a4f4c4e70641273e0a783e68b7f0fc42df45db86a6192431089d70bb521ce0ec854910e526de1ef88ec8ef3129c3bc498b888e0c12312c3970c4a273c28f4511822601aa264c4c90a2229aa3d3c0df0f1503b61608067000e03b23c8c425144d1e1e00284f884270d2c51c420d841a084c107450f8a1e10ea108c05f0422084c16f898a8f0b1114193884c8f0706dc53b477d89f207ac313c62704051de619a83528eef0dc41df47698662168a1dec3630779037e06f808c8ecb01044bb42f7895e0cdc3d38352841f00e405940df81160174108821301be0bdc3c3802a81bf00e43c289b7047208b406f823703861df43c187650eee06dc3b480d70f221abc10781030ef126de02e803b05ee27a43c3808a85ef0b7c17b4787809a0bda3b4c11b136d0bde3b482f70f0d2a7e17f87648ed30bcc3b44a9d83b226c2107c39d041d2a6e05a82550171)) (q (ReplayFast.packedGroup 6 0x7402e832b0d1601341128a15068e100c02888ed13fa00a41ae83df019e0ea42bc84cb00da120c33f4153803a2a7c54880f980ba0cac34583a5074e28541a384450b2212e4216863b03ea2104453865b04e22a2c02e832b0d1612ec22284610a8203e203cc07909722a4203cc07902a6007402e832b0d160d1c22281ad15210a0e1a3844511760174195868b073e11342c78569091e06bc21881f709b20aac2a085a509ca229a0d6c591032710b411281ad1275054e00e805d06561a2c0a9828302a612ec00e805d06561a2c03c804d044a07140c9428393fa120c4db857882a7007402e832b0d1601e40268225153e0a0c042815285070174195868b009a08941a384450806229c28d83a906ba23b2112c347085a196c178852307b9054e0a9826f03760f9c0e2855305b21bac37186e509621c4446441bb803a0174195868b068e11142b48a8308621a942a088a709ca168c1eb88ec80f301e425c84bb0376126c180886b12e2253448c8933066e010416284ce837701e425c81c50976007402e832b0d160e8c0c9c08507f20b642a9872701430afc38888e280f3007454f8347088a22ec02e832b0d160e941d38079014218ec0c984f309e207c40dd41938326007402e832b0d160d1c22288bb153e028433284010656017434583a3068e11141d2821b9276090416b87428327007402e832b0d160e9c1a3844511762a7c1d280a10c76071403c8085044a13ac27984f103e2154c0c9821b050612d418a4283925604844684225803a0174195868b068e111445d8a9f1246199210dc8db1292046444a40a1803a2a7c03c8347088a22ec02e832b0d160e8c45380a102fe19942a084ed044a2a940ddc301032725344b48127112d0286222801d114e0174195868b07460d1c54f808501f2150427684ef044a0a241fc81c5014206ec258872c81430b6405081b70326266410d83db12a5064e42688d50e3e0a0c39340a1927e24ac093888e80f30d1c22288bb003a0174195868b074e0e8c54f80a108d22864275852b0cca248c03c40a1868e111445d801d00ba0cac34583a507462a7c20e8305081e064c24984310cca13cc27881f10aa60c4419986a30dd61b8405084b51256085c44640a1806221ac48c8933112e0104050455390e606ec4994493868e24ec12089a30e850c1620e801d068e111445d805d06561a2c1d18a9f114e05fc332854109de2a940e2867b096225c425b893282ff0d1c218830502fe24ea20ec01d00ba0cac34583a3068e2a7c22280850c42118407c854109de0fe420e82898b2210b40fa82890cb510760e2867b09621a04374421b8962107449f40f9868e22ec1d385550cca086c21883050aa6124c012807f01f1188600e805d06561a2c1a3844511762a7c453840f0326248c332830109e613c44a6893303e206dc44b82170dc10c464b6893110be22fa03cc44511762a7c1d286650c76100424981e50faa0cdc02080790b961884180896d062225a23eac30110d5105613189c2803b105400e894488c7014449d44158faa021a207c347088a12e445d8415081e118c332868a8fab15643ea4669809a19a404647d5803a1fd400e8a8e86df0bfc3ea401d8e020bfc3f9834711862a7c2228a91097210b432d86cb017e007429e40bf888a12e445d8327064a0dbc05f82c691870bfc46187d295730c0448048c3918625fe17f87f691870bf417f8ab9139e2a9c1a387b512fe0e343fd842d0cb61574461497f868e1fec21687f90fce196c3af897e91870ccc42485bd080a230a55ccaa7156f15645484ab3861e0f3a557c375079d230e1e7837505d50f4e19b89a7080a0f4c4614aa78e02282254ec0f712291fbe0f487ee928b1c044aa486590ca24b44a28913116203dc4ab44b1896a12c254bc1db08cd26560f4830b84ca04541858a750c5d0ef61b283bc8c3b0c9c30e4977872a25da319c44d0c7618ca4c5c1d91329261e4598a03122925de13285ec814306dc4bb868f0142173241cc2f310711c06179870090731fd446c8043130d1a9622688388143028402944cf931625da210c11f0d49100e46384030752133c21045938b2621c249dcaa70925055e28d81570aa91a16342892a901724ec405893b0fd206e43eb4a8b8c2215dc0a68381003e03e249dc873127606ec47c441d896e266200dc41d0035229611088a48f0f0b043038786859b0b340b84979803625e24c8c99112d52a0e22284bb091d0b1e19384bb058d1ce600c8738874311241d04a778886265a539c39b0649281e333807891e70b04303878711e527e625b8352939f0bfc3d4458f888a163a3afc035096e1d7a307c60f042518761ce861c93732a740b68ab29357275c0fe498b8ba207a453b497f8ad220024a0c98d10a90aee22682ba821b0fbc08649378a8e12742b1444d869611321d0c3a10649243e1a68a8a889b0e8422683248cbb29cc4d9410d86960e5c2f0832900ba1a1c226810d10310b1e222865c857f0afc163893691af0ca402e88b5872e0d3419248af897a1be237eca570df91dd604b877508fd22460f58794857f0b0c15f484d823604844484839869622ec4dc832484ab26343ef42258aea07c412a822485bf0b7c4e7469f85be1a7a061c2df0185033e16f80ce8c230b7c308478585be1e123d1c2df13151db616f897e8ce70b7c339448985be) (ReplayFast.packedGroup 6 0x10942bc83d505e106b603c81ac81ab128c06a41ad80c6022203cc1ad12be06b403c821b010a20c210dc1ad00f2005c49884b703ef0bcc4a8896f122e255c3c3804d069219dc52a41ad835a07dc10d8078835b07dc0d68225122a12940fa42338f0e19da112c1f7125d086e042882c83ff0d2402684a3067e157c325864708e60664202842502d60bc41878aae83ef06ec0d6807905fe128c04287a90fbe07d622181eb0f0e29ba0e5c787122506ee17f87e681f307043b082bd0d1211bc07c41ad8376005c03c80d5066612dc042883506a6192416089fb0ffd035600b893480f3035403c895e832f110c0cb898c80f3072c0fa84a5067e157c06a886700f206b447e41f581aa24ba0e5c0d50377005c4b240d5802e01e406a896f037621a425188ff0ff206dc4c241bb91f621843f5804104d2244206ac1bb00f20ccc0fa84a303fe03540fb81cb04360b1425183530c9627843bd884f040e06dc3d8421b90a21ecc05688548397072c06ac32b0aa20764413898b1432119c22483c5137203520ffc1f50abe128c0dd857d00f2005c0fb821b03fe157c251833306a61924325860713c2109c11282c50b161dec42d42259282214210dc55f094615f40ff81cb83da128c19981cb12c6191c4d385eb0fd907fe19581d908d61d2a0fbc85d03ea005c251833312c6191c4d387e70082281a0fac079002e21b400b8935120612dc19987ff008206dc4c1891a83831d841848756837701e400b89510376128c1a9864905820704418884911fd070600b80790376128c4a883530c920b0432581990382005c333816b0886212441241c191ee23cc41041bb926a20d4436875f120506b648a844303de17940cbc30d08f1053637c873b04fe1d020a5c02d0fe904f6193832307360e644ba846480f31a3404340578a4e0532027c5810499003602b800c803b28540a540178e0228ec00e8445068e033c2c884b9085a1b2c09e8017046e15640fb4017868e10b432d85190972111436588bb082e104c0278a530ad2054421d866d09c6005c21984d8809f12e41a38445085a1b2c32d88bb082e164420988710b26137c2ca848700f207040a8837b009d04f639580cf0972111400e8417068e10b432d86cb11760d7c209813d14a615a42b78151087619b400b82f106f2142c0258086827b033c25c8445003a105c232831b0e920d1c216865b0d9622ec209813d0aca118c0c7c42d068e013402582f10196063c21d850d0a0e09141bd84d8827b0d1c21686cb0aee134c265821b068e10b4365804d00960bc447480cb0466063c28740fd84d604f407e419387161b0a0bfc279128d055e00c819682a7007c065857a829b15c44d4826e81f3161407c87630b121d6a07cc5870b061d62067ca9101ed02fe0a6838080f316ac2b2865e80531fb4180894c803b00740148944803b0074195805d088a0d1c34580cf0f0a0e6403c84b9085a196c3658153017d01e600e80cf00ba0cac345839b088a07fc03c882703b2154423680d581aa09d406a822f05521b2414d40d585320a5c12886c880f300a400e80cf1016071422281ff00ba1e14195868b128e01e43e288090fd203e43db81350fc209cc06a871503d21c744e382b5135e1d0a07cc029128e01e400e80cf088a07fc3e2880b038a0174195868b04e603543718107010a1f2a067c01d00ba0cac3458347088a03e425c842d0cb61b2c06783d9075a0baa067c01d01f20174195868b019e0894026817e819f12e41a38445085a1b2c02e832b0d160e8c1d280cf02a708e411b88e881f300a407bc7f500f30c0c27e402980521c043f982290053007402e80290f0a2a7c1958445068e1a2c1cc8a910972064c45d87a3058d00a6380802906de007403c83d903b22a7c195805d0d1603dc0ab819281ef00a407b87d280f300a4380836f153e007419581ad0c2201e407c817e80f300740d68a9f005201e407b87d90fa21ebc3e7832b0c221efc0a987cd132a1f6a03cc0291202007454f81ad0656184402e868b010a09cc03c84b105b203dc3ed87d90fa21efc3e787cd0a6a0b1413287550e7a117c3a941ad835a00a43e941ad803a2a7c07b80cf81f2033c0bf40f980ba0cac345804d01f2089207bcab900532a7c01480f7003a076454881578656111402e834b064a0e7c25c88bb0c6503de38080f70fe6007401480f707b20174195868b03261f9c40084b70ff2258c32589e102ae1f2404287fb03721ed44c087de82af1fec25b89630c9627840dc84b281ef08a400e802907b20174195868b0326055c042855301ee1f5419b8041060225c425b89831231055e00e802907b20174195868b03260fe40ab4193868e111425c842d143d055e0ec81c50aa61c6207bc301126500a6553801d065600a430880f702fe2a420a9c4bb050503de00e802900ba0cac3458611009a08945484079897606ea014c01d0052054c0bf81c500f20174195868b068e09cc0c987e701ee06e425a81ad0976055c1fa87230e5e0a0437441ad8e361c94375827f04f60a0439087290e66094405441938f661fc44a5892b0f821a143ee8337096a04d43f7417f80ba0cac3458347088a164425c819282a700a400e8a9f1522033e02e832b0d160e941d38347088a12e421688bb143e18ec06788a681ef1ee440987c701ee1f8a067c54102fe1992014ca9f02a6)))) (q (q (q (ReplayFast.packedGroup 6 0x140238007010e01640bf8243139e152c1f982d30b4e157408288e7095e0ccc0a5818f0c7a0a541108ab501c61d74444889910fe03b433b8a7681c70bcc25780690d4e16f447680e2831f0bcc2a583f3093a23940c78a3a82ff0e7409d8a1114c6098c0bf8801123a20dc22082f312b627ec2bc85c503ca220a0bfc3f311ce041444d82db0a1a2aaa071c8b11486256202cc005008e0ccc0038059100207fc41b4059895e0fcc0e5404593c206644d38044800b011c0038967011a00143fa882d13f617140cc85bd0f161e3c1f9817f01c622cc0d8854b05a6169c2ae8915088201644aa818f12ca06a419f8996831f152c1f982d30b4e017c2b5856504ea06b414b8295082206540c741b191660e543fa882d13f616f44d285c50b5e251c088891513a6247a071c3f3000a068409d8a631126038c41689470246078437b417f87e600143fa882d13f617142d781c102fe23f448a89d3036107063fa88fd036e0fcc41681a10276298c44981c101c7041444d826101c507064a381e302461bbc11186de82ff152c16985a70297077c363829681130ca41ce899d005101de0588a6080530ca41f9839d136627bc2a18693012e2a1a00ac7650bf6133c2e5827d1355001e00388ee801b0bfc3fe400180021e02003c01512fe005400380470112052c1c684af0666258c324800d038200a410d84af12c6191c32482f3071a0ccc1e4891300ee156448d4029866612bc4b1864913ae07441c6802903a605fc35483c883a312bc2ed825b119907064eb81c0829702240238015000e021425789630c92275c1c683330296070642b83c904b61aa40e9886282ff1f7c18089188113011c1c68015095e0ccc0bf89630c920fdc35683c9011101de1c684af07ee0892006c4af12c6191c179838d06660bdc00688cd1226246c0988077068e10f41e9405b838a039c02d417f808e0054257800712c6192432589d70902181c4f0817f010a1ed44298857006206dc0ba825b03fa081c43c818710c6069629582bd04c6085414a417f802a052e17b808985fe1f7a02dc7d301121fea00ac007008e25740d28015010a236448a8441128a052c0bf81a900b505fe02683490fea23644ae803b07ee0374032894703a61b0c070822102fd052e4ae88d9122a11044b084ab00b727b44a381d3029500560d287f512ba001c02388fd02c6021448a805b088205d400a89550ab225940d480ac802b1fd40db8031071a0b7419c804313820ed400a85b30bf2023c41c818d030e224c0688215041d05fe216817f05e106963fa895d008e219c02086051229052e1fb874680f7180c0f485cb00f503de2d582ad0b45001e023800701ee074419982f303fe1fca07bc007008e20b44ae87f512aa01544fd85bd1382110448a400781ee011c003882f011a12bc4b18649071a0ccc41283c903821ab2003c04701ee0ccc00381ff0fed001e2578333071a258c34a8649000e00b41e487de81ef011c07b808d02c620b44ae87f5000a23f402a814b00ce0d2402681b70b7a15644b281a9087e271424b81e512e61ab20b1c1c501ce258447e84ab011103de02380f7000b20b44338341000a245207bc0f7008e0d24026882d12ba052c033838d0b8626ec07981631126251c01e822102fe0bc4212842d12ca06a40d28914844b1aac35688a084370fdc35641ff805a1a520fbc8ed0a0615e20e5c1e10e8d070630383c900261e54043816d0bbd06b62d585a709d2159424241a5867e2ab4313417f8196294405c415583d21e6a082c3f30a9613da06ac1c702a90226205873080f30a4c0bf406585860dca028c347085a014417588a912760b5c1ab8818808f03544af4045893e10fc0f683430b8e091c3c082e7008e1e641258477034a249c02282a70455007600e895f011201e42be8065035a07042518104838301942be8079011206b400e8017128612dc08241ad80ca022400e80790afa005c1fc896f094608dc0ec87468113007403c80170112263c475883d12721294164892501bf07ac3c38a20811301e400b801d12de128c044883103ee24c206ac2ff0ff1019603c88dd003b019400e8079002e15f41fd857d125e259425282c90abe0702032c01d00f2236200ec0790afa005c06a84b7035a0354032801d096e01e42be80df020b0fec11c823681bf0354032801d065612dc03c857d002e0fe435586ad046e209c0ec833312d622641c689f902360e1a032c0d5096e01e42948065048a037a07cca8506fe148c19240df80ca157c03c801d01aa12dc2be801707f60cac2be81c10ec215fc162846b03da0764425406580f2005c470401d80f2035425b80f9002e089404482f301be007410d82f3096e258c32481ff0395007602f82f3064e12dc199883512b21e4c43d834912c6240c324864d058217dc0328105113222dc1ce801d05de0c92112c225011103e606a84b700f215f400b83f9011208944b180f90c92157c1608991106909160ff8778844b14a425b833311c207fc4fc41ad8abe0fec07cc57d01f1035606a81ad00f215f400b83fb0449086e199821b105508e61938aa2846f0b6415f8756844b15f441488d1126a0cac2af8761038211ac0ec82be84370d4c0ffc349009a157c199821a835b03540d68333002e24d42af82f306a624b4323804d069207fa10dc64703ff07fc239840503ca) (ReplayFast.packedGroup 6 0x29a13dc1fb103a011a13cc303106506ee06d81ba8483023c048838303f508061618200832f065c01441bb806201040db85c8832f056c045412b81ba036411240e584820c1c45440c381860392014c17102fa033c0bb8029048a12641a18197008200540f685eb0ba217342e781990b6e0a34346847104721cac0d68563025600c40db8247008e014c252855f02d60e14559419786861a34238827904f606c40ca8563025607b40dd819704a100a6477824502b211c423d801503da17ac2e585d10c0e278434181ad13ea09c40b1820513ce0b140fd8029048d06764f381e28287050c0ce429390fe279c11b4197894a157c0cb81ca85130be4415407993de20fc2a6837106b61872006c00d00f10a1e0068858850700344e9427f801a221213dc00d0ed509e6006876e84e300344a3426f801a210a136c00d103d09ae006884484d3003449e4261801a262212bc00d107909460068808849f00343c4424d801a1e32123c00d12cd09160068866848700344494239801a1e3a11bc00d111508ce006889e845700344514225801a1ef2111c00d1035086e0068964841f003440741ff801a24e20fdc00d116507be00688c483c7003445541df801a23020e8c00d0f89072e00687e08383003449241bb801a20420d8c00d0fd106b600688fc83470034483419d801a23e20cac00d0fad063e00688f482ff0034443417d801a23620bbc00d105905c6006895c82c7003448a4159801a1fd20abc32d09110406487814f020228120a1c5e5121904c61de869a801b0bfc0068500808b06cc39c400d85fe00340dd80450f6a0bdc3ef404585fe0b8c0228ab70ffd011617f800d066a2484324864b13ae181c4f081990fbe00340dd84af03d6179c4c68a27040610e402240e38b3a0a6a00dc1d3146a08840be801b0285012e0db804a808b26b40fe84dd1122289c0bb8044819b12f4307404b836a011621a8428807f01144fd400d85e6282417f87fd001a0bfc54f803f01c61a340dd80170ffe1ed43e9804b0ff203343fd81b902ae1f7a066c1bb002e1ffc25381ed066e1d9c3ef81970df6157c09888010ac61f22025c0170256022a01fc0e30d1a003400b82ff007e012c0dd87b50ffe1fdc3fc84a712c6191c06687de807f0d1400b81bb0f6a1ffc3e987df094e0cdc2f1803f04d1038e00682ff0376005c3da87a90ffe00043ef400d81c600320abc1750941038e17f80e30d1a06ec00b87ff094e0cd43e981570fbd038e0dd82ff02c601343d687e502b2205c29e80e282c7005c0dd87a90ffe1f7c0acc233066a129c3c8403f807e155a0abc9290bc504ae193805d068a0e5c192844707420fbc0df83e10bc204aa0a5c39d0ee904d619489d90efa0fbc1cb805d0696178434f862506520174343844b068e1df41f789d90e7e1a7c1bc847c82570de439f410184c61e82076c13f1409038e17e8814819b269c0f789930cb102ee51e84c70d4102764ea851d013a055c05d826d1525031e2be84bd000d02260dc840b1465012e199804a80f726342d78a6c80d3131400b84c2808b171402285bc80b706e44024059849e01a2028c2870409012e19b887c800307b41a184430f0e15142e58000809303dc3b44015837624ba003c007000a06ea003c92f000b23bc0038047000a0054045804b0092090c17984af0666014402c89630c96191c0cc840505fe27d43e187f300b60f441a4804d06ea0bc4212842d0fbe289c3ff405993ea12bc29487c9119606dc46684a9015a1e6c46f88e103ca0162028c54b13ea0bcc257833306520e7451b89ef13be2274324860705fe1f7c3f987d300b626341a481010ffe03345244049802a012c0238049095e01444b1864d0bee0bfc3f689cd0f85014617f87c88093012c00a8005000e011c04582ff05e612bc19487c90fda1fcc4b1864b0c9a27842fb804903ca15e40968a47023202043dd404b808e001c00280150116259c3fa804b13ea058c028807b08f60be42ac895480f724544fa88fd036e02b43cd896503ca031c02cc34f009a10b42bc82f109220ae451f405193ea23f42a58329146e27bc4ef891505f225541a4805108f610b417880cd14f901461a481b7015a1e6c4b281e5085a15e406682f0809723640458947130e23644a382c30fea1e3c3d3832900ba0e7451b8051095611ec4b0834f017e0c943b6847f11260064012809d0136035c39b8a4d01c207742a18419083e012c0a8819c80a3251c46c87f50652020444980d702321ae40d1870a802b00140428059095e011c1998007000a0054028807b04ee056c1948063075623941f9899d11ce152c169810507360e6424e85a709ce1364044866703f6211c31e87510dfe1d3438b85150255022647384e7065226741cd82d30a960fcc4fa856b04ea0a54058825702e20c840ac831d0482271a028c01500b2011c199805100f722e44378395026a01ec48e4051802a0164257800707e6014433381fb0e9d0146179886507e60144548401580b212bc003800506520e7400a89f5133a241448e8801092a21ba00ac059095e011c1998089100221bc4a78041002a2472044c0070052001202cc007000a011c4b3808510ce022402c88670fea0224459858d0b9e0a342e685b7072a01041a083f313ea152c16988fd0b4e00c40db855d00a60e141e7405991662a744a34005811a)) (q (ReplayFast.packedGroup 6 0x5640238243018207ea078c54903b2119a05ac1b70401025605a80b7012a0872071ca2f039d034e06b877313c502b6121801501ae029a055c31f06461dd203fca57054d01561db89eb14d5009e0138244809f09dc132805d0d65009e0b8801500aa009c05580e106da23bc0d4817d005204ac36786cd019e13042d0859d0b32167c1fb84370d8a1b4c36a86d10796013a01cc2310cf9009e01380ab02fa23bc0d4821b02b2023401c816300ce07ac110897d03a6024418b8657015a07ec15085a907ee01fc39a40ad82121c1c37b86f9048e168407140ab94f205f4055802700520db4070812b0d8207640bb40ab804e209c0464027802a09c4013817d11de058c07f821a804f009c00a40a781560562049c04702c6024c0fd4027843605f453c817702b209c401385ef0c0e029a055c1ad147606dc021818c814f058c4c6868d035901560b88055021902460f5849f13ba27842d78771040613e42038a4a80f700e40bb4067835a02b40b1405580f6043c0ad80f100ce1ff40d8820f044a177407985c504a216bc0a3805503a2270c55081ca80ab17742e08a570b7a26942e289e101e610fc092849f0a0a00cc440836700aa0e3c04885ed0c3e288c05380ab05461fcc0698579026e07942f48203040a272c0c24067805a019c134888d01b60d9c092829f121a0a3403581ff0b82276c52b808f054d019e033822b13f60d9c09280f30b8225bc52b8a5b054e2a240f740f58b5e2a82078c21b002a23bc0ac843f035227ec01689f10b8a14ac29885af048e0b4c0788221052a058c131887681e3056400a89fb0b7a101403181ad036e271417c81e5147621d4023833f03ed01ee086821b021e01ec00a80f502b2019e01680f102c6110c0f580fd00ce17142d781cf04c6270c02340f1805a03c40fd40f582b208840ea80f503f6058c15080fd008d03d6016838f022614442e189bb143a0ec42958361053605bc05b407b802a01ec0888195044a03d42ee411193f617142e085af14ae04444c680fd12f605fc20a81a2822327ec2e08a570b6e063c11b81b701b60d9c092818d00120a9a078c5110b82299c121407b81e2065403d81ca81eb17142d7825481e303c40fd813b091a098c4fd85c50b5e0a1a078c113035a19540b14059822203d4078827d025a177c02c410f810a05dc0b8821b04e2043c0ac801513f617142e0824302c616bc52b836709f2003c0f6410f82b209c400a89fb0b8a16bc0b189e701fa09ea086c08502ed03fe24f8a6b1462293a07ec02d067e0e34322806700261942051c01711dd02261618537011102760fd82710a6e058c14180a304a5022e0508072810f07f40b14075858614dc145407384e2108c16c82610e1901064de83ae8003000410d8017008223ba02ec52704e60c92020c08b010e01741568159008201cc40e801502e206b40fd838f02c606dc01881e90286078c0aa8a4107121144411860a80e71cac086405d8082056400a81ad0486036c0a181628083056402082ad010e01740458015013a2074039807502e209c40fd81150a6e058c141844103d206bc18580ff025a091c335862f07e215a422a828b0626126c15e82ba80eb04d40b08169041901ce04389f502b202740b882ad011620740fd838f12fa0c6418b801500e6058c22080cf01fa091c298860d0cd619c403a8a16813b056400a82ad010e022c39582b102e2027413881630486049c1b380db005e022c0f48297095a091c2eb81fb14b603fc2e9409d8116021c156872b00e6033c4be8319062e27d41b6817103a610441a5823f013a07ec1218367021e1bd207fc1e914e903f61a584bd0ad213ec07f8212813b04fc09c80fd02a20272158c9f50269001e24d84ad000d0986299853704c10ab61568271019e056414c8041008e00541238341095a0b142678162855b056402082b1008e005415681628563021c0678159053201044fa8047002a058c0d68247068206dc2568982855b18140b842ab89fa102c0d642a9808e0ddc51d429f911a2ac44564075937e269c0f4857301d601d20d7c265035d0a4e22089f0810f01cc04341e382ea200c4e887968377195c4ee860c80c301841ce8324828701040a141af83d21e942b9419d82121c1c1a88a24811312ac044408b80e6022a0a1c1b70d1e063207fc1af138d03a61ad835901fe0ac423f403f88160b3a000c0730002022a014c367048500060008029007e1a340bb403f82b205dc0148041028617ac2e58607035a26340b1402980e6056c01f8063005203a402388ef02b20054020860502c500fe00a88ef02ee0934127803f02b103a60f182a9002a03a4413868d02b2090c0dd81ac81d300540f182a904e205642f585cb0c0e03a440e868d02c626340ce40e9802a05642f585cb0c0e01cc0ad82a900c600a407481fb027e1474131828792f6058a074c5eb0b96181c2ea827101d2296c1494143868601cc3468287136a050a0f6c127054d078e00a807302b60aa403180290796056447785eb0b9617444eb89e1033229ac0f6843f093e0b9c22a824b040a0b2c31b829e82ff05fc52d81e2855305dc000c0150002058a153c02f100d0a6600b80c681df0444077419f87e6067a113c3cb0039067e25f89368337066c113819e851b18c43278653051a196214bc25b024e19ac33789bf14ae2a52146ca570022) (ReplayFast.packedGroup 6 0x5200fc01502fa090c0108159005e03fc1a6804302ee017c0a783a30a3a03ec0378263003e023c192890f087a07941478163039e10bc30486fd02e1015e070805181fe0a84010404f808605da010c17d03f6014407f834d008605dc02f802104e20b0c01c8057002e028c0b1828300da013c220825b071e2aa202ec7030de601bc02e406d84e2022c16c832900ba1c0a02bc17d04e2086c5158162809f05c41948a58807305f413882c303f603fc1a6805f02b200e423d88ef0d1a0cac0d6805d02c60a0c0db870304b21b8a01cc49b02fa09c416181fb01fe0d340b1805705061c0c378806f0053058c13881fb02fa03fc02f815913360374027402182fa07ec028804302ee0564126824f04721cac07f809902e200a424d8087035a00c40db80b9048e03cc03888ef119e06a427e816301ba02ec121806f0ad20f2c16f805f00da00e435786e70dda08c4010836506c609d43718267054a1a640ae83fd0812060422b80c30a560b441054039838600e404a81f30356124205cc4ad094a028c10d407182b2010c0bb8087035a06dc0be809901e623bc46781a909fa1b7c05c807100f6090c12f80d70d6102e63148228810f1a344be88ef119e06a425684fd048e18a424c402982fa07ec0288099008605dc0ac8087048e02e40e98029037a13f445780268053009c0e981710df21bd436f84bd038e00a41f48a64817305c40218177048e03cc47781fb07960564126824f01fe06b401881b7017215a4066816300b6138427e8409097a1bac3878713038601bc16f82750e0a099c09882a4819b1be436f84bd038902e60ac80670435021e021817702b2021c05188ef04361a34033408780a202640b885310e0e195c4ee80868133010c0bb815906520e5c08889f5078223bc0d683ed036e037412384ad0592242430c820680a3010c0bb815904721cac07f81030212041c121817104e201ec41389f706520e5c46b89f511de0f041e383ed0a9e0a4412380b9095a02640338a4d0435010e53c80510086011c0ac802d01fe01a4066857d004e1eac15980df01da02f413840df82b2010c0238069002a086c06684a502c6009c016880d14f623bc2958292819b091c03480cd11ce009a066c06900a2010c023815904e20fc407f802d017a08242b880ed004d01a60288043008e00540ac802d13f617142d78069048e175c066816301be0a0c2b480ff02c60d340a384fb0646123c1cf80a304721cac16985bf0a5614fc2158293095613f2066c49b097a279427e4069802a056405189fb0b8a27740218047005a12b40b18441052618342958a7b02e101460218047002a056403180ff03ca21d451d805113f60bec2e284fd13ba058c0f58441043629e40a380cd048e18340b88043008e03fc53c8147002a058c0f5821b00a20564016851f14f6091c29584ad052501460928014808700541e5804300a20166227800680a3010c24d8163079600540ac80a311de086c00e80fd048e04a40b8404382c60f2c00a8159005a014413880430526028c477821b022603f4033817d02e20754473855100d1010e0ac801502c6010c028805904e20f2c29580eb014623bc10d811301fa019c0be817103aa239c034ca0f082e01a2075c271002a05644fd844113ca17144ee89e10b5e114c101820501be29043ca840709ba06cc14e81ad02f20a1420682430216198a02cc271005a0934127806b0b8a16f44ee89e1033216bc4d282030496081406f81b7036a06f414e81ad09fa0164220829308a61e5428a84dd001e05e420686630c56188c34b81330e11016605188ef0436075420b844302d6282c12340518086058c00a8159005a03fc13b80bd00a20a4c051821b022603f402c817d02e204ec0938a710db6198436e405180a2037c13e82810ad901462d789bf0b8a184c028806a81bf25ec0e7821b0882028a05ec27702c607ec141863e8087058c00a81eb04360564021822901fe0d3c53f4043802a058c1e58159005a018c07f837501be086c1a780a313f6110414985c50b7a27742d789a508a602f40f281e70086091c14c84fd05560bec51d85790cd204b40fd808d02d20924077824314ca09c2021c4dd002a056410d80a313f616f431c85c513ba14ac0b1844100c6093412780ff0c1a14b40b880eb14760b7402182fb06721e7c10c839107fe0642075c579011a05b41e140bd82c6056401680df0436028c1498015088227ec2e289dd08a613742d789e107960934127861b13ca080c12582050f2a073c0da8179053a145420686630c4616c405e835505ad037e00a816302b200b4126824f067e07ac07e817103ea091c09488ef13f60a4c06f8a450b8a069c4ee85af07220e4c3b8897b09ba0ffc13e853880b3058c00a815901fa05c40f58443005a03fc02c88ef022605f4094824702d619dc160860700d625ec13180eb14e207ea094c113107605f202cc1eb067e27ec3c381a70cee0f3453b4011934a0e54534801100b1049e07f8129024605c40d0824280d301a412341258146086c08ac1eb02c5044e03184da80030004436406980d20072088c39713fd009e0008026821f011c00389ec818f15a406340ff8002091206cc38f088212ac20581b9135a19bc33886750bfa26ec10f84c903120ecc0d2820680b712ac02d40bb81b200dc1b380ba81e7000400b80268183))) (q (q (ReplayFast.packedGroup 6 0x13a00fc3f1028e0f8c013801b8036013424c401b810a051c0bb8069003e006c0e4856f0ac1007e00b808502ee01a42458147069a017c1ac835707d6045c0ab401b8146058c24581e5010a05dc0ac801513f617142d78a41035a033c20882390e5601a400f84d907e213b427a801b048d007e00b80a302c6122c0f2808502ee056400a89fb0b8a16bc52081ad04721cac034841109b213b427384f50036091c06384bd0b45006e042817702b227ec2e285af13c22774220848b03ca12b430688bd040a05c413882bd02020aba002c03303d62682000c001010a000a000c005002e0002002c471000a018c0cb400f80be22d2005c15b000500161d58026800700140138003035a29e40bb80050436007c1b0817d13ea005400581d711de11ec0ac816303d609c4161832901fe242c515861503f6175430387950102003c52f8242801729e40bb8003035a00ec39b4005800606b4002800b13ea0232005c005000606b400f817d01fe05c4005811f0212046c0bb81fb0486074c4be82a114520c5c1fb80c90b521d1403e857b0551002e0028003035a007c0be800b004205c4051816308820d8400a801b048e06ec3bf401b807607ec0b8801706c2008c02380c10532145c110897d0036023c059802b1391008e00a815903a60c0c27e8087115d00860b8800b03f60e3c00f836102fa10840bb400b811a001400f836d000606b40e980ff05420fdc37b40058146058c2208017003e05f407f8271002a0b0c00281710242002c1b682a1021d002e13880a30a6e058c220801701fe07ec141809d04a6008c0714005811a03fc0b1827102fa0054161834f00be0ca4005800503f600a402e400582fa03fc1a7808d0652002c395823902b2001400f8a37073a052c03080e9017e11fc121844b0e7e026c06b83ed01c218d40a982a90d69002e0058270800b05f413880150586028c07f834f002e007c02f824705b214cc00283290d3e1c34005c107023207ec0a58242800b09c4051801702fa05c4090808a80070234002801f06da05f400282430006058c00a80370016056406b81b70146005c0ba8183003e0d8401082ab01ce071407086be8043090c06b80150146110407f834f004216d42dc85d50c0e17cc350879503f6079451b810101060a640968165048d008607f85590159002e0ac81630436263430485fd030606dc0338803093602e40d48407048e03c44774005802a000c0c1801f06c205f4046882711de00141b4836b02b200840ac80dd065203fc02f82390e560d3c52688d700c20c9402381fb07720be40978a3b009a15ec17283df0d79001641388ef02c600540b8800b0cae00bc02383af048e001401384bd09fa016c0188158805f03fc1508a3d03f5008610d847b00cd002e41388ef088200540ba89dd0c0216bc306898d0f2a091c10d81e502b200fc27e80c7097a12442168498800700541388183003e05f411c872b01fe000c121800b004205c44fb8163018a07740fd82ef1406235c023402184e2002c01081fb02fa04840b18283140605d4023802f11de01d45168878805f058c0fd827102fa005c10d803914550086001824301fe0a84138817d0042005c10d816302b226340f589bf0c2602d2010c17d04e204841d582c3003e0d84477808900e6015427e82990435002e0be827102ee047401a806b0b8617cc161816701ba0562004c47b11dd000e0be801f06c209c40ac8217023200dc0db80d70012000c0c385d9001616e4029401f82fa056400f8021048600bc06b805104e2005402281ad036e085c00481870016003c0298a5d0149002606b85ff0c0217642dd80a500120632022c04302ee09c40ac80d7002a0b0c08c802f0076058c022844f002e075c092821b0886059c2f785f10baa181c2db81cd0016003c0b980d2808b010c0bb801502b2035c02382710586286c0fd811911de001c0328171136610bc29583bb02ce023c2f785f513ae17544f0845913c6081c20382150089014600a801f00a20fdc0be8021048601440b8811b008605dc0ac80d70dee1adc0e9825f067a06b2028c17d008605dc00f80470042090c02881fb06521972028c15901ae1494097810302bd008600f817d008605dc00a806d04e200840ac81b3036e06b40e9822112f1008600f804702fa00840fd812f002a01440378171033a091c084805900e20a6410d833f087e16b454c8115002901c60be801f004207ec03781710212011c021817700a201b4138812f002a13f403886df0db208ec06a407183a6058c06c81ac80df05f40218177003e01440368271002a01640ac89f502c606b403381b702ea086c03782070592091c14c80ce80df05640d681b7006203fc30a8617090216dc0c581870556085405b855901a2029a036c015008e00840fd8a0302c5015e14c824680a305f400f8021002a010c0bb80a311de086c413809304e100860ac8015008601ec0bb81f1012e2a6c01080a311de086c195882713621a34055879d015219040334021808605dc2ba80d103e2085434e817102b20054023805900ca09c45008163035a019c2208031036e016c0ba821b09fa061c14c85fd048e19bc306401f802a0144121802102fa056406b801f008605dc07f814f074603ec00a801900ae1cdc358811b02e10086121817d02b2035c00f81fb02062a3200fc01f00a2) (ReplayFast.packedGroup 5 0xce000808c803300ac1f680188057000402f802e8033151c2d180f70002005c1938019004b0124015853b03b627ca00cc3270c59004e0048043000e23bc0238177009e00ec0b1815913f601442e289dd135a101c030801304e207844bb81fb00a60064012819a80270eac220801502b20024028803b006627c44fd85c513ba26b426e85af0332093c126804704ee013410d81eb11220cfc53b816b002605e432285130d2101360ac822902b20c0c02684fc80c3010c027800706d90176004805c80bf0024046405d801609b200dc0090035016e01a80e4806f00dc1664059800e09fa028c0590029011600482508077001c1214039800e08ca008c223000f126400180cf009a009c0ac800900b600c401a803b008a00e44778015008e086c0bb804f03f610fc4fd80070b7a004413882ed019623c406488a500a21e0c0d64039801200c401a805d05da00f401c823d00a100f6193863505ae116c1ae803c80b70054001805b093601760678009003a005c3958247033e009a02dc00311de002402c40438076000a020c047008205da003c159005a002400389f0808323bc0218171048e27ec1b080408023004407f400f801e03fa00fc01f01f1015653880fe80a7298c07f40518af203fa026c55901fd012e4b980fe808b068407f403f810603fa01ec01f064900ee04280fe8073050407f4037828a03fa01ac34901fd00c602680fe805f0074123402b803e0cc42908a72805323b407f402381b61b5a010c0090005007e02f80fe80370b9406483990781003626b84cd06e1002607f810d001a13fc2ae801f0012006c0a3834d00be0084171804d0af20adc0f2832f09a6132c26880270ce6091c10d801511de056405c843f13f600b44f889e50b8a14bc4ee89e103321dc4101804b08e900864698159001a1574004801b048e28ec10d80b9067627ec2e2819914ee058a006c01b0019007e004801b046a1354197800d8f56009a004c02304e20d3400d8027072e0fc40a38a13010a007c0ed8571001a05bc16a85970b36064c0df867900120532006c34d0036009c0a3808500460fc45098571003e076c0068021016228e2011c1470036009c042801f0a960b4c473880d00ee267a00fc49900420d8400d8147010a009c00f8019007a0e0c0ac8177048627ec120875d00fe170200fc3f1028e0d3400f801b004e284c2b38397029215e41be808500420d5c1f2805f0422008c26c84f506d600a4406832700f207e404f817a80530564477821b002a05dc4fd85c50122058a011c01f028e15e40f28085009a00841f8805f099a0b842ad80af103a226c138815902ee00b405e4021810a)) (q (ReplayFast.packedGroup 4 0xc0048057004d000e0108001004e005c021857d000201040ac400180060004009800111de010c0ac8015001206b40bb804f00a206dc3808a3b138a00c401a81e5007e23c401440018002023401d8159045205640028017000e036c25f80090002003c19380350052007c065804f048e086c02380530192157c3ae86ba800f0024000801709fa001c02782f5005218d4006805a801f05641448005002e00c401a8029001e0234004804b047a00f2007c279000a00a401a84bf04d6004400b826f064e0234004801f04ae157c00d8022800b000c004802f002e00142a88327001e000c004810511ce267447283f3033e0b6c1cd85a7006e0cc2007c00505a6000a002c00b002e003c0008271000a017c46e4005802a00240228257007225bc0e0802d0246001403581df0b8a03d402a400f801e0f2c00e824707e605f2007c00f0032001c000804f02b22ad40148228801f089c1e58017001e091c012802b0996106c0248a0d0a1227a2015c017000e0c9c015803305d20122019c4d307361dda015c49d002e001c19385ab0b4e0c84116822f027a0cc454083be804b000400b8a97118e01242728321045e0974321400f8a8e00bc2a383270012003c16c80a10002117402e80590de500661938017000200ac2a3801900660fcc07b80250b45) (ReplayFast.packedGroup 0 0x2c0be80cf0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17658 : (runProg 6 (evenMask 217) (s17658,get4 s17658 0) p17658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h48 h68 h72 h78 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6847 u34 34) u68 68) u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1222 u8 8) u22 22),(R u121 Z2516 121),Z3495⟩,⟨⟨(R u72 Z335 72),(R Z7180 u104 104),(R u72 Z335 72),(R u72 Z335 72)⟩,Z1510,Z2836,Z3833⟩,⟨⟨Z670,(R (R Z7527 u34 34) u98 98),Z670,Z670⟩,(R u36 Z1837 36),(R u121 (R u91 Z3040 91) 121),(R Z5123 u78 78)⟩,⟨⟨(R Z878 u85 85),(R Z7803 u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,(R Z2220 u108 108),Z3271,(R Z6320 u104 104)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z6949 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1350,(R Z2591 u98 98),Z3566⟩,⟨⟨Z462,(R Z7269 u104 104),Z462,Z462⟩,(R u27 Z1564 27),Z2866,Z3891⟩,⟨⟨Z687,(R Z7602 u85 85),Z687,Z687⟩,(R u101 Z1899 101),(R u121 Z3142 121),Z5348⟩,⟨Z935,(R u101 Z2316 101),Z3310,(R Z6619 u104 104)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7013 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1390 91),(R u37 Z2710 37),Z3666⟩,⟨⟨(R u27 Z524 27),(R Z7372 u104 104),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1617,(R (R Z2909 u88 88) u104 104),(R Z4957 u22 22)⟩,⟨⟨Z755,(R Z7678 u88 88),Z755,Z755⟩,(R u37 Z1973 37),Z3195,(R Z5450 u22 22)⟩,⟨Z1030,(R Z2377 u78 78),Z3375,(R Z6768 u68 68)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z7113 u88 88),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1430 91),Z2797,Z3763⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z7451 u34 34) u98 98),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2956 57),(R Z5075 u78 78)⟩,⟨⟨(R Z800 u48 48),(R (R (R Z7744 u34 34) u98 98) u104 104),(R Z800 u48 48),(R Z800 u48 48)⟩,Z2117,Z3234,(R Z5849 u48 48)⟩,⟨(R (R Z1145 u85 85) u88 88),Z2429,Z3446,(R (R (R Z6810 u68 68) u85 85) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6858 u68 68) u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 (R u27 Z1258 27) 57),Z2548,Z3521⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R Z7217 u34 34) u85 85) u98 98),(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,(R Z1522 u22 22),Z2847,Z3858⟩,⟨⟨Z675,(R Z7543 u104 104),Z675,Z675⟩,(R u37 Z1881 37),Z3091,(R Z5143 u78 78)⟩,⟨⟨(R Z905 u22 22),(R Z7807 u104 104),(R Z905 u22 22),(R Z905 u22 22)⟩,(R u44 (R u36 Z2238 36) 44),Z3282,(R (R (R Z6537 u34 34) u98 98) u104 104)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1357,Z2618,Z3577⟩,⟨⟨Z482,(R Z7299 u104 104),Z482,Z482⟩,(R u91 Z1580 91),Z2871,(R Z4355 u22 22)⟩,⟨⟨Z691,(R Z7629 u85 85),Z691,Z691⟩,(R u101 Z1940 101),(R u121 Z3150 121),Z5369⟩,⟨(R u91 Z970 91),Z2325,Z3315,(R (R (R Z6721 u34 34) u68 68) u98 98)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7060 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1396 27),(R u101 Z2734 101),Z3690⟩,⟨⟨(R u91 Z548 91),Z7394,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1626,(R u57 Z2929 57),Z5008⟩,⟨⟨Z760,(R (R Z7691 u34 34) u98 98),Z760,Z760⟩,(R u101 Z1997 101),Z3199,(R (R Z5491 u22 22) u48 48)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z2381 u78 78),Z3382,(R (R (R Z6783 u34 34) u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z7132 u34 34) u98 98),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,Z1470,Z2802,Z3789⟩,⟨⟨Z618,(R Z7462 u104 104),Z618,Z618⟩,Z1811,(R u121 Z2976 121),(R (R Z5081 u48 48) u78 78)⟩,⟨⟨(R u72 Z808 72),(R (R Z7755 u34 34) u98 98),(R u72 Z808 72),(R u72 Z808 72)⟩,Z2150,Z3245,(R Z5994 u68 68)⟩,⟨Z1151,Z2433,Z3463,(R (R (R Z6821 u68 68) u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6862 u68 68) u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 (R u91 Z1295 91) 121),Z2571,Z3539⟩,⟨⟨(R u1 Z411 1),Z7244,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1544,Z2854,Z3873⟩,⟨⟨Z679,(R (R Z7573 u85 85) u88 88),Z679,Z679⟩,(R (R u37 Z1888 37) u38 38),(R Z3102 u108 108),(R Z5179 u78 78)⟩,⟨⟨Z921,(R Z7811 u104 104),Z921,Z921⟩,(R u37 Z2287 37),Z3292,(R (R Z6546 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6996 u34 34) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1380 91),Z2632,Z3602⟩,⟨⟨Z501,(R (R Z7353 u34 34) u98 98),Z501,Z501⟩,(R u91 Z1591 91),Z2876,(R (R Z4906 u22 22) u78 78)⟩,⟨⟨Z733,(R (R (R Z7647 u34 34) u88 88) u98 98),Z733,Z733⟩,(R u37 Z1959 37),Z3172,Z5404⟩,⟨Z985,(R (R Z2351 u38 38) u48 48),Z3341,(R (R Z6735 u68 68) u85 85)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1421 91),Z2764,Z3743⟩,⟨⟨Z565,(R (R (R Z7424 u34 34) u88 88) u98 98),Z565,Z565⟩,Z1645,(R u121 Z2939 121),Z5026⟩,⟨⟨Z768,Z7702,Z768,Z768⟩,(R u36 Z2017 36),Z3204,Z5582⟩,⟨(R Z1067 u22 22),(R Z2404 u48 48),Z3388,(R Z6795 u68 68)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z7146 u104 104),(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1495 u85 85),Z2806,Z3814⟩,⟨⟨Z640,(R Z7467 u104 104),Z640,Z640⟩,Z1817,(R u121 Z2980 121),(R (R Z5090 u22 22) u78 78)⟩,⟨⟨(R Z826 u78 78),(R (R Z7765 u34 34) u98 98),(R Z826 u78 78),(R Z826 u78 78)⟩,(R (R Z2167 u98 98) u108 108),Z3257,(R Z6070 u104 104)⟩,⟨Z1174,Z2471,Z3471,(R Z6835 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6893 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1329,Z2582,Z3548⟩,⟨⟨(R u65 Z441 65),(R (R Z7255 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1551 u78 78),Z2858,Z3882⟩,⟨⟨Z683,(R (R (R Z7593 u34 34) u85 85) u98 98),Z683,Z683⟩,(R u101 Z1892 101),(R u121 Z3132 121),(R (R Z5320 u22 22) u48 48)⟩,⟨⟨Z931,Z7839,Z931,Z931⟩,(R u101 Z2307 101),Z3298,(R Z6611 u104 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7001 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1385 91),Z2651,Z3642⟩,⟨⟨(R Z510 u78 78),(R (R Z7361 u34 34) u98 98),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u91 Z1598 91),Z2886,(R Z4917 u78 78)⟩,⟨⟨Z751,(R (R Z7662 u88 88) u104 104),Z751,Z751⟩,(R u37 Z1969 37),Z3181,(R Z5432 u22 22)⟩,⟨Z1002,Z2356,Z3355,(R Z6744 u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7099 u85 85) u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1425 91),(R (R Z2779 u22 22) u38 38),Z3749⟩,⟨⟨(R u44 Z578 44),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1656 u88 88),(R u121 Z2945 121),(R (R Z5058 u22 22) u78 78)⟩,⟨⟨Z776,(R (R Z7739 u34 34) u98 98),Z776,Z776⟩,(R u121 Z2096 121),Z3209,(R Z5735 u48 48)⟩,⟨Z1141,Z2415,Z3417,(R Z6800 u68 68)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z7150 u104 104),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1501,Z2830,Z3823⟩,⟨⟨(R Z665 u78 78),(R (R Z7504 u88 88) u104 104),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u44 (R u36 Z1827 36) 44),(R u57 (R u27 Z3012 27) 57),(R (R Z5098 u22 22) u78 78)⟩,⟨⟨(R u1 Z849 1),(R Z7775 u104 104),(R u1 Z849 1),(R u1 Z849 1)⟩,Z2207,Z3262,(R (R Z6254 u34 34) u98 98)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z2485 u104 104),Z3488,(R (R (R Z6843 u34 34) u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6848 u68 68) u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1224 u8 8) u22 22),(R u121 Z2532 121),Z3496⟩,⟨⟨Z352,Z7193,Z352,Z352⟩,Z1512,Z2839,Z3835⟩,⟨⟨Z672,(R (R Z7529 u34 34) u98 98),Z672,Z672⟩,(R u44 (R u36 Z1838 36) 44),(R u121 (R u91 Z3041 91) 121),(R Z5127 u78 78)⟩,⟨⟨Z883,(R Z7804 u104 104),Z883,Z883⟩,(R Z2221 u108 108),Z3275,(R (R Z6362 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6951 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1354,(R Z2593 u98 98),Z3572⟩,⟨⟨Z475,(R Z7270 u104 104),Z475,Z475⟩,(R u27 Z1565 27),Z2867,(R Z4127 u78 78)⟩,⟨⟨Z688,(R (R Z7606 u85 85) u104 104),Z688,Z688⟩,(R u101 Z1901 101),(R u121 Z3143 121),(R Z5356 u48 48)⟩,⟨(R u27 Z941 27),(R u101 Z2317 101),Z3311,(R Z6620 u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7014 u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1391 91),(R u37 Z2716 37),Z3668⟩,⟨⟨(R u91 Z541 91),(R Z7374 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1620,(R (R Z2910 u88 88) u104 104),(R (R Z4959 u22 22) u48 48)⟩,⟨⟨Z757,(R Z7680 u88 88),Z757,Z757⟩,(R u37 Z1974 37),Z3196,(R (R Z5474 u22 22) u48 48)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z2378 u78 78),Z3376,(R (R (R Z6769 u34 34) u68 68) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R Z7118 u34 34) u98 98),Z247,Z247⟩,Z1447,Z2798,Z3775⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z7452 u34 34) u98 98),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,Z1765,(R u121 Z2973 121),(R Z5076 u78 78)⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R (R Z7745 u34 34) u98 98) u104 104),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,(R u44 Z2118 44),Z3236,(R Z5850 u48 48)⟩,⟨(R Z1147 u88 88),Z2430,Z3447,(R (R Z6814 u68 68) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6859 u68 68) u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u57 (R u27 Z1267 27) 57),Z2554,Z3522⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u88 88) u104 104),(R (R Z7219 u85 85) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u88 88) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u88 88) u104 104)⟩,(R Z1524 u22 22),Z2850,Z3861⟩,⟨⟨Z676,(R Z7544 u104 104),Z676,Z676⟩,(R u37 Z1882 37),Z3093,(R Z5144 u78 78)⟩,⟨⟨(R Z906 u22 22),(R Z7808 u104 104),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u44 Z2239 44),(R Z3288 u48 48),(R (R (R Z6538 u34 34) u98 98) u104 104)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6992 u34 34) u98 98),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u27 Z1377 27),Z2621,Z3589⟩,⟨⟨Z484,(R Z7312 u104 104),Z484,Z484⟩,(R u91 Z1584 91),Z2872,(R Z4657 u48 48)⟩,⟨⟨Z695,(R (R (R Z7633 u34 34) u88 88) u98 98),Z695,Z695⟩,(R u101 Z1941 101),Z3158,Z5386⟩,⟨(R u91 Z971 91),Z2329,Z3316,(R (R Z6723 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7071,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1399 27),(R u101 Z2738 101),Z3694⟩,⟨⟨(R u91 Z554 91),(R (R Z7401 u34 34) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1629,(R u121 Z2931 121),Z5010⟩,⟨⟨Z761,(R (R Z7692 u34 34) u98 98),Z761,Z761⟩,(R u101 Z1998 101),Z3200,(R Z5505 u22 22)⟩,⟨(R Z1063 u22 22),Z2382,Z3384,(R (R Z6785 u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z7133 u34 34) u98 98),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,Z1476,Z2803,Z3810⟩,⟨⟨Z621,(R Z7463 u104 104),Z621,Z621⟩,(R Z1812 u100 100),(R u121 Z2977 121),(R Z5084 u78 78)⟩,⟨⟨(R u72 Z811 72),(R (R Z7757 u34 34) u98 98),(R u72 Z811 72),(R u72 Z811 72)⟩,Z2162,Z3246,(R (R Z5998 u68 68) u104 104)⟩,⟨Z1152,Z2434,Z3465,(R (R Z6824 u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6874 u68 68),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 (R u91 Z1296 91) 121),Z2574,Z3545⟩,⟨⟨(R u1 Z417 1),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1547 u78 78),Z2855,Z3875⟩,⟨⟨Z680,(R (R (R Z7588 u34 34) u85 85) u98 98),Z680,Z680⟩,(R u101 Z1889 101),(R u57 Z3106 57),(R Z5189 u78 78)⟩,⟨⟨Z922,(R Z7812 u104 104),Z922,Z922⟩,(R u37 Z2290 37),Z3293,(R (R Z6564 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6997 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1381 91),Z2639,Z3603⟩,⟨⟨(R Z506 u78 78),(R (R (R Z7354 u34 34) u98 98) u104 104),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u91 Z1592 91),Z2877,(R Z4909 u78 78)⟩,⟨⟨Z737,(R (R (R Z7648 u34 34) u88 88) u98 98),Z737,Z737⟩,(R u37 Z1960 37),Z3173,Z5413⟩,⟨Z989,(R (R Z2353 u38 38) u48 48),Z3351,(R Z6737 u68 68)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7085 u34 34) u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1422 91),(R (R Z2776 u22 22) u38 38),Z3745⟩,⟨⟨(R u44 Z569 44),(R (R Z7434 u34 34) u98 98),(R u44 Z569 44),(R u44 Z569 44)⟩,Z1648,(R u121 Z2940 121),Z5027⟩,⟨⟨Z770,Z7719,Z770,Z770⟩,(R (R (R Z2035 u8 8) u38 38) u48 48),Z3206,Z5659⟩,⟨Z1138,(R Z2406 u48 48),Z3412,(R (R (R Z6796 u34 34) u68 68) u98 98)⟩⟩,⟨⟨⟨Z300,(R Z7147 u104 104),Z300,Z300⟩,(R Z1498 u85 85),Z2827,Z3816⟩,⟨⟨Z642,(R (R (R Z7491 u34 34) u85 85) u98 98),Z642,Z642⟩,(R u44 (R u36 Z1823 36) 44),(R u121 Z2981 121),(R (R Z5091 u22 22) u78 78)⟩,⟨⟨Z830,(R Z7770 u104 104),Z830,Z830⟩,(R (R Z2169 u98 98) u108 108),Z3258,(R Z6138 u104 104)⟩,⟨Z1193,Z2477,Z3472,(R (R (R Z6839 u34 34) u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6909 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1331,Z2585,Z3550⟩,⟨⟨(R u65 Z443 65),Z7262,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1552 u78 78),Z2859,Z3883⟩,⟨⟨Z684,(R (R (R Z7595 u34 34) u85 85) u98 98),Z684,Z684⟩,(R u101 Z1893 101),(R u121 Z3136 121),(R Z5323 u22 22)⟩,⟨Z932,(R u101 Z2310 101),Z3299,(R Z6612 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7010 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1387 91),Z2695,Z3661⟩,⟨⟨(R Z511 u78 78),(R Z7362 u104 104),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1603,Z2887,(R Z4920 u78 78)⟩,⟨⟨Z752,(R (R Z7663 u88 88) u104 104),Z752,Z752⟩,(R u37 Z1970 37),Z3186,(R Z5439 u22 22)⟩,⟨Z1005,Z2358,Z3357,(R (R (R Z6754 u34 34) u68 68) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z7101 u85 85),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1426 91),Z2781,Z3750⟩,⟨⟨(R u44 Z580 44),(R (R Z7447 u34 34) u98 98),(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1658 u88 88),(R u57 Z2947 57),(R Z5059 u78 78)⟩,⟨⟨Z777,(R (R Z7740 u34 34) u98 98),Z777,Z777⟩,(R u121 Z2100 121),Z3210,(R Z5736 u48 48)⟩,⟨(R (R Z1142 u85 85) u88 88),Z2417,Z3420,(R Z6805 u68 68)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z7151 u104 104),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1503,Z2831,Z3824⟩,⟨⟨(R Z666 u78 78),(R Z7507 u88 88),(R Z666 u78 78),(R Z666 u78 78)⟩,(R u36 Z1828 36),(R u57 (R u27 Z3014 27) 57),(R (R Z5100 u22 22) u78 78)⟩,⟨⟨(R u65 Z859 65),Z7788,(R u65 Z859 65),(R u65 Z859 65)⟩,Z2211,Z3263,(R Z6263 u104 104)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z2486 u104 104) u108 108),Z3489,(R (R (R Z6844 u34 34) u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6853 u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1225 u8 8) u22 22),Z2537,Z3517⟩,⟨⟨(R u72 Z381 72),(R Z7194 u104 104),(R u72 Z381 72),(R u72 Z381 72)⟩,Z1513,Z2840,Z3837⟩,⟨⟨Z673,(R (R Z7530 u34 34) u98 98),Z673,Z673⟩,(R u37 Z1879 37),Z3074,(R Z5134 u78 78)⟩,⟨⟨Z898,(R Z7805 u104 104),Z898,Z898⟩,(R u44 (R u36 Z2232 36) 44),Z3277,(R (R (R Z6454 u34 34) u88 88) u98 98)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1355,Z2594,Z3574⟩,⟨⟨Z480,(R Z7271 u104 104),Z480,Z480⟩,(R u27 Z1566 27),Z2868,(R Z4148 u78 78)⟩,⟨⟨Z689,(R (R Z7607 u85 85) u104 104),Z689,Z689⟩,(R u101 Z1904 101),(R u121 Z3144 121),Z5359⟩,⟨(R u27 Z945 27),(R u101 Z2320 101),Z3312,(R Z6621 u104 104)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7015 u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1393 91),(R u101 Z2729 101),Z3670⟩,⟨⟨(R u91 Z544 91),(R Z7375 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1621,(R (R Z2911 u88 88) u104 104),Z5003⟩,⟨⟨Z758,(R (R Z7688 u34 34) u98 98),Z758,Z758⟩,(R u101 Z1995 101),Z3197,(R (R Z5481 u22 22) u48 48)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z2379 u78 78),Z3378,(R (R Z6771 u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7128 u34 34) u98 98),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1455,Z2800,Z3776⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z7453 u104 104),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,Z1782,(R u121 Z2974 121),(R Z5077 u78 78)⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R (R (R Z7746 u34 34) u98 98) u104 104),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,(R u44 Z2129 44),Z3239,(R (R (R Z5990 u34 34) u68 68) u98 98)⟩,⟨Z1148,Z2431,Z3449,(R (R Z6815 u68 68) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6860 u68 68) u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u121 (R u91 Z1284 91) 121),(R Z2565 u34 34),Z3524⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u88 88) u104 104),(R (R (R Z7228 u34 34) u88 88) u98 98),(R (R (R u72 (R Z405 u68 68) 72) u88 88) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u88 88) u104 104)⟩,(R Z1526 u22 22),Z2852,Z3866⟩,⟨⟨Z677,(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),Z677,Z677⟩,(R u37 Z1883 37),Z3096,(R Z5146 u78 78)⟩,⟨⟨(R Z909 u22 22),(R Z7809 u104 104),(R Z909 u22 22),(R Z909 u22 22)⟩,(R u37 Z2278 37),(R Z3290 u48 48),(R (R (R Z6539 u34 34) u98 98) u104 104)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1378 91),Z2626,Z3595⟩,⟨⟨Z485,(R (R (R Z7333 u34 34) u88 88) u98 98),Z485,Z485⟩,(R u91 Z1586 91),Z2874,(R Z4659 u48 48)⟩,⟨⟨Z724,(R (R (R Z7643 u34 34) u88 88) u98 98),Z724,Z724⟩,(R (R Z1957 u98 98) u104 104),Z3160,(R Z5399 u48 48)⟩,⟨(R u91 Z979 91),Z2348,Z3321,(R Z6728 u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7074 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1401 27),(R u101 Z2740 101),Z3696⟩,⟨⟨(R u91 Z557 91),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1635,(R u121 Z2932 121),(R Z5022 u48 48)⟩,⟨⟨Z764,(R (R Z7693 u34 34) u98 98),Z764,Z764⟩,(R u101 Z1999 101),Z3201,Z5528⟩,⟨(R Z1065 u22 22),Z2398,Z3385,(R (R Z6793 u68 68) u85 85)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z7135 u34 34) u98 98),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1483,Z2804,Z3811⟩,⟨⟨Z628,(R Z7465 u104 104),Z628,Z628⟩,(R Z1813 u100 100),(R u121 Z2978 121),(R Z5087 u78 78)⟩,⟨⟨(R u72 Z812 72),(R (R Z7759 u34 34) u98 98),(R u72 Z812 72),(R u72 Z812 72)⟩,(R (R Z2164 u98 98) u108 108),Z3247,(R (R Z5999 u68 68) u104 104)⟩,⟨Z1158,Z2464,Z3469,(R (R (R Z6829 u34 34) u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6878 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1307,Z2578,Z3546⟩,⟨⟨(R u65 Z434 65),(R (R Z7251 u34 34) u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1549 u78 78),Z2856,Z3880⟩,⟨⟨Z681,(R (R (R (R Z7589 u34 34) u85 85) u98 98) u104 104),Z681,Z681⟩,(R u101 Z1890 101),(R u57 Z3112 57),Z5196⟩,⟨⟨Z927,(R Z7815 u104 104),Z927,Z927⟩,(R u37 Z2291 37),Z3294,(R Z6609 u104 104)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6999 u34 34) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1383 91),Z2642,Z3613⟩,⟨⟨(R Z507 u78 78),(R (R Z7356 u34 34) u98 98),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u91 Z1596 91),Z2878,(R Z4913 u78 78)⟩,⟨⟨Z739,(R (R (R Z7650 u34 34) u88 88) u98 98),Z739,Z739⟩,(R u37 Z1961 37),Z3174,(R (R Z5424 u22 22) u48 48)⟩,⟨Z995,(R Z2354 u38 38),Z3352,(R (R (R Z6738 u34 34) u68 68) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7096 u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1423 91),(R (R Z2777 u22 22) u38 38),Z3746⟩,⟨⟨Z570,Z7440,Z570,Z570⟩,Z1651,(R u121 Z2941 121),Z5028⟩,⟨⟨Z773,(R (R (R Z7733 u34 34) u98 98) u104 104),Z773,Z773⟩,Z2064,Z3207,Z5661⟩,⟨Z1139,(R Z2407 u48 48),Z3413,(R Z6797 u68 68)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z7148 u104 104),(R Z321 u8 8),(R Z321 u8 8)⟩,(R Z1499 u85 85),Z2828,Z3817⟩,⟨⟨Z643,(R (R Z7493 u85 85) u104 104),Z643,Z643⟩,(R u36 Z1824 36),(R u121 Z2982 121),(R (R Z5093 u22 22) u78 78)⟩,⟨⟨(R u1 Z836 1),(R Z7773 u104 104),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2170,Z3259,(R Z6140 u104 104)⟩,⟨Z1194,(R (R Z2482 u104 104) u108 108),Z3473,(R (R (R (R Z6840 u34 34) u68 68) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6924 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1345,(R Z2588 u98 98),Z3551⟩,⟨⟨(R u65 Z450 65),(R Z7266 u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1554 27),Z2862,Z3885⟩,⟨⟨Z685,(R (R (R Z7596 u34 34) u85 85) u98 98),Z685,Z685⟩,(R u101 Z1895 101),(R u121 Z3137 121),Z5328⟩,⟨Z933,(R u101 Z2311 101),Z3304,(R Z6617 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7011 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1388 91),Z2700,Z3663⟩,⟨⟨Z512,Z7367,Z512,Z512⟩,Z1606,Z2890,(R Z4930 u48 48)⟩,⟨⟨Z753,(R (R Z7665 u88 88) u104 104),Z753,Z753⟩,(R u37 Z1971 37),Z3187,(R Z5443 u22 22)⟩,⟨Z1008,Z2361,Z3372,(R (R Z6756 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1427 91),Z2788,Z3754⟩,⟨⟨(R u44 Z583 44),(R (R Z7448 u34 34) u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2951 57),(R Z5071 u78 78)⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u121 Z2102 121),Z3211,(R Z5847 u48 48)⟩,⟨(R (R Z1143 u85 85) u88 88),Z2420,Z3441,(R (R Z6807 u68 68) u85 85)⟩⟩,⟨⟨⟨(R u72 Z331 72),Z7165,(R u72 Z331 72),(R u72 Z331 72)⟩,Z1504,Z2833,Z3825⟩,⟨⟨(R Z668 u78 78),(R (R (R Z7523 u34 34) u98 98) u104 104),(R Z668 u78 78),(R Z668 u78 78)⟩,(R u44 (R u36 Z1835 36) 44),(R u121 (R u91 Z3029 91) 121),(R (R Z5101 u22 22) u78 78)⟩,⟨⟨(R u65 Z866 65),Z7794,(R u65 Z866 65),(R u65 Z866 65)⟩,Z2214,Z3264,(R (R Z6310 u34 34) u98 98)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2488,Z3491,(R (R (R Z6845 u34 34) u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6857 u68 68) u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1227 u8 8) u22 22),Z2541,Z3519⟩,⟨⟨(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104),(R Z7207 u104 104),(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104)⟩,Z1516,Z2841,Z3854⟩,⟨⟨Z674,(R Z7541 u104 104),Z674,Z674⟩,(R u37 Z1880 37),Z3089,(R Z5140 u78 78)⟩,⟨⟨(R Z904 u22 22),(R Z7806 u104 104),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u44 Z2233 44),Z3279,(R (R Z6534 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6963 u85 85) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1356,Z2616,Z3575⟩,⟨⟨Z481,(R (R Z7297 u34 34) u98 98),Z481,Z481⟩,(R u27 Z1572 27),Z2869,(R Z4175 u78 78)⟩,⟨⟨Z690,(R (R Z7609 u85 85) u104 104),Z690,Z690⟩,(R u101 Z1939 101),(R u121 Z3149 121),(R Z5366 u48 48)⟩,⟨(R u91 Z964 91),(R u101 Z2322 101),Z3314,(R Z6623 u104 104)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7045 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1395 27),(R u101 Z2732 101),Z3689⟩,⟨⟨(R u91 Z546 91),(R Z7376 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1622,(R u57 Z2914 57),Z5006⟩,⟨⟨Z759,(R (R (R Z7689 u34 34) u98 98) u104 104),Z759,Z759⟩,(R u101 Z1996 101),Z3198,(R (R Z5490 u22 22) u48 48)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z2380 u78 78),Z3380,(R Z6775 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z7129 u34 34) u98 98) u104 104),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,Z1467,Z2801,Z3786⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z7458,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,Z1791,(R u121 Z2975 121),(R Z5079 u78 78)⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R (R Z7747 u34 34) u98 98) u104 104),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,(R u44 Z2130 44),Z3240,(R (R (R Z5992 u34 34) u68 68) u98 98)⟩,⟨Z1149,Z2432,Z3456,(R (R (R (R Z6819 u34 34) u68 68) u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6861 u68 68) u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 (R u91 Z1293 91) 121),Z2568,Z3525⟩,⟨⟨Z406,(R Z7234 u88 88),Z406,Z406⟩,Z1535,Z2853,Z3868⟩,⟨⟨Z678,(R (R (R Z7570 u85 85) u88 88) u104 104),Z678,Z678⟩,(R u37 Z1885 37),(R Z3101 u108 108),(R Z5161 u78 78)⟩,⟨⟨Z910,(R Z7810 u104 104),Z910,Z910⟩,(R u37 Z2285 37),Z3291,(R (R (R Z6540 u34 34) u98 98) u104 104)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6995 u34 34) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1379 91),Z2627,Z3598⟩,⟨⟨Z489,(R (R Z7343 u34 34) u98 98),Z489,Z489⟩,(R u91 Z1590 91),Z2875,(R Z4905 u78 78)⟩,⟨⟨Z728,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z728,Z728⟩,Z1958,Z3169,(R Z5401 u48 48)⟩,⟨(R u91 Z980 91),(R (R Z2350 u38 38) u48 48),Z3326,(R Z6734 u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7082 u85 85),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1402 27),Z2753,Z3742⟩,⟨⟨(R u91 Z558 91),(R (R Z7415 u85 85) u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1642,(R u121 Z2933 121),Z5025⟩,⟨⟨Z765,(R (R Z7696 u34 34) u98 98),Z765,Z765⟩,(R u101 Z2000 101),Z3203,(R Z5568 u48 48)⟩,⟨(R Z1066 u22 22),(R Z2403 u48 48),Z3386,(R (R Z6794 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z7136 u34 34) u98 98),(R u72 Z289 72),(R u72 Z289 72)⟩,(R Z1494 u85 85),Z2805,Z3813⟩,⟨⟨Z639,(R Z7466 u104 104),Z639,Z639⟩,(R Z1814 u100 100),(R u121 Z2979 121),(R (R Z5089 u22 22) u78 78)⟩,⟨⟨(R u72 Z820 72),(R (R Z7761 u34 34) u98 98),(R u72 Z820 72),(R u72 Z820 72)⟩,(R (R Z2165 u98 98) u108 108),Z3251,(R (R Z6000 u68 68) u104 104)⟩,⟨Z1164,Z2465,Z3470,(R (R Z6831 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6881 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1324,Z2580,Z3547⟩,⟨⟨(R u65 Z437 65),(R (R Z7253 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1550 u78 78),Z2857,Z3881⟩,⟨⟨Z682,(R (R (R Z7592 u34 34) u85 85) u98 98),Z682,Z682⟩,(R u101 Z1891 101),(R u57 Z3118 57),Z5231⟩,⟨⟨Z930,(R Z7816 u104 104),Z930,Z930⟩,(R u101 Z2304 101),Z3297,(R Z6610 u104 104)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7000 u34 34) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1384 91),Z2647,Z3614⟩,⟨⟨(R Z508 u78 78),(R (R Z7360 u34 34) u98 98),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u91 Z1597 91),Z2879,(R (R Z4914 u48 48) u78 78)⟩,⟨⟨Z749,(R (R (R Z7651 u34 34) u88 88) u98 98),Z749,Z749⟩,(R u37 Z1962 37),Z3178,(R Z5431 u22 22)⟩,⟨Z1001,(R (R Z2355 u38 38) u48 48),Z3353,(R (R Z6740 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1424 91),(R (R Z2778 u22 22) u38 38),Z3747⟩,⟨⟨Z576,(R (R Z7444 u34 34) u98 98),Z576,Z576⟩,(R Z1653 u88 88),(R u121 Z2942 121),(R Z5041 u48 48)⟩,⟨⟨Z775,(R (R Z7736 u34 34) u98 98),Z775,Z775⟩,(R u121 Z2093 121),Z3208,(R Z5734 u48 48)⟩,⟨Z1140,Z2409,Z3415,(R (R Z6798 u68 68) u104 104)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z7149 u104 104),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1500,Z2829,Z3820⟩,⟨⟨Z644,(R (R (R Z7502 u34 34) u88 88) u98 98),Z644,Z644⟩,(R u36 Z1825 36),(R u57 (R u27 Z3003 27) 57),(R (R (R Z5095 u22 22) u48 48) u78 78)⟩,⟨⟨(R u1 Z842 1),(R Z7774 u104 104),(R u1 Z842 1),(R u1 Z842 1)⟩,(R u44 Z2175 44),Z3260,(R (R Z6194 u34 34) u98 98)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z2483 u104 104) u108 108),Z3475,(R (R (R Z6842 u34 34) u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6938 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1347,(R Z2590 u98 98),Z3564⟩,⟨⟨Z455,(R Z7267 u104 104),Z455,Z455⟩,(R u27 Z1560 27),Z2863,Z3888⟩,⟨⟨Z686,(R (R Z7597 u85 85) u104 104),Z686,Z686⟩,(R u101 Z1896 101),(R u121 Z3138 121),(R Z5345 u48 48)⟩,⟨Z934,(R u101 Z2313 101),Z3307,(R Z6618 u104 104)⟩⟩,⟨⟨⟨Z88,(R Z7012 u104 104),Z88,Z88⟩,(R u91 Z1389 91),(R u37 Z2703 37),Z3665⟩,⟨⟨(R u27 Z518 27),(R Z7371 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1608,Z2896,Z4946⟩,⟨⟨Z754,(R Z7674 u88 88),Z754,Z754⟩,(R u37 Z1972 37),Z3188,(R (R Z5447 u22 22) u48 48)⟩,⟨Z1019,Z2376,Z3373,(R Z6765 u68 68)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z7110 u88 88) u104 104),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1428 91),Z2794,Z3756⟩,⟨⟨(R Z612 u68 68),(R (R Z7449 u34 34) u98 98),(R Z612 u68 68),(R Z612 u68 68)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2953 57),(R (R Z5073 u22 22) u78 78)⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R (R Z7743 u34 34) u98 98) u104 104),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,(R u121 Z2106 121),Z3219,(R Z5848 u48 48)⟩,⟨(R (R Z1144 u85 85) u88 88),Z2421,Z3443,(R (R (R (R Z6808 u34 34) u68 68) u85 85) u98 98)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z7178 u34 34) u98 98),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1506,Z2834,Z3830⟩,⟨⟨(R Z669 u78 78),(R (R Z7526 u34 34) u98 98),(R Z669 u78 78),(R Z669 u78 78)⟩,(R u44 (R u36 Z1836 36) 44),(R u121 (R u91 Z3038 91) 121),(R Z5111 u78 78)⟩,⟨⟨(R u65 Z872 65),Z7795,(R u65 Z872 65),(R u65 Z872 65)⟩,(R Z2219 u108 108),Z3268,(R Z6318 u104 104)⟩,⟨Z1210,(R u57 Z2490 57),Z3493,(R (R (R Z6846 u34 34) u68 68) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17658 ok17658)
