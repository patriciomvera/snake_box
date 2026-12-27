import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s41164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980385985) (lf 999920069864292394) (lf 57349)) (node (lf 95119098552453) (lf 954865384912748602) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421873) (lf 7896044225443127574568) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394278) (lf 6493920523659648335884) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 147336437276676) (lf 3375413) (lf 129757942218856) (lf 147336437276676)) (node (lf 130304812884109) (lf 102265185058846) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731143) (lf 8486457139288823463994) (lf 7449731143) (lf 7449731143)) (node (lf 130307900350637) (lf 8781650055176219508748) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 2214797335) (lf 3309935) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 125358553464916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 98416223141908) (lf 8120967193) (lf 8120967193)) (node (lf 16175177905) (lf 8560009907512451268628) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375596047) (lf 17047249022) (lf 6375596047) (lf 6375596047)) (node (lf 137451571470514) (lf 7822203199355556839452) (lf 137451571470514) (lf 137451571470514)) (node (lf 1144037465621479638) (lf 16577511494) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8523833403) (lf 8191246169420499304480) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1138823) (lf 3383707) (lf 8117504237917893689392) (lf 1138823)) (node (lf 11342766243) (lf 1117009265149542484) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 9150620980841263448104) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584161893) (lf 8707583855704349605900) (lf 7584161893) (lf 7584161893))) (node (node (lf 95667109314694) (lf 3277117) (lf 8560280156475442823248) (lf 95667109314694)) (node (lf 97318524477583) (lf 126455112319016) (lf 97318524477583) (lf 97318524477583)) (node (lf 102157552558725185994768402) (lf 8855446079352376918102) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826572574827) (lf 90169483231246) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1270064576834273298) (lf 3375485) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 466983) (lf 136355548954736) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 1044933530578911264) (lf 16846151899) (lf 16846151899)) (node (lf 2023651) (lf 120956211920916) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749209) (lf 783712106397941788) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665325) (lf 7822284264148849655836) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025212113) (lf 15839158380) (lf 123710025212113) (lf 123710025212113)) (node (lf 14020088513050675347516) (lf 11006197796) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3293461) (lf 7674737350748855124028) (lf 1220741)) (node (lf 10920940896786848227366) (lf 1080990367493259366) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 663623) (lf 1135009372222488634) (lf 663623) (lf 663623)) (node (lf 136905372803241) (lf 8191147079233580695564) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980840616371656237074) (lf 3260753) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446959) (lf 98967723868206) (lf 62126769446959) (lf 62126769446959)) (node (lf 120960574963860) (lf 135799081615372) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773452463) (lf 7674692289463813898254) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537319477261) (lf 13087522846) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023575) (lf 8265105198911463276568) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 417834) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566549) (lf 792721498568998944) (lf 8389566549) (lf 8389566549))) (node (node (lf 123708011454623) (lf 1008893187278503966) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298010295745849426076) (lf 9150666010240467468316) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8634112179769926238370) (lf 1112519963132674118) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104127525053) (lf 7674737337554715590692) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 122059079008326) (lf 13355901063)) (node (lf 15637881001) (lf 98966515908636) (lf 15637881001) (lf 15637881001)) (node (lf 1925339) (lf 7084387489496965791790) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 7674737324360576057356) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 125356405981236) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885333) (lf 98415820488718) (lf 8120885333) (lf 8120885333)) (node (lf 62129454063665) (lf 8781541969884674048014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121508719730829) (lf 14362435670) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 7822176177757792567324) (lf 12953526441) (lf 12953526441)) (node (lf 53332689936415) (lf 990890336124108848) (lf 53332689936415) (lf 53332689936415)) (node (lf 1040503) (lf 7305757417884556427296) (lf 1040503) (lf 1040503))) (node (node (lf 15235063971) (lf 125357413204068) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 1008900885806055464) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 1071977665580089436) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9408965512754617893054) (lf 14764703786) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155655) (lf 16175079617) (lf 1071978764487606314) (lf 155655)) (node (lf 125906229502117) (lf 1144021520219095098) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 9371783751342576058408) (lf 12953575601) (lf 12953575601)) (node (lf 1908841) (lf 8117234002149041668108) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 3522869) (lf 8191291226307494019142) (lf 918828892453707914)) (node (lf 1062952877965025420) (lf 123155906297886) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731087) (lf 8265096213702441074752) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091565) (lf 81373390077966) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893333) (lf 3359091) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376104027) (lf 16577101844) (lf 6376104027) (lf 6376104027)) (node (lf 132506789224625) (lf 792714901499232276) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 122606352326799) (lf 954870333587488792) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222026781) (lf 9150368772665060474908) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915530088606) (lf 16577593424) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16980599003) (lf 8117504229121800667168) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204363) (lf 3260685) (lf 8560280138883256778800) (lf 1204363)) (node (lf 11745419427) (lf 1035945575126450262) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 9372080988917983051816) (lf 811075) (lf 811075)) (node (lf 7047258153) (lf 7674584201973245181964) (lf 7047258153) (lf 7047258153))) (node (node (lf 172051) (lf 3408193) (lf 8707863116264642429008) (lf 172051)) (node (lf 131403519221903) (lf 12081004596) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 9372026976508780085344) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 936826793187688462) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214830093) (lf 3539325) (lf 2214830093) (lf 2214830093)) (node (lf 1564857) (lf 7822122132363240767512) (lf 1564857) (lf 1564857)) (node (lf 68725718605853) (lf 11006271524) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056403) (lf 130851816718356) (lf 2056403) (lf 2056403))) (node (node (lf 53330676293661) (lf 1008892087766876188) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138605) (lf 9150539909450900865052) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025113761) (lf 936857579513495603) (lf 123710025113761) (lf 123710025113761)) (node (lf 16980599005) (lf 7305703376888051138596) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11074183301) (lf 3244315) (lf 8707755018878469062716) (lf 11074183301)) (node (lf 11879653543) (lf 11543969816) (lf 11879653543) (lf 11879653543)) (node (lf 745551) (lf 1117009267364134996) (lf 745551) (lf 745551)) (node (lf 1117020816129425576) (lf 7674692288364302270476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321931657363) (lf 3227993) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369155862660497448) (lf 117659421818926) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1761367) (lf 12013633548) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 8781496933888400261134) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 51129237020685) (lf 1597612) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639465) (lf 774706007795548188) (lf 3825639465) (lf 3825639465)) (node (lf 121510330736797) (lf 108863664209962) (lf 121510330736797) (lf 121510330736797)) (node (lf 7852433461) (lf 936836688792338464) (lf 7852433461) (lf 7852433461))) (node (node (lf 123708011454617) (lf 1080950779504255006) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592303) (lf 783720903766032414) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520101) (lf 1112511167710609488) (lf 59930162520101) (lf 59930162520101)) (node (lf 14093884496544902529118) (lf 8191345250811324891172) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 92369178378372) (lf 3162411) (lf 120960238452816) (lf 92369178378372)) (node (lf 1342130966965370923) (lf 117658213859356) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14832771277) (lf 8855446057362144362542) (lf 14832771277) (lf 14832771277)) (node (lf 16846282987) (lf 8781541968785162420236) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309060) (lf 3424615) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564863656) (lf 116560715481146) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510272537) (lf 12013649934) (lf 6510272537) (lf 6510272537)) (node (lf 132507192107217) (lf 8781587005880947834894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282853224588) (lf 15033983072) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622825) (lf 8855193845887406506012) (lf 16711622825) (lf 16711622825)) (node (lf 69825364353055) (lf 16577429564) (lf 69825364353055) (lf 69825364353055)) (node (lf 2023655) (lf 8560136014899087638560) (lf 2023655) (lf 2023655))) (node (node (lf 55528088969221) (lf 954858784151855150) (lf 55528088969221) (lf 55528088969221)) (node (lf 17114325167) (lf 6641611585233067819048) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1071986461069115443) (lf 1892455) (lf 1892455)) (node (lf 17114833089) (lf 15972810794) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 548883) (lf 1144052859925168320) (lf 8191201142220318539824) (lf 548883)) (node (lf 8412490009117514285188) (lf 1080971125838446656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 9371810772940340330536) (lf 12953559225) (lf 12953559225)) (node (lf 57731273498665) (lf 6493974566855176880140) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1215997190170861574) (lf 3473719) (lf 8191345269503022563398) (lf 1215997190170861574)) (node (lf 26941189349391) (lf 138549069316126) (lf 26941189349391) (lf 26941189349391)) (node (lf 7584096337) (lf 8412679184486756958292) (lf 7584096337) (lf 7584096337)) (node (lf 139104127393965) (lf 6493974567954688507918) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416393365) (lf 3252619) (lf 12416393365) (lf 12416393365)) (node (lf 134702859460757) (lf 126458870415456) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255168603) (lf 10737836064) (lf 8255168603) (lf 8255168603)) (node (lf 1007715) (lf 96766955749396) (lf 1007715) (lf 1007715))) (node (node (lf 855771900802154638) (lf 1008913529116033048) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860061) (lf 7084360458003596869660) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051105) (lf 16577691740) (lf 53332690051105) (lf 53332690051105)) (node (lf 16846250171) (lf 8191345248612301635616) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3211535) (lf 8781695110963702595632) (lf 1597587)) (node (lf 15503515783) (lf 1080987063388209219) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 1080959579624177710) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 891789696731267084) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161191059) (lf 3162439) (lf 8781650099156684619868) (lf 14161191059)) (node (lf 1071961176731410598) (lf 14362706006) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820755) (lf 9150666050922397696102) (lf 6241820755) (lf 6241820755)) (node (lf 110621361578709332567638062) (lf 96766553096206) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (node (lf 1564851) (lf 954857689203769368) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 891811143516471332) (lf 68725718556701) (lf 68725718556701)) (node (lf 1728691) (lf 8781541973183208931348) (lf 1728691) (lf 1728691))) (node (node (lf 10625756967207516225564) (lf 1116999920441557020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103915996946589) (lf 9371909845535072895004) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101304993) (lf 990900781685899334) (lf 15101304993) (lf 15101304993)) (node (lf 16980549869) (lf 8117414159328276348964) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764852231) (lf 3178785) (lf 8560226102284798001212) (lf 4764852231)) (node (lf 11879653541) (lf 123155503644696) (lf 11879653541) (lf 11879653541)) (node (lf 876635) (lf 1117015864433901664) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 8781496932788888633356) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 131953073193006) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 936847138179645452) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946257) (lf 122055320911886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 103914654638229) (lf 12080734260) (lf 103914654638229) (lf 103914654638229)) (node (lf 8120705081) (lf 7895918118056491204636) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344028) (lf 135804584968234) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712114357) (lf 96767761055776) (lf 16712114357) (lf 16712114357))) (node (node (lf 1008911880453079196) (lf 864783491928686632) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 8265096195010743402526) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170596) (lf 1062963869255565392) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 17114816751) (lf 936845484885409834) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11275534470) (lf 3309867) (lf 130855843250256) (lf 11275534470)) (node (lf 97318390243469) (lf 131951865233436) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 8855301945472603127860) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930661) (lf 8707800028486463782924) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429659287) (lf 3244397) (lf 14429659287) (lf 14429659287)) (node (lf 417827) (lf 136351925076026) (lf 417827) (lf 417827)) (node (lf 794709) (lf 1112497969141694478) (lf 794709) (lf 794709)) (node (lf 132507192074417) (lf 8781650056275731136526) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214846487) (lf 16107266160) (lf 2214846487) (lf 2214846487)) (node (lf 4094124075) (lf 837764099160358940) (lf 4094124075) (lf 4094124075)) (node (lf 105785658228184424395685918) (lf 1112503469786923068) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16712114409) (lf 114359947362336) (lf 16712114409) (lf 16712114409))) (node (node (lf 10773348927598900822020) (lf 1116988374428614702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356162593) (lf 6862999535715749363752) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 6493893502061884063756) (lf 131407277777123) (lf 131407277777123)) (node (lf 17114734817) (lf 1044943972181000234) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 122057602613296) (lf 1138821)) (node (lf 1368103) (lf 1008922874092453972) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 8486529186987256873000) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032807) (lf 7674566187574735667212) (lf 8121032807) (lf 8121032807))) (node (node (lf 9961593105864873598982) (lf 3440955) (lf 8707863110767084290118) (lf 9961593105864873598982)) (node (lf 25841409253391) (lf 102265856147496) (lf 25841409253391) (lf 25841409253391)) (node (lf 15034097868) (lf 9150593983432754987092) (lf 15034097868) (lf 15034097868)) (node (lf 9298240007368015970476) (lf 7674566188674247294990) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6107389981) (lf 3449251) (lf 6107389981) (lf 6107389981)) (node (lf 9002857885867424759956) (lf 139653010145376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967087323) (lf 891811143248035872) (lf 14967087323) (lf 14967087323)) (node (lf 2007267) (lf 7305757411287486660628) (lf 2007267) (lf 2007267))) (node (node (lf 8191210140627843072142) (lf 1116999920173121560) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658630518499585720348) (lf 7822257242551085383708) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510321745) (lf 15570108467) (lf 6510321745) (lf 6510321745)) (node (lf 68727732019293) (lf 8560289137286418513952) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 122058407919676) (lf 1409392645)) (node (lf 57727649128485) (lf 1035953271707844708) (lf 57727649128485) (lf 57727649128485)) (node (lf 126458200121538) (lf 1135006073687605300) (lf 126458200121538) (lf 126458200121538)) (node (lf 132506789404841) (lf 6936768482219049484300) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004497941) (lf 3293515) (lf 8781713150650979549278) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 16107536496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 806225706555179020) (lf 7852433429) (lf 7852433429)) (node (lf 140203907735783) (lf 8191147080333092323342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6241624093) (lf 10470121500) (lf 6241624093) (lf 6241624093)) (node (lf 1564823) (lf 7896161310237346398232) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 999897534573559844) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131109) (lf 8707854076080038838292) (lf 8121131109) (lf 8121131109))) (node (node (lf 106113677910173) (lf 810734803673841694) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 9371954881531346681884) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 1112516664597741638) (lf 15504023779) (lf 15504023779)) (node (lf 16980484285) (lf 122056797306916) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1630343) (lf 3326241) (lf 8560280145480326545468) (lf 1630343)) (node (lf 15637749925) (lf 86871887822876) (lf 15637749925) (lf 15637749925)) (node (lf 1925325) (lf 1117019162968784998) (lf 1925325) (lf 1925325)) (node (lf 7449960547) (lf 122055186694156) (lf 7449960547) (lf 7449960547))) (node (node (lf 99516071190661) (lf 3211615) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766697) (lf 102266661453876) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553853078) (lf 1044933529236733964) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 62129856716849) (lf 7674737325460087685134) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121508719763613) (lf 12886040640) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526453) (lf 774711505353768988) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 12013928496) (lf 1826911) (lf 1826911)) (node (lf 16443547861) (lf 8191147090228696973344) (lf 16443547861) (lf 16443547861))) (node (node (lf 2885984291) (lf 1116985075893731368) (lf 2885984291) (lf 2885984291)) (node (lf 12953575611) (lf 783720904437121064) (lf 12953575611) (lf 12953575611)) (node (lf 134706081112293) (lf 1062970470351863900) (lf 134706081112293) (lf 134706081112293)) (node (lf 17114587327) (lf 891816085010481194) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1155085) (lf 3211569) (lf 130856648556636) (lf 1155085)) (node (lf 130304007577741) (lf 92369580261406) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 9298239976024551850036) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441600868452) (lf 8707854071681992327180) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 14429708439) (lf 3162479) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 131954281152576) (lf 1466531) (lf 1466531)) (node (lf 696345) (lf 999897533097164814) (lf 696345) (lf 696345)) (node (lf 16175177961) (lf 87970862596116) (lf 16175177961) (lf 16175177961))) (node (node (lf 18144022421519) (lf 16644595832) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001528627387) (lf 1080958479038808092) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862815) (lf 1071960077420576828) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056315) (lf 129753110380576) (lf 2056315) (lf 2056315))) (node (node (lf 125905424130211) (lf 963877534721294388) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806208975238779568160) (lf 9297969753449839362088) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 128108608413863) (lf 7674485122781442850828) (lf 128108608413863) (lf 128108608413863)) (node (lf 16980582625) (lf 999913472794427434) (lf 16980582625) (lf 16980582625)))))) (node (node (node (node (node (lf 155653) (lf 16712081633) (lf 1062970465587003434) (lf 155653)) (node (lf 125905692598437) (lf 954870335869190202) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 8264979106917989695528) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076843046387410583718) (lf 6936642381429482881036) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 774704907278172292) (lf 3391797) (lf 130857453863016) (lf 774704907278172292)) (node (lf 846773498580074636) (lf 105563719991326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302181903) (lf 9150539925943575281722) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 8707908114877520871436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214797333) (lf 3342703) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 131955623329876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 991257) (lf 806241100255068180) (lf 991257) (lf 991257)) (node (lf 132507057660081) (lf 8781370836397368541204) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357582479) (lf 711652313336627224) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451705688242) (lf 8264925057125391384604) (lf 137451705688242) (lf 137451705688242)) (node (lf 1008928926708973726) (lf 13959299123) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8255266875) (lf 8560181050895361425440) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1204359) (lf 3178765) (lf 8191291214212866113584) (lf 1204359)) (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 9150666016837537234984) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 8781370831999322030092) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95668115988618) (lf 3309885) (lf 8707854109065387671632) (lf 95668115988618)) (node (lf 131403519221927) (lf 131952670539816) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 9150593984532266614870) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929839) (lf 7674584203072756809742) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1270064576834289682) (lf 3391869) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 516135) (lf 138554572243056) (lf 516135) (lf 516135)) (node (lf 1126021967399051474) (lf 1062947929088426016) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2023635) (lf 122055723565076) (lf 2023635) (lf 2023635))) (node (node (lf 53328528793625) (lf 864776894858919964) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399599773) (lf 9298023790048298139676) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321437) (lf 16577822828) (lf 15101321437) (lf 15101321437)) (node (lf 14020088513050675216444) (lf 891802890870800420) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1351813) (lf 3326229) (lf 8117459208518689669180) (lf 1351813)) (node (lf 10920940896786848227364) (lf 1117019164512288870) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7047094343) (lf 1080969475228827712) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621465828) (lf 8781442889593360089100) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 83418980840614172431630340) (lf 3293521) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62126769446953) (lf 102266258800686) (lf 62126769446953) (lf 62126769446953)) (node (lf 134154714497172) (lf 806241099718197260) (lf 134154714497172) (lf 134154714497172)) (node (lf 1144046262788374758) (lf 8117414147233648443406) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 51129505521677) (lf 11275427880) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 9150548914451132366872) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890863261) (lf 1466410) (lf 123709890863261) (lf 123709890863261)) (node (lf 8389566517) (lf 846764694902751264) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677893785) (lf 1008893184392585246) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 9298275991627431346204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 990906273405468723) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 8117459195324550135844) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 127556637229126) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 102265050841116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794187) (lf 8265096203806836424750) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 8117459182130410602508) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230220957885309074) (lf 3539301) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8855301943827497320616) (lf 131953475846196) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167513) (lf 806241099852414990) (lf 5839167513) (lf 5839167513)) (node (lf 13577312605488510992432) (lf 8117504219226196017166) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 846764701413179532) (lf 14362894422) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953526425) (lf 8264898035527627112476) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 1071955129416925232) (lf 69825498701855) (lf 69825498701855)) (node (lf 974951) (lf 7674692299359418548256) (lf 974951) (lf 974951))) (node (node (lf 1017911383462019235) (lf 131954482970736) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325087) (lf 1026915284315570216) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 1071978769118249054) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 17114833145) (lf 14898937898) (lf 17114833145) (lf 17114833145))))) (node (node (node (node (lf 286727) (lf 1144052860462170336) (lf 1071984262045827114) (lf 286727)) (node (lf 125906229436549) (lf 963875882702389312) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575585) (lf 8265006128515753967656) (lf 12953575585) (lf 12953575585)) (node (lf 62129454243941) (lf 8559955859918876213260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980775231620) (lf 3359031) (lf 8560226107782356140102) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 125354929586206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 7305577264003856629774) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805780631) (lf 3391859) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255152219) (lf 990890334245060628) (lf 8255152219) (lf 8255152219)) (node (lf 16174948529) (lf 9932455956) (lf 16174948529) (lf 16174948529))) (node (node (lf 122608365609119) (lf 963853892469833752) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311931) (lf 9297942725255005323292) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 14764703795) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 8191291205416773091360) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 3293453) (lf 8707854091473201627184) (lf 1335435)) (node (lf 15503515811) (lf 1080981571400237142) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 810743601981456430) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 8191093036038052151308) (lf 8121098345) (lf 8121098345))) (node (node (lf 188435) (lf 3440961) (lf 8781650092559614853200) (lf 188435)) (node (lf 131403384938639) (lf 12483657786) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 8855473108646722584676) (lf 14698569875) (lf 14698569875)) (node (lf 69826438291503) (lf 990869989521440782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4093911069) (lf 3359103) (lf 4093911069) (lf 4093911069)) (node (lf 1515687) (lf 6420178589958019465240) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 12013830180) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056371) (lf 7674737328758622568468) (lf 2056371) (lf 2056371))) (node (node (lf 53330676293657) (lf 1008892084880957468) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 9298113862040845713436) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321377) (lf 936857586157355078) (lf 15101321377) (lf 15101321377)) (node (lf 16980598973) (lf 7674638258362913259556) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1105927) (lf 3277083) (lf 8781541995173441486908) (lf 1105927)) (node (lf 128104984289447) (lf 95667712540696) (lf 128104984289447) (lf 128104984289447)) (node (lf 876623) (lf 1008923975818674262) (lf 876623) (lf 876623)) (node (lf 1117024664621465768) (lf 8117414146134136815628) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 99516071190675) (lf 3178845) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369155863667154990) (lf 123156980039726) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6376054855) (lf 16577036300) (lf 6376054855) (lf 6376054855)) (node (lf 1144045712696983726) (lf 108861181181966) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51131384569877) (lf 11678081070) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639541) (lf 6420178592157042720796) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 114361222430762) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980582645) (lf 990879885126090784) (lf 16980582645) (lf 16980582645))) (node (node (lf 864779649745649816) (lf 1116979578335592478) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592287) (lf 963864888861179934) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 1044949474772582480) (lf 59930430971941) (lf 59930430971941)) (node (lf 14093884496544902529086) (lf 8707854084876131860516) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10201645188) (lf 3195179) (lf 122059750096976) (lf 10201645188)) (node (lf 1342130966965346338) (lf 123155772080156) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15906513101) (lf 8264979113515059462196) (lf 15906513101) (lf 15906513101)) (node (lf 1126030764565946594) (lf 8117504218126684389388) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10268893331) (lf 3457383) (lf 10268893331) (lf 10268893331)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 991319) (lf 9530433550) (lf 991319) (lf 991319)) (node (lf 132507192107185) (lf 8560280120191559106574) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990895282651824268) (lf 15301959780) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16711622809) (lf 9150341751067296202780) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 891816092325429308) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2023639) (lf 8707709967489032486944) (lf 2023639) (lf 2023639))) (node (node (lf 10773132748219717271556) (lf 1008901983371526190) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325151) (lf 6862972514117985091624) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 1071986465699643500) (lf 61029942616135) (lf 61029942616135)) (node (lf 17114800369) (lf 936857579513495594) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 548899) (lf 1144050660901912768) (lf 108863462883376) (lf 548899)) (node (lf 8412526037914533249156) (lf 1116998270033264704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557105825) (lf 8412670153098246389800) (lf 106115557105825) (lf 106115557105825)) (node (lf 66528037642343) (lf 6936696424625011425292) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1216014782356905990) (lf 3522871) (lf 8560280150977884684358) (lf 1216014782356905990)) (node (lf 61026184060971) (lf 139648580960286) (lf 61026184060971) (lf 61026184060971)) (node (lf 1513271053890756686) (lf 9150548947436481200212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298240007368016167116) (lf 6936696425724523053070) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12416458905) (lf 3375481) (lf 12416458905) (lf 12416458905)) (node (lf 134702322458773) (lf 131956428636256) (lf 134702322458773) (lf 134702322458773)) (node (lf 778331) (lf 12013797408) (lf 778331) (lf 778331)) (node (lf 111830139851395718072385586) (lf 7674638249566820237332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 999887088878010510) (lf 1035935126880305176) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 35738221977629) (lf 7822230220953321111580) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338129) (lf 14898937907) (lf 6510338129) (lf 6510338129)) (node (lf 16846119099) (lf 8560280130087163756576) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597603) (lf 3260687) (lf 108864268189756) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1117015862219309152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6912925767) (lf 837768498280611892) (lf 6912925767) (lf 6912925767)) (node (lf 136904835916005) (lf 936825693676060684) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3162443) (lf 8707908158857985982556) (lf 14161207443)) (node (lf 1071953480082833550) (lf 15033794656) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5704933397) (lf 98418102820912) (lf 5704933397) (lf 5704933397)) (node (lf 110621361578709332299202606) (lf 7305703364793423233038) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6241361941) (lf 3539327) (lf 6241361941) (lf 6241361941)) (node (lf 1466535) (lf 1008900884732313624) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 936847139790258212) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9224480056518695862450) (lf 8707800032884510294036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756967207516225560) (lf 756691608145297438) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905971885) (lf 8855446047466539712540) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101206689) (lf 1112510067527876678) (lf 15101206689) (lf 15101206689)) (node (lf 16980549853) (lf 108862657576996) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1171591) (lf 3211553) (lf 8707800054874742849596) (lf 1171591)) (node (lf 128104984289445) (lf 125354526933016) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486246157188972610) (lf 1144037462198173792) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7315742819) (lf 108861046964236) (lf 7315742819) (lf 7315742819))) (node (node (lf 86321931657349) (lf 3293533) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783081) (lf 136351119769646) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951430) (lf 990890333708189708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129856946225) (lf 127552879132686) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121506840682645) (lf 13087703092) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825541145) (lf 8264852999531353325596) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811278492) (lf 127555362160682) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549861) (lf 7305703374689027883040) (lf 16980549861) (lf 16980549861))) (node (node (lf 1008911880453079192) (lf 954855489308098600) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 9150539910550412492830) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 1112518864292118608) (lf 130307766132963) (lf 130307766132963)) (node (lf 17114816735) (lf 999895880608120874) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11275534468) (lf 3326251) (lf 122060555403356) (lf 11275534468)) (node (lf 130304007577765) (lf 136349911810076) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 8265105214304626065460) (lf 15906480269) (lf 15906480269)) (node (lf 1639371844329750628) (lf 8781587004781436207116) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10671546515) (lf 3260781) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 138550948364346) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 936847138313863182) (lf 8120967253) (lf 8120967253)) (node (lf 16175194321) (lf 8781695092272004923406) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214846479) (lf 16107044931) (lf 2214846479) (lf 2214846479)) (node (lf 4228341803) (lf 864785696924631068) (lf 4228341803) (lf 4228341803)) (node (lf 123710025195735) (lf 990895284127760444) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712114361) (lf 120957017227296) (lf 16712114361) (lf 16712114361))) (node (node (lf 10773348927599102173188) (lf 878304193998700596) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 35738222010401) (lf 7084360464600666636328) (lf 35738222010401) (lf 35738222010401)) (node (lf 128108608643271) (lf 6936615359831718608908) (lf 128108608643271) (lf 128108608643271)) (node (lf 17114734785) (lf 1062958370958917674) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 127555160834096) (lf 1204357)) (node (lf 3154452519) (lf 1008922877850550356) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 8855464068462118993960) (lf 12953526449) (lf 12953526449)) (node (lf 66527500754985) (lf 8117288045344570212364) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96217938911367) (lf 3522875) (lf 8781650087062056714310) (lf 96217938911367)) (node (lf 34637770743823) (lf 105564391079976) (lf 34637770743823) (lf 34637770743823)) (node (lf 16107839692) (lf 8486529211176512684116) (lf 16107839692) (lf 16107839692)) (node (lf 9298226494919463764140) (lf 8117288046444081840142) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1270046982769180690) (lf 3473785) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 9002839869819446395028) (lf 126459138850916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853203) (lf 936847139521822752) (lf 14832853203) (lf 14832853203)) (node (lf 2007251) (lf 8117414150532183326740) (lf 2007251) (lf 2007251))) (node (node (lf 999903581552427150) (lf 756690508633669660) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11658900736126696767516) (lf 8264979100320919928860) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6510321697) (lf 15570722920) (lf 6510321697) (lf 6510321697)) (node (lf 68727329366109) (lf 8707863089876363362336) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 127555966140476) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 1080989262411497539) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117661100425350) (lf 864793394579767354) (lf 117661100425350) (lf 117661100425350)) (node (lf 136904835915945) (lf 96766418878476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801155093) (lf 3342667) (lf 8781713156148537688168) (lf 46732801155093)) (node (lf 1450033) (lf 16644407416) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 806232303625043980) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192058031) (lf 8560081961807954444302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888187405) (lf 13087506460) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023615) (lf 8265096191712208519192) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 1044933530847346724) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121131093) (lf 6936714450018637217824) (lf 8121131093) (lf 8121131093))) (node (node (lf 123705863954589) (lf 837756401438113822) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697964) (lf 8855464061865049227292) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 1062958375723958342) (lf 15772475619) (lf 15772475619)) (node (lf 16980353213) (lf 127554355527716) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 8781650081564498575420) (lf 10134610055)) (node (lf 12416589993) (lf 92369446043676) (lf 12416589993) (lf 12416589993)) (node (lf 1679499) (lf 1144046258291196016) (lf 1679499) (lf 1679499)) (node (lf 7449960491) (lf 127552744914956) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 3277151) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833321) (lf 105565196386356) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798001593970114710) (lf 1071955127001006092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129722695761) (lf 8117459183229922230286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622761) (lf 6641584557038233780252) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034719) (lf 16577331248) (lf 53332690034719) (lf 53332690034719)) (node (lf 16443547829) (lf 8707655924293503942688) (lf 16443547829) (lf 16443547829))) (node (node (lf 2886000675) (lf 1116985074618228776) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 810742502201393192) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 1112518865097424988) (lf 130307766132901) (lf 130307766132901)) (node (lf 140204578824415) (lf 1071960072789655594) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 147336437276676) (lf 3260721) (lf 127558247841886) (lf 147336437276676)) (node (lf 103915460010125) (lf 11544018974) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 8265006138411358617658) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 8781641047976964751372) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429642887) (lf 3211631) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 138551351017536) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 1044933529370951694) (lf 8120868889) (lf 8120868889)) (node (lf 132507057856721) (lf 7305631310497920057364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52229017165839) (lf 16912572540) (lf 52229017165839) (lf 52229017165839)) (node (lf 104466222637234) (lf 1116987276057837596) (lf 104466222637234) (lf 104466222637234)) (node (lf 140202699612375) (lf 13288128563) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849851) (lf 130852622024736) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517413499043) (lf 1008905281906409524) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238779502624) (lf 9371756729744811786280) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 131407143526599) (lf 8117206980551277395980) (lf 131407143526599) (lf 131407143526599)) (node (lf 16980582593) (lf 1044949469739221034) (lf 16980582593) (lf 16980582593)))))) (node (node (node (node (node (lf 286725) (lf 16712081601) (lf 1071977664975962154) (lf 286725)) (node (lf 125906229469349) (lf 1008908580441292858) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575613) (lf 9150422822457658785832) (lf 12953575613) (lf 12953575613)) (node (lf 9076870068535266164902) (lf 81373255860236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 3424565) (lf 130857722298476) (lf 918820095354028164)) (node (lf 1062952877965025444) (lf 116558836432926) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449862223) (lf 9298167921729048674362) (lf 7449862223) (lf 7449862223)) (node (lf 132507057823949) (lf 8781713105571002810380) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825475609) (lf 3441009) (lf 3825475609) (lf 3825475609)) (node (lf 93091568007182266614972436) (lf 136353669906516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900407449786155032) (lf 846775146168942612) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16175145169) (lf 90169885884436) (lf 16175145169) (lf 16175145169))) (node (node (lf 122606352326807) (lf 783709907374686232) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548349) (lf 8412499009715336232988) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479582) (lf 13960110160) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114833147) (lf 8707755003485306273824) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335431) (lf 3195149) (lf 8781587024572645507120) (lf 1335431)) (node (lf 11342766215) (lf 1008923973604081750) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 9298275998224501112872) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 6936714439023520940044) (lf 8121032805) (lf 8121032805))) (node (node (lf 783713206178758790) (lf 3350935) (lf 8781641085360360095824) (lf 783713206178758790)) (node (lf 105015240155279) (lf 136350717116456) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 8855464099248444571744) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574823) (lf 9529802766) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 139654083887216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 98417296883748) (lf 1810525) (lf 1810525)) (node (lf 2023603) (lf 127553281785876) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293663) (lf 954848892238331932) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021037) (lf 8265096193911231774748) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212065) (lf 15973376110) (lf 123710025212065) (lf 123710025212065)) (node (lf 14020088509751603462204) (lf 936838887815594020) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10000375941) (lf 3162395) (lf 8191246184813662093372) (lf 10000375941)) (node (lf 11342766245) (lf 1117024662070427760) (lf 11342766245) (lf 11342766245)) (node (lf 860231) (lf 1008922876307046484) (lf 860231) (lf 860231)) (node (lf 9150666052579048063144) (lf 103363488743436) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371454885892) (lf 3342673) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369129474381430824) (lf 105564793733166) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653364884) (lf 846775145632071692) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1080995317913796782) (lf 8191201123528620867598) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 51131384602653) (lf 13087604776) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515577) (lf 9150593950447406153752) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 974890) (lf 139103322218653) (lf 139103322218653)) (node (lf 7852564565) (lf 10737762336) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863938201) (lf 1026907585788018718) (lf 123705863938201) (lf 123705863938201)) (node (lf 1564735) (lf 7822176178857304195102) (lf 1564735) (lf 1564735)) (node (lf 59930430972003) (lf 990906275217506384) (lf 59930430972003) (lf 59930430972003)) (node (lf 2089087) (lf 8117504231320823922724) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11342651527) (lf 3424553) (lf 129755660517446) (lf 11342651527)) (node (lf 1342104577880973346) (lf 105563585773596) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1925259) (lf 8412670156396781273134) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 8191246158425383026700) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026328744) (lf 138550545711156) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 794711) (lf 846775145766289422) (lf 794711) (lf 794711)) (node (lf 132507192107241) (lf 8191291195521168441358) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990879889489035404) (lf 15033524320) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711688377) (lf 8412471988117571960860) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 1112519961656279088) (lf 69825364451359) (lf 69825364451359)) (node (lf 2040055) (lf 8117414157129253093408) (lf 2040055) (lf 2040055))) (node (node (lf 1351717) (lf 138551552737404) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 1035922483570327592) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 1062977067421630568) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 17114833137) (lf 15570108458) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 548871) (lf 1144052860462170304) (lf 103365904662576) (lf 548871)) (node (lf 6641602578041397330052) (lf 963877535526600768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171377) (lf 9150449844055423057960) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 8781316788803793485836) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3408183) (lf 8707800060372300988486) (lf 1171471)) (node (lf 8707709976289488437388) (lf 131951999451166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223439) (lf 9298239982621621616704) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 7674512145478718750734) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780629) (lf 3424627) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 761947) (lf 1071955127537877012) (lf 761947) (lf 761947)) (node (lf 8892402629997261095088) (lf 891794094777778196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 122606218043535) (lf 963877532842246168) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504349) (lf 9371729701549977747484) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338141) (lf 14765416540) (lf 6510338141) (lf 6510338141)) (node (lf 17114816731) (lf 8707800039481580060704) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597579) (lf 3326221) (lf 8781641067768174051376) (lf 1597579)) (node (lf 11745419399) (lf 1117010364661170262) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 864786797510000686) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 846753699786473484) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 679955) (lf 3522881) (lf 8781713142954398154832) (lf 679955)) (node (lf 131404458745999) (lf 12886310976) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 9150621013826612281444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567834702) (lf 1044913185855193102) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (node (lf 1515671) (lf 6641584554839210524696) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 11006828580) (lf 53332555767837) (lf 53332555767837)) (node (lf 1859795) (lf 8191246162823429537812) (lf 1859795) (lf 1859795))) (node (node (lf 10625612834976808796184) (lf 1026927927893983260) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557073053) (lf 9371900838335818137628) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101305041) (lf 936857582130823238) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180253) (lf 103365099356196) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1543626759) (lf 3293467) (lf 8117504244514963456060) (lf 1543626759)) (node (lf 15637749927) (lf 116558433779736) (lf 15637749927) (lf 15637749927)) (node (lf 745539) (lf 1144031964640034902) (lf 745539) (lf 745539)) (node (lf 1117024664621449384) (lf 8191201122429109239820) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 117108257235091) (lf 3195229) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369155863667154984) (lf 125356003328046) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 122609976631495) (lf 891811141905858572) (lf 122609976631495) (lf 122609976631495)) (node (lf 1974385) (lf 114358739402766) (lf 1974385) (lf 1974385))) (node (node (lf 51131384569869) (lf 11677491246) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 6862900449926877265948) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344076) (lf 120958292295722) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16712114405) (lf 1071944679626719264) (lf 16712114405) (lf 16712114405))) (node (node (lf 1008894837821505688) (lf 1134993976845107230) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523358271) (lf 1008900885134966814) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918501) (lf 1062963868517138483) (lf 64328745918501) (lf 64328745918501)) (node (lf 14093884496544902398014) (lf 8781650068370359042084) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11275387012) (lf 3244331) (lf 127557308317776) (lf 11275387012)) (node (lf 10994736881380318601250) (lf 125354795368476) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14027432077) (lf 8855274923874838855732) (lf 14027432077) (lf 14027432077)) (node (lf 1941613) (lf 8191291194421656813580) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 3178861) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 125356808634426) (lf 434227) (lf 434227)) (node (lf 712729) (lf 16577052686) (lf 712729) (lf 712729)) (node (lf 16175194345) (lf 8707854072781503954958) (lf 16175194345) (lf 16175194345))) (node (node (lf 8117414157133615890572) (lf 15302418532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9150449853405299277976) (lf 9297915703657241051164) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 1112497972228702268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2039929) (lf 8781496943784004911136) (lf 2039929) (lf 2039929))) (node (node (lf 10773348927599102173218) (lf 1080959577409585198) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 9371810785588751483038) (lf 7084333443002902364200) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214782563847118798886) (lf 1071986461673111660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17114800353) (lf 990900775847247914) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 9518817198302440767492) (lf 1135043461647171776) (lf 114361021104176) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559217) (lf 9150593959243499175976) (lf 12953559217) (lf 12953559217)) (node (lf 7584161895) (lf 87970325725196) (lf 7584161895) (lf 7584161895))) (node (node (lf 1216014783430647814) (lf 3359035) (lf 8707854103567829532742) (lf 1216014783430647814)) (node (lf 61027123601455) (lf 11544100904) (lf 61027123601455) (lf 61027123601455)) (node (lf 132506252353741) (lf 8412724220483030745172) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167084) (lf 87970459942926) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 828750302635278484) (lf 3408249) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6936804533563976614036) (lf 136354475212896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 745555) (lf 10738393120) (lf 745555) (lf 745555)) (node (lf 2023669) (lf 8781442893991406600212) (lf 2023669) (lf 2023669))) (node (node (lf 999903581619609750) (lf 1080971123154092056) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723839311925) (lf 9297969746852769595420) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338081) (lf 14899634270) (lf 6510338081) (lf 6510338081)) (node (lf 9372081034554964132026) (lf 8707854082677108604960) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 114361826410556) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 864790096044884020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659625) (lf 999876089398771724) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 945853788350218387) (lf 3195211) (lf 8781695135152958406748) (lf 945853788350218387)) (node (lf 1071961176731410574) (lf 15302230116) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7852499029) (lf 108863664611398) (lf 7852499029) (lf 7852499029)) (node (lf 132507192090855) (lf 7674638246268285353998) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 4093878285) (lf 10201686040) (lf 4093878285) (lf 4093878285)) (node (lf 1466519) (lf 1116987275789402136) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 1112503468176310308) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2007157) (lf 8781587009179482718228) (lf 2007157) (lf 2007157))) (node (node (lf 10625756967207516209176) (lf 94568604327966) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 9150593952646429409308) (lf 139100905971869) (lf 139100905971869)) (node (lf 1013431976714698912) (lf 999907980940656710) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16980549821) (lf 114360215797796) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1237127) (lf 3244321) (lf 8781587031169715273788) (lf 1237127)) (node (lf 12416524453) (lf 131951596797976) (lf 12416524453) (lf 12416524453)) (node (lf 1679555) (lf 1035953270164340836) (lf 1679555) (lf 1679555)) (node (lf 8255283307) (lf 114358605185036) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516339658901) (lf 3342685) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 138550143057966) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951382) (lf 999876089398845452) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129856913489) (lf 129751902421006) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914654638221) (lf 12483387450) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 8855148809891132719132) (lf 8120639529) (lf 8120639529)) (node (lf 9298154428528259072156) (lf 129754385449002) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980549845) (lf 7674638256163890004000) (lf 16980549845) (lf 16980549845))) (node (node (lf 1008911880453062808) (lf 1008898684836642856) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341871) (lf 8855446048566051340318) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425509) (lf 1112511168515915868) (lf 128108474425509) (lf 128108474425509)) (node (lf 17114718431) (lf 1044931877552914474) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1155211) (lf 3440943) (lf 127558113624156) (lf 1155211)) (node (lf 103915728511117) (lf 138548935098396) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472298815628) (lf 8855446060660679245876) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1639378441600868458) (lf 8191345237617185357836) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 14429642899) (lf 3309933) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 139650460008506) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 1112503466699915278) (lf 6510256153) (lf 6510256153)) (node (lf 16175194289) (lf 8781713106670514438158) (lf 16175194289) (lf 16175194289))) (node (node (lf 4228128799) (lf 16107724912) (lf 4228128799) (lf 4228128799)) (node (lf 8254873643) (lf 954857689472204828) (lf 8254873643) (lf 8254873643)) (node (lf 140202833862871) (lf 1112510066856788028) (lf 140202833862871) (lf 140202833862871)) (node (lf 16712016057) (lf 122056528871456) (lf 16712016057) (lf 16712016057))) (node (node (lf 95119098552483) (lf 878307492533633076) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221944865) (lf 8264952085320225423400) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777095) (lf 78074720927756) (lf 131407277777095) (lf 131407277777095)) (node (lf 17114603713) (lf 1071965570347876394) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 129754184122416) (lf 1335429)) (node (lf 6912548903) (lf 1080980466318344259) (lf 6912548903) (lf 6912548903)) (node (lf 12953526433) (lf 9150611973642008690728) (lf 12953526433) (lf 12953526433)) (node (lf 7047274537) (lf 8191075021639542636556) (lf 7047274537) (lf 7047274537))) (node (node (lf 783713206178758790) (lf 3178813) (lf 8781713137456840015942) (lf 783713206178758790)) (node (lf 61026049810447) (lf 123156577386536) (lf 61026049810447) (lf 61026049810447)) (node (lf 131956429430988) (lf 8855464092651374805076) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007367613317292) (lf 8560009904213916385294) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1270064574955225106) (lf 3187075) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 9002857884217955877012) (lf 131956697071716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846135515) (lf 1112503467907874848) (lf 16846135515) (lf 16846135515)) (node (lf 2007219) (lf 108861583835156) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 756690503801831452) (lf 1318945) (lf 1318945)) (node (lf 11658900736126696718364) (lf 9150422815860589019164) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332555735073) (lf 15570231400) (lf 53332555735073) (lf 53332555735073)) (node (lf 68726792364093) (lf 8781650066171335786528) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 129754989428796) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 1080989267981631588) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 126457193447558) (lf 1080966176693944378) (lf 126457193447558) (lf 126457193447558)) (node (lf 132506789388457) (lf 7674638245168773726220) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 16912842876) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 806234502648332300) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203907735727) (lf 103363622961166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537319477269) (lf 10604339230) (lf 33537319477269) (lf 33537319477269)) (node (lf 1368215) (lf 8412670144302153367576) (lf 1368215) (lf 1368215)) (node (lf 123709890977949) (lf 98418102239274) (lf 123709890977949) (lf 123709890977949)) (node (lf 8121131061) (lf 90170691190816) (lf 8121131061) (lf 8121131061))) (node (node (lf 106113677910169) (lf 864777999202385950) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697948) (lf 9150611967044938924060) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 1112518863621029958) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527069) (lf 129753378816036) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 114362497499206) (lf 11208351879)) (node (lf 128105521225897) (lf 11544002588) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794243) (lf 1135043457082949752) (lf 1794243) (lf 1794243)) (node (lf 7181459499) (lf 129751768203276) (lf 7181459499) (lf 7181459499))) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 116560312827956) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510272597) (lf 806232303759261710) (lf 6510272597) (lf 6510272597)) (node (lf 62129722695729) (lf 8191246159524894654478) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506572181645) (lf 14228217940) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622745) (lf 6862945485923151052828) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 891811144321777712) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443416757) (lf 8781442900588476366880) (lf 16443416757) (lf 16443416757))) (node (node (lf 6644129827) (lf 1116999921246863400) (lf 6644129827) (lf 6644129827)) (node (lf 12953575583) (lf 837764099965665320) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 1071977664975962163) (lf 134706081079461) (lf 134706081079461)) (node (lf 140204578824383) (lf 13288128554) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 17985282052) (lf 3309873) (lf 129757271130206) (lf 17985282052)) (node (lf 130304812884133) (lf 95668115193886) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 8855301948771138011194) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091627) (lf 8560289126291302236172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7895918115861830975622) (lf 3260783) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (node (lf 991329) (lf 1062947927880466446) (lf 991329) (lf 991329)) (node (lf 132507057856689) (lf 7674566191972782178324) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375596055) (lf 16913031292) (lf 6375596055) (lf 6375596055)) (node (lf 1126004373065261234) (lf 1135001674567352348) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245099679) (lf 13289021510) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615675) (lf 7674737335355692335136) (lf 8389615675) (lf 8389615675))) (node (node (lf 125906229436579) (lf 864793392365174842) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238511067168) (lf 7084387486198430908456) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131407143297191) (lf 8781289767206029213708) (lf 131407143297191) (lf 131407143297191)) (node (lf 16980517089) (lf 1062963868517138474) (lf 16980517089) (lf 16980517089)))))) (node (node (node (node (node (lf 548869) (lf 16711950529) (lf 1062971565098647594) (lf 548869)) (node (lf 99517413499013) (lf 1135009370007896122) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691323553) (lf 9297996775047603634216) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 7674512144379207122956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891447050372) (lf 3473717) (lf 8117504250012521594950) (lf 918828891447050372)) (node (lf 1062946280693858444) (lf 117658348077086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989263) (lf 9298239979323086733370) (lf 6375989263) (lf 6375989263)) (node (lf 132507057823917) (lf 5903624714399380570126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 12013699092) (lf 1794139) (lf 1794139)) (node (lf 16175145137) (lf 7674584206371291693076) (lf 16175145137) (lf 16175145137))) (node (node (lf 105014166282383) (lf 864774700667502616) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026805) (lf 8855220867485170778140) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621446814) (lf 13959618640) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980599019) (lf 8781541979780278698016) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597575) (lf 3244301) (lf 8191345257408394657840) (lf 1597575)) (node (lf 15503532199) (lf 1008923977362178134) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 9372062974519473537064) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 90169349013516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3375425) (lf 8560289163674697580624) (lf 1204243)) (node (lf 131404458762415) (lf 11678351406) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 8855473106447699329120) (lf 14698602707) (lf 14698602707)) (node (lf 62129856897071) (lf 891790796242894862) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214830101) (lf 3441021) (lf 2214830101) (lf 2214830101)) (node (lf 1515699) (lf 774704908015468568) (lf 1515699) (lf 1515699)) (node (lf 53332555816989) (lf 806241101328810020) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056419) (lf 129752305074196) (lf 2056419) (lf 2056419))) (node (node (lf 35736342732825) (lf 963856091493089308) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021021) (lf 8855392004271011168284) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321425) (lf 16577839214) (lf 15101321425) (lf 15101321425)) (node (lf 16980599021) (lf 96768029491236) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074117765) (lf 3195163) (lf 8560181066288524214332) (lf 11074117765)) (node (lf 128104447402149) (lf 85772107743256) (lf 128104447402149) (lf 128104447402149)) (node (lf 860241) (lf 1026937274816561236) (lf 860241) (lf 860241)) (node (lf 1080992019110461608) (lf 7305757406889440149516) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 83418980840616371656237060) (lf 3342675) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678120) (lf 116559910174766) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134155184283796) (lf 9395658764) (lf 134155184283796) (lf 134155184283796)) (node (lf 1144046262788374702) (lf 8707709957593427836942) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 33537050976269) (lf 1409163) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543157) (lf 8855464059666025971736) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717709) (lf 2023466) (lf 139103053717709) (lf 139103053717709)) (node (lf 7852564533) (lf 891800691847544864) (lf 7852564533) (lf 7852564533))) (node (node (lf 123708011454621) (lf 1080950781316562974) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592315) (lf 9297915704756752678942) (lf 4362592315) (lf 4362592315)) (node (lf 57731139264549) (lf 999913478498795600) (lf 57731139264549) (lf 57731139264549)) (node (lf 69827243663455) (lf 8781587017975575740452) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 11342651525) (lf 3457321) (lf 130855172161606) (lf 11342651525)) (node (lf 1342130966160039970) (lf 116558702215196) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1053962173263921290) (lf 8855392014166615818286) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16040943843) (lf 8707754992490189996044) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080969475564880040) (lf 105565599039546) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967255) (lf 9529876494) (lf 8120967255) (lf 8120967255)) (node (lf 16175194349) (lf 8707800029585975410702) (lf 16175194349) (lf 16175194349))) (node (node (lf 990895282853224596) (lf 15033172035) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12416524441) (lf 8486258964412544385052) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 12617932860) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089207) (lf 8191201133424225517600) (lf 2089207) (lf 2089207))) (node (node (lf 55528894308389) (lf 954858787842981934) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 1144008874627416104) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 1112519965414375528) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 17114833121) (lf 15838576682) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 286739) (lf 1144052860462039232) (lf 8117414165925346115632) (lf 286739)) (node (lf 8412526040113757855906) (lf 1008911878976176192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 9298023796645367906344) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274597) (lf 720652909012058124) (lf 7047274597) (lf 7047274597))) (node (node (lf 43433863667727) (lf 3424567) (lf 8781587036667273412678) (lf 43433863667727)) (node (lf 1433647) (lf 136350046027806) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 8265105231896812109908) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 8117234003248553295886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715631349909) (lf 3539315) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460773) (lf 125359358771296) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087635) (lf 98417028448288) (lf 6376087635) (lf 6376087635)) (node (lf 1007733) (lf 936830091722571796) (lf 1007733) (lf 1007733))) (node (node (lf 122608365592719) (lf 1008889888743620632) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 6862999529118679597084) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 14764925020) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 8781587015776552484896) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3162383) (lf 8781650074967428808752) (lf 1335443)) (node (lf 15503581351) (lf 1117010368419266646) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 954858790057574446) (lf 1859779) (lf 1859779)) (node (lf 7584161833) (lf 9395585036) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 3547567) (lf 8560289170271767347292) (lf 10134659219)) (node (lf 855780697969049742) (lf 14228488276) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 9150666049822886068324) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 6936768483318561112078) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1946329101) (lf 3408255) (lf 1946329101) (lf 1946329101)) (node (lf 2023609) (lf 837764098891923480) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 16577232932) (lf 68725987057693) (lf 68725987057693)) (node (lf 1859763) (lf 8707754996888236507156) (lf 1859763) (lf 1859763))) (node (node (lf 10625756950164884652056) (lf 1116978478823964700) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 8265105201110486532124) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890896033) (lf 1112503470458011718) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067049149) (lf 7305757420083579682852) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2617368583) (lf 3326235) (lf 8191291220809935880252) (lf 2617368583)) (node (lf 101716705222821) (lf 117657945423896) (lf 101716705222821) (lf 101716705222821)) (node (lf 876611) (lf 1026943871886327904) (lf 876611) (lf 876611)) (node (lf 1925227) (lf 8560136003903971360780) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 3244381) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 126455514972206) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 1112497969007476748) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 120955809267726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88521223348365) (lf 13087653934) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543129) (lf 7822131141761518780444) (lf 4362543129) (lf 4362543129)) (node (lf 8265136760400524181660) (lf 122057803939882) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16712114389) (lf 6936768493214165762080) (lf 16712114389) (lf 16712114389))) (node (node (lf 8265006124671624773784) (lf 1144001176099864606) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341807) (lf 1144008873956327454) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 1062963873282097232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14093884494345342271550) (lf 11811553322) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 92369178378372) (lf 3260715) (lf 129756331606096) (lf 92369178378372)) (node (lf 103915728511141) (lf 126454307012636) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906611405) (lf 8265006135112823734324) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930667) (lf 8560226075896518934540) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268893319) (lf 3195245) (lf 10268893319) (lf 10268893319)) (node (lf 483379) (lf 131953878499386) (lf 483379) (lf 483379)) (node (lf 8120885273) (lf 891811142040076302) (lf 8120885273) (lf 8120885273)) (node (lf 132507192074449) (lf 8781641049076476379150) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 15436636262) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 810742501396086812) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 936852088599216188) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 13872496543863466164280) (lf 108862389141536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773348921001831055364) (lf 1080959575597277230) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 9297942731852075089960) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 5903597691702104670220) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 17114800321) (lf 999907975236206634) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 120958090969136) (lf 1106053)) (node (lf 8412526040113757855876) (lf 963886881576763476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953559201) (lf 9298167911833444024360) (lf 12953559201) (lf 12953559201)) (node (lf 62129454243881) (lf 7305631306099873546252) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1216014783430770703) (lf 3391803) (lf 8781641079862801956934) (lf 1216014783430770703)) (node (lf 61026184060943) (lf 95668786282536) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429430988) (lf 8855446078252865290324) (lf 131956429430988) (lf 131956429430988)) (node (lf 8855504637150434525356) (lf 7305631307199385174030) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3959676957) (lf 3424633) (lf 3959676957) (lf 3959676957)) (node (lf 9002857885867424759972) (lf 138553498501216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007707) (lf 16577200160) (lf 1007707) (lf 1007707)) (node (lf 2056437) (lf 103364025614356) (lf 2056437) (lf 2056437))) (node (node (lf 999903581619609742) (lf 1116976279800709144) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 68723570810909) (lf 7084387479601361141788) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 16577708126) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072701) (lf 8781641058972081029152) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3326223) (lf 120958896275516) (lf 1089541)) (node (lf 26940786663461) (lf 1144037459983581280) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 1008905284121002036) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 1071933684510441484) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3260747) (lf 8781713149551467921500) (lf 1220629)) (node (lf 8781505959783715618958) (lf 15436447846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241820693) (lf 806222408020246540) (lf 6241820693) (lf 6241820693)) (node (lf 132507192090799) (lf 8117360104038119899150) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6241361933) (lf 13087473688) (lf 6241361933) (lf 6241361933)) (node (lf 1564839) (lf 8855220865286147522584) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 990890335318802468) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389599349) (lf 8560280123490093989908) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357631641) (lf 783713205909569566) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 9298167905236374257692) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 1044943977214443590) (lf 6913040483) (lf 6913040483)) (node (lf 16980484317) (lf 120957285662756) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1368199) (lf 3277089) (lf 8191345264005464424508) (lf 1368199)) (node (lf 128105521160357) (lf 139648178307096) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794253) (lf 1117018063457157220) (lf 1794253) (lf 1794253)) (node (lf 7315742763) (lf 120955675049996) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108525703317) (lf 3162463) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 139649654702126) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108003719927611542) (lf 1112511163147206668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856913457) (lf 130851414065166) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506840682637) (lf 13087752250) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976408625308) (lf 130853897093162) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549813) (lf 8117360113933724549152) (lf 16980549813) (lf 16980549813))) (node (node (lf 1335331) (lf 1080971124227833896) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 8855473070163815612446) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 1044956071842349148) (lf 130307497681061) (lf 130307497681061)) (node (lf 17114718399) (lf 12616957994) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1171595) (lf 3178801) (lf 129757136912476) (lf 1171595)) (node (lf 130304812916909) (lf 139648446742556) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 9298167918430513791028) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399517284) (lf 8560280119092047478796) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671546503) (lf 3342701) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 123158187999296) (lf 1532083) (lf 1532083)) (node (lf 991317) (lf 990890333842407438) (lf 991317) (lf 991317)) (node (lf 132507191877809) (lf 6936696429023057936404) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375612447) (lf 16644137080) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550665770) (lf 1008900885000749084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162911) (lf 1044938479656304700) (lf 123710025162911) (lf 123710025162911)) (node (lf 1121531563521933496) (lf 127554087092256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517145063587) (lf 954862082686738484) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208975238779568176) (lf 9150395800859894513704) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131407277777063) (lf 7305550241306580729868) (lf 131407277777063) (lf 131407277777063)) (node (lf 16980582641) (lf 990906273405468714) (lf 16980582641) (lf 16980582641))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 130853695766576) (lf 1597573)) (node (lf 6912598055) (lf 1080980471888609364) (lf 6912598055) (lf 6912598055)) (node (lf 12953460897) (lf 8855473075661373751336) (lf 12953460897) (lf 12953460897)) (node (lf 66528037642341) (lf 8560009903114404757516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 86871016292486) (lf 3195197) (lf 8191345275000580702288) (lf 86871016292486)) (node (lf 91277957943849737030778894) (lf 125355600674856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16107962577) (lf 9150611997831264501844) (lf 16107962577) (lf 16107962577)) (node (lf 1957999) (lf 8781370833098833657870) (lf 1957999) (lf 1957999))) (node (node (lf 1270064576834289692) (lf 3219847) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 516153) (lf 131956831289446) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 1112511164489383968) (lf 14967070931) (lf 14967070931)) (node (lf 2056439) (lf 114359142055956) (lf 2056439) (lf 2056439))) (node (node (lf 35736342749213) (lf 94568470110236) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187757) (lf 9297996768450533867548) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510223393) (lf 16577790056) (lf 6510223393) (lf 6510223393)) (node (lf 14020088513050675347548) (lf 8781713116566119088160) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155205) (lf 3277077) (lf 130854501072956) (lf 1155205)) (node (lf 10920940896786378440740) (lf 1117018065000661092) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1035945575395639430) (lf 1116994973712973882) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 8117360102938608271372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 17047060606) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283858) (lf 98415686270988) (lf 134155184283858) (lf 134155184283858)) (node (lf 131407411994799) (lf 7305757407988951777294) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51129505521685) (lf 10603749406) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023591) (lf 9150539907251877609496) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 103366105989162) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566565) (lf 7674584212968361459744) (lf 8389566565) (lf 8389566565))) (node (node (lf 123705863954585) (lf 963857191004717086) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401632412) (lf 9150620974244193681436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772442787) (lf 1071965574978715718) (lf 15772442787) (lf 15772442787)) (node (lf 139104664395965) (lf 130852890460196) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 120959567364166) (lf 13355835527)) (node (lf 15637815465) (lf 95667980976156) (lf 15637815465) (lf 15637815465)) (node (lf 1925315) (lf 7822230230848925761582) (lf 1925315) (lf 1925315)) (node (lf 8255266859) (lf 130851279847436) (lf 8255266859) (lf 8255266859))) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 123157382692916) (lf 132504104607913) (lf 132504104607913)) (node (lf 712789) (lf 806234502782550030) (lf 712789) (lf 712789)) (node (lf 62129722499121) (lf 8707754993589701623822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121508719730837) (lf 14228676692) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711622837) (lf 7084306414808068325404) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 936847140595564592) (lf 53332690001951) (lf 53332690001951)) (node (lf 991351) (lf 103364830920736) (lf 991351) (lf 991351))) (node (node (lf 11208532131) (lf 1134999473396146216) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 864785697729937448) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 1071977669606621276) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 140203773386943) (lf 13959299114) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 17985404941) (lf 3326257) (lf 130856782774366) (lf 17985404941)) (node (lf 130303739076749) (lf 98966650126366) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 8412670162993851039802) (lf 6375989319) (lf 6375989319)) (node (lf 132507057873069) (lf 8707863078881247084556) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 123159530176596) (lf 33538661720085) (lf 33538661720085)) (node (lf 794649) (lf 1071955127135223822) (lf 794649) (lf 794649)) (node (lf 16175177937) (lf 8117288049742616723476) (lf 16175177937) (lf 16175177937))) (node (node (lf 4228112399) (lf 17046790270) (lf 4228112399) (lf 4228112399)) (node (lf 1126004373065261234) (lf 6862972507520915324956) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 13288529990) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523833435) (lf 8117459193125526880288) (lf 8523833435) (lf 8523833435))) (node (node (lf 99517413531813) (lf 878307492936286266) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208974138999439392) (lf 7822257249148155150376) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 9076870068535266394310) (lf 5903624713299868942348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 16980517057) (lf 1071971067906097194) (lf 16980517057) (lf 16980517057)))))))
set_option maxRecDepth 524288 in
private def p41164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f44e5498392c21d24231845b034a46cc2c28a2509fa284c3f58496921325843a4845b1306262c4848a0b130d289622d8a0b8fe6125a4dfcfd51d760a74818498b8e92262c51284ed131d262e4df84e5131526fe4c181ab0a0213a451687ef1415260e3a4819d08c601dc8b88581032646cc4df89c109d2260a8b8d17112c21d240ce846308b646342c291b31382260c24b88050a02272a8c6c07707ba462e07c8190a2e325843a48797033a118c016802100ee261c0c989c50b021dac07c8191066e408640788110de61c1421ec7770e361c6426b86010879261e4c38a0f2316263a4c3d021231a261a810c1ab22e12d068c9895892c31d244b291911682258449a4b41a36a46ec8c88749033a2d0481051b5833a01dc0c991b492c301dc0ce81a3127a0f740c880f909d225825a0c3631682035c08a51bb8e921e5c231845b1272154c8de4b41805a00ac00c802101e22d02810c74912ca1e5c231845b0a9a2574295859f204146463a4819d12ca25648c99191035606a44e28935127203b48dd81148e931d240b980771d6146fe27789608e931d2449e51bd80ea46f23a4c749033a01dc0c9857712c225641ee8807032225dc07684ef1269271603b89b3865a0ca40c84917a36201d486687f10fda26ec4e389cb0efa0e2c3af83510e6e0fdc45588ad123222bc48b89290ede1e84316861f0cda26cc4e289b504060a1a8d8c3c7079a26ec86689ce8e931d248d8819d00ea01dc49e9177032615644bf87610ef646fc1e687cd126a24ac0d3834f125a24e44538169070a0fda8dfc19d00ee01d40768191065204548dd8939237b04a40968e3ea37701dc0768191078a064c2ac897f23521d843bd87cd2373229c8dbc92d12551d268d883ef033a01d40b783cb034245ec0b48165070a02dc06a80d712a225741a387490606455c1fb51b18b4646c48dac93d236701dc0bb81731d7146c60ce80770b46064a8d7c513030204728d6c0a9023946ae03d8003023946a603b80ed01aa06444a883e307ba255485f8958a34f229c85f51a5823a468e86e8822a343140449a519f81f2467625184d6a3370f9c1579199867a06428cbc45b092d465645688af1251464e0ce802d0056006401080772322064c2bf83eb03222d044b281ab1269464649e81a512c9068649e81a11269463e48c8884912b24b444a518d834a260a8c5c1a1035627028c4c223055e0ca4131517b927245ec49e51878c7246161138602a3073be40948e04a303174c399517fa2d20c0a8bec3e90d89222606e854e903f207c444430385da0c0a8bdc19f12b145e617a83ab06b21d5c18c4907925a244a433c90710cd45de03b8579032545d645591739232245a8b8c1a313790c7617a831ca29f0bdc8a7516f90ce241c48d516d8d120a228b5c687042545a64418914a2cf03b40cbc3dd0321064e0c98339032d45960d79163904a458648f885292130fac484515f826e3c6a8aec81f1159456e2dc85dea29f0f641bd490980ee03e48a748eb920e23aa410c82112121c4a8acc5b90c05455e4548883924a220a445c82111160c92432c91910c9239649688e4a2ab08bc35d8604a2a71d6c18d5151826e04a477f514f8afe066a866c2f72199453617b87670f1e1cca18bc2f5062d0c6e17a831aa2970c3410951498efa0dde1778376a19b1e3c86642b58cae19d2159c2b3066e0ad259ac15303a92cc659a84f31661451e0ef8232907f23fc41f51458946130a18ac2f50629450e5af8bf3071a2ff28a0c2f70f160e0289fc35106962fca89ec76b01e2128c26a513b8eca1d345a149d985ee0dea4eac7652275274e4ea89d909e6274a893c765224d179e3b4822b0b7a18022f0c5e10e32179a89dc3690e9e1dda89cc7590bbd44de0a7913580ea01140425133883610241a1513180ea09fc2398047010d44be238804502ba021243ac8751232223a263c42b08791306260871b098d44b638b8729097d44ae1388086968b089c3024b4386d21dda5a0c0ed01d6160c2318034967f2d0459f8b4309ba2d12894c0dd0985449e1b5877696832ce45a084e116752ce627384f31671449603b80a0a24708bc2dc8600a24300ec88fc07d223b0b2488dc825123e21e288cc077013e0284036806b01f20f9c1b390cea1ab01d486a5117923a21a288ac829222723fc468481b903621c2888c66108cd443e08680dea21b1c0c24e485f91ba217a885c51f0e6544263de8732a20f247c4355105852e0252881c09521b3436443550d38076434c03e51018dde126a87fc65b0526099a87ec025003a43ee12f806ca1f301b403590f786ce098a87ac925121522c648e88b0a1e71b4c33950f18cae19ca877c3db057143b6128806ca1d721a448e8822a1d3014404a50e784b201b2872c46b0dd2126a871c44b04cd4386411882f923a20ba86fc10b0685437648e8844a1b7211c86cc91f1061435e47a88dd105543562368086a1a707bc868c82710bb244442e40d38b9619ca064c0c901a600d2867c769044e0d0a866c3e507050dfe1f2878f06fd432e1b181c3022943261e581a507f9431e3b386c1218b08bc30350c3a18632c43118c20a187182c3088c22a183089c3004b3d89e614042738b3c9923182c2db85ce967b2cf4648825d81e21352125c25d04960d0a85fc347070e0fda85ec5b70bd908060fa82010069) (q (ReplayFast.packedGroup 6 0x47462c391cf8a3e47363b584d6a397112c14791c31fe5472603b9197002e027a8e3c8f3222614da8e2c44b051e3d1c8e1c37104d1470628c8584a363247c43c91b0a37714643ea91baa37f11e423d844b1f023e1c80787d51efe46f628c91bb8b4616128dad1a71c2d46ce23e8ecaa34f01d48d351b185960a3c05151ab828a14da8d4c077234f014c04f51a1828201fa8cdc44b0cea42628cbc47100ee055c0425193889619d47c251919376230a8c6c44b168145de3b587670b1145c622b91678ed61d9c2c0515786661cbc300503184aa01ba810c15903a9404617e8212a01f3e145198e169fab04a403d80a92349212e47f884a9fa71bd43634f5d86e23d127abc59f1c293d3e2cc8eb98b3e3dca75bc7d50b091eae3d587b50e653abe02c84c69d2308e48904e3988b21bb42fa86c29be323b447a891d11ba211441591aa968327ec03e4a3784de0b82519c79d029a28b633a8a25a1ae01fa50cc675141722144694a07881610741a14a0588aa116c4fec2fb05f200d24fdd0d70ce9273e2cc859f1f212736089806a9397166473a49c58bea131a4dfc8150d7a203a4dec371155526ee46e887c93731f5440549b5a19e131a4b0c261125b0444037407b807204ec03d492b80da01ac1b38114922f060c0c38342915b00e404090d70ce5221646e88f48f4b03d426a45038ef61d8435487ca87430bd406a835d06310dee17b837a838f1bcc24e41c18342118c22d8075003200a40928961137e070418480df021e282c4e28553137624f20e0c961070a07040d080770a060e8444289bd139a46c44e583fb114e24b449587a51006245c4e389cf0ec21dec3e5869f0d52071a3d2c1c10a060684092846308b601d43d248858a0604940e081a108c6116c03a89bb0f4b154c0e88a0a8743140c0e0876d110a0e844de811713761e944fe48858a0607044e681171376281c3d2d0cd101d0e864b0838503420d441ff88ad115e24a44558919110a1db428189bf016e070439b83030f4a433440789bb13720e844da49bb834201d403b89bb1d22282c0c085a31eb126ee03b85ab0b6226ec09b8eb70302409a4ddc07500ee37c40c08e408f4b140c4df8961070a04940e081a100ea01dc1df83bd061a0a1c33687a50f42149409b852f0efa282c6f88a05137606042d58e408a07140c0e08075034227ec5058a3307d620440df8a2c8a0725844df81c1024a01d40d089fb14162864512830d14660f8c1df828707ce0cdc19d83110d0e1be437382630eee252c4bb894312d6189c2814a33937e01d40d089fb1416286403b819b020e28b600c802100d5289600c802900ee0ef406f83e3020e066a510c1d921a5286603a81a113f6282c4df8125038216ac509c10d03a9283e382849c9417384409b8f5693f70494231845b0aa6168c22d8463024a154c03b85b1032526fe09281a108c6116c03a89bf1c223804099897b1c7d27061968329033526fe0978f10932f16942a9498f846a01ba45dc8bb08a5261e41688a5118925860d0807512c2384409a8f4e92c3116c231812500ea25844bdc5b10aa50dee1f1837a92c3258409c81371c71258671f8135201d10f601c807c838f0acc4db41c1887a105c8a7846508b601d44bd8955038225840dc893d130e0e3c4a8894705060a241048693100a071c4bb4987927a105c0e0846300ee3abc0e3818112ee40443f7858492c325944bd846308b6154c49c852f0722403a0e3c417038225948a78955022e24e40e191a08383453c4aa81c7038224e408b893c887b119403b8961130e202421e82b307b6262e157822f0d8510f60d080771d223d0423286c70879261e8669177130e24f24b0c1a100ee3a444b081811eb2260c866898783423d044aa8371022e3d3c49c83ad128d25860d080771d223d0449e819312c2260c3ea843d92960a747ae41a1887a25ec4c381a1033a1fa44c191b4930f10f44bd88010341260e2318585231a16020d0c43d034225ea483c907125524d64188749923e23ba281c077137d06863a4819d0342271449a807708c6064c2c080f903220f8c1e285591306140c4c384fd1425261e0d08463033a01dc0c98749126a160407c89c5035206ac4c384fd132d261e08a84fd135e035c2788a208a07283c5028a33146e1e043af850309ee1f344c78a191256045406e892d234e27ea4c1c749033a068449a896108ca116c3fb86c712e212744b2897f12961aa42cf9024926b10f44bd89830342067403b81930aee1fe44bb91bf1269260e3a4897f0342067403b80ed03220f8c4aa87810ec20f140c98559138a04543e685a3125646f44968939114e46a24b0c077233506863a48463034216148da41a192b2068421e819d00ea46d449e917b12f6168c1e5816502d20e9c3fc80b701ae03541c2895512ee25744a883510e7642fc484d15706051d2621e8b410fce25ea21ec7491306262c50791930e92262c0ce89611212465c3cb8463005a008403b89870326271407681910b020cec19b86f30e0a10f4407498b833a1d244b08909232e01dc3f99167130f260c3a48463138216148d94983921225843a48797033a118c016802100ee260c0c989c501da064419d83370fb20f7481085809307260c4b0874908c6116c03b89870b0a125c37982b3136e16548178fd3053a3ae24c3c98312c21d2422d84970fd6) (ReplayFast.packedGroup 6 0x23e047903290d701d48f4408f811e21ac22492191ada11b489b8e8b090e486c912919b2122483c7965225811e35b490c846d0b52127404792191ada21ac745921b08da44dc24486f30896112484e90971e6219d4907c14b241d486e2368075057647a60ab8f2e9d1711b489b844b08923b7c745867511e623fc468921b23d23b6a90dc46d243535b66b6905ca3d3052c8f4522381fe038275bc5ab1d6d48664358d6d20ba3b2c2449218a4431f7c2c2521fa13228cc848521d88d2486e2d78498a4330aec1448ab90de60aec1598ff505222a9a90bc6f323cb1f5436351df85122de28e5c6f30faa46ec408858510261e24512c74b0f85023e047812523be28921bec78b06f9464e21787329c6300fc042408f944a464c1fa886b1ada112c7189219242219d423688ef11e6247c47f885311420e6c8f284890522023c7fa91cb036147fe2cd85369c630fd47185193944a21ac6b68f7d1d2e464c236848911e63e1c47f88d123fd484676c82911fd538c622582cb238a484443c4a25a3aa28926fbc371073528964358a2507ea485c48f88790596112c90c867511ea2374415807f1bee0a4471852199dbe0a447f95217889623bc412867500fe399a905cf7d027a05149055215a0863c6433a5213980e0e1c5fc5211923e3fcc4778674a4070d8c21051c586e2410c1cd91c390d2247444e4df1889237c2821c44b23853c6688b88ec9c8f04441a1486b80ee35b415d8e472406410423691c5240621ac7238d6d208211b489b8f192092112c821816f2412213c33a88a511ed410e23691371e32112c22491c9208619d4907c8f311fe23448f452039c8e01dc6b682bb240604947a3920d80ee04e4098920ba10e44bc79552058b66071a901c86b1c8e35b4901816f24024812904c4492359481e2d9849ca40b112c224908d0cea23b448e8845023e0dc47f55203a34e391a900c46d0b6612628f4c4b70a71391e43591e92092391c8c680370072014c9048f18a3d321ac6b691e9145a48049018485240e4812904c10d00d5481e09c81351cc611a42d781c6a40b04d47345203826a3992900c1351cc147ee14783ef059547a62258449235205bc8f486751cce01fc411891d108a47ec08f504b85122ae2822c2890de62ae2516c1892351227e03b8189013e016c02e80a30b52115c8b884690b0616141f4816b021e0d0c39884d690d701dc6b682bb0896227c516886b208a4124820846d0cea23cc47f88d1209647160928f2ea097121482584490de612742c585ad0a6e410a435ca2d00ee35b415d886b024a46c47a3c46d1e5f0214786c089008e0a12435ca2d1ada227c7a3886b02de471423683f500ee112c2248f0d233619d4242909d239606c4429891f108e233408e8537015242548978f2ea397162c0e351c587ea112c844908d0cea23bc48f88530b2a06c2435cf4707ea01dc22580a3051e0b2c43c891f11de21ac33a91ca9e8f464c476891d108a21a48e2816f1e8d47fe22486f3093a162c2d685371efd3d1e2248f46a38b01dc8e280a2a3fb1bcc234849c913f35b4516889f024a47f47b0904108da44d40938f18a3fb227c0928a2d23bf35b48d8846d226a04ac0988efaa36304ac7be489f8896227c824867511da24744348845145a35b4820846d0892169c24e86f32096469c0b7811d001e43fc7ec489f945a227c0b7818f23620fd42258f0d0cea27647f9837115ce2bbc3ff8af29e1b0fd422488ed11de23cc48e891f11fe211442988791142234408f811d035a0b2c1ce8371014e02a407f828f05fa3c328dac4af0a713c3603b9125002e3c34224912f01ca12bc29c8feca363227c0b784492326477c476489fa36a0fd403b844b236219d4051828f059621e448f889f073647ee1b88ff2a36301dc8d888eea36b28b403c91b4945b28b48ea8f610252391a8eac1350256385a516c44b23aa41245168e46a3ab01dc2258a2507ea47ec733867511de247c43c91d4a3f728941fa807700fe20ac46e887d23ab0b2c1478053014128968c98a251c2d3afe452882c9adb112c23e91d51ada3b7c75f867511ea237441588ed123a211423e91d91bee01d48fd813902623b6c8978e8aa3f711f40b78449023e47961b88ea6a3b304d403f51d782de475a6b6d1d502de11e42248d6d031241148cd88ed123a21148ec91e51cc9476603b844923b2047c09c8131212247e68978f2ca3b30dc47f74d6d80ee47540b784790896476482290491ec2063433a88ed11e6247447f884511a247dc723803f1ada0494096808508e2410a8fbc449025237c26b6cd6d08f6412c23c9045089204740548f1923ee410c8fac7d523e947de224859d0a6d47d628c847102ba168c2a791db0b0147ce0299124a3cf1bb43e886c690af23fc42b51d9a3aa05bc8f3812b23b147c643c82caa3b30fd403b844b23b219d402980a123df0a3c8e591ed859647ae434891d10ed47661fa91d8a3d311244768df1123a211408f83711c61479e8c988ed00a6247443491c52249479609a8df0a3c7247c46651e186e23fb28efc91d108a3d1e7a3811ea3bb21143b58519031a05bc2248f470246047c05481251df6153c8edc4bb09ad3d1e1b88f46a3b323bc48f885323af167c0d851d588fa11ec23c844b089246a47708edf1dba3afc8dd86751db623cc47f88d10272166429b51d38b0a))) (q (ReplayFast.packedGroup 6 0x68e0478477034640d21a9c90b0e250a7e2248dd08347023c23b81a31f1a0fd46e6847709063b9c8f9844b051e0b2c7fe8879220e09a20d1c1a3053e023c241847708960d4c1fa8dc51dc61e740a2867511e623fc4508df69b8b04ac6e2816f08ee112c796867511de247c43c8efc9e5b0fd4224879d1b86047c422891d10ee3cb2739c0ff035937161fa848308ee112c09591a71dc61e7433a88f311fe22847384dc386e23fda43ac02504210d4e43a808e83470a7c047848308ee112c0d18df91dc628cc77341a3811e11dc241829f1e660fd42408353011e11dc14f84831e66476c1fa8481089611240d1816f02d2370c3ce867511da23bc47988f5123a247c47f88dd108a214c45088d1105646d49164dc39b8a370c0558e6a8347023c23b829f1e66476c1fa82bb0512068c0b48b7310122de20d1c2bb08ee12047998e731dbe0a2415691db07ea05a40d151db8282051473541a396e62d245bb842103460d8c5934e73889642945198e729e67112c7c68f8914663862738cdd30735385e1b88f48853f023c14f85a3243d37de1cd84770906374e1b88ea89ba30e6c08f90dd113937361b88ffc90eb11dc7b843539b9a374473891a11056237443e82cb051e3b7c0b780aa853f023c240848308fe11dc70b8dcd1ba642a46e88ee7215a3e348dd83f502de063409580ab1ce211c48fa91db1e661e5c9048845123a3ff444e8df6815704ac1fa8449234220ac411882511ba247448f887d108a214c16582cd023a047c0d6821b079e02ac1b88353064a21d414f4e17811e1204241847f08ee112c70b867511da24744229227246233d47728ee91d3214643ea91bb0b0205bc07c91f51d1a04f49045231a43e112c33a88ef123e21e4476891d108a347477ec3f51e59347624084771a3a3e3c8dd816f031a47d477e81312411489e2258e170cea23d446e882b011e489c917c47f08ee39b48d08f8aa44f023c2258e170cea23d446e882b23ee23b448e884508ee11248dd816f244e4684095811f06e238ca916c449234204ac904811d073a06b470380a705fa03fc07152279c3204d46f851f7890211dc7c791a11ce5385e0478481090611fc23b879723ee11c470b91f70f2e023c913921ea45711fc83552298b8619ca913c47123b64896240847720e1385e67a8ee51dd2146470b51f7a3ee023a90fc47f08ee41aa8fbc48308ee3b343cb847f08ee41ac23b8e55090211dc15d921f23760d940b786ed08ee112c7b8906d07ea46848fb882b0ce6237443e862905990d963ea8364a43f11247c783f502824684415882311ba247443e884505960a3c76f816f023e486e1b88ffea4331f54379845708b23adc90b86c3030a08bc50352118de6483e236849aa3f703b449551f991de247c45f43659022202c1b28421031e0ab42c284610d8d47be40891fb0d8d476e8dd818d23b5023e0479032a3db169c0e351e988da126241dc91f1075023e0479064891b1bcc24f408f811e12343ce905ea3bb0ce4210448d891a16b4798848ca33f20a442b81b4a32f1684798c46909313c363ea85810ed6467a76dc103017d398e3b584d781f2135a6dec911107936ee11182b0891b123482e4db388e201d40ab8e6299e3211448e8850891b1234047847d08f611e46788edb1e623c3403a87970312028c04f805d00b636cc3ce8dbd1b76465c84e4db3831236c46d99097232f281c15685ab0faa203c0e98f7f86d60d0a798d0910f3a4262786c08f08fa33c476d8f0d1f0a0fd48f791f29e1b1e747bf83f523e60a3c8f691dc99e311e423e848d00ea023c3cb82bb08e233c40ab89971dba398e7869196932f14644cb4cf1891a11e46788f811cc605bc79851e180a6403e01f806c9e630fd423e84791dba01d4095900f23f1398e23c847d234e3b7242cc8a510b133c6246847108f611f404787970a3233c423d848d011e1e5c731816f031a11c479891db8a32168c3ea854d0b0246763b5919c9f0f19a433387329e6314642388f870b460fd4095855302ba3cc4807d209108a247443b8851059a06b411a80ff00a600fc0344e63a34e1236047848d1cc646fc23e8479201e3b6c51691daa3bb0a3c8218feca3b7112c90f51d583123ada8dfd08d0f3a421a807c08f091a398c224847d201e0fd40a091a11056208c41288dd123a247c43e884510a60b2c1478edb1dbe05bc8cd859d23c2047a76fc07701453b6e76f879d1db5398e733879d1cc5403e225900f1efd466e1fa81b08a87410c1b8886f1096047a246c48d0a85426e50383430eea2052246c48d20ba11f47658189237611ec833448d891a466c7308f7d211246841fa84871056426c76c519b88fa11e47c08edd1cca0fd48d0882b2137237443e8f2d85963b8614791f2891b12347308f7d23420fd441588dd10fa0b2c14791f32421333e020806e891b11f423d8519091a023c3cb8ccf19e333c477085a31c2f46ec3ea854d233e1602667d1d508f6023c3cb80771c2e333c1fa91a11056209446e891f10fa214c165828f23ae028a667c519199e39a42d191bb0faa154c2a6818d0b02476c0b14e1788f614648df8e171f0e47642d187d51046160448e91dc8a87417423c9060891b41748ea848d14e23dbc1fa8a651012167c535448d8a860aec144848d15653a2e1448aac9adb35b48478485211135b623d84792135) (q (ReplayFast.packedGroup 6 0x3b2468e85190b021dac0c68f2f050a011c02991f3051e0aac8e3834304aa01a41b1836b1025347622582c107ea385c7a48d1d1ecf09a47a3c81b10993b264ec82bb05123b24797ca5d155a2acc2a5842106c62abc27a8a489d930fd470b8aaa9d8f489426b4893864a22bc44944d79d8a168c04786cd057602ac8dd836502de1e5c8d884d69d8b168c04784770dbe123c05591bb031e3fcc4ec837115d528964088a2510253b0e0d88df30a6d37a66f48f489d83047c423c91f108d3a4e7c6879d1f11393609c812b1f1137ce8b088cc9bdf193432585b90c0d20b641688a511aa47fa672c771102923460b7921b053d22863b58459024a153c2518f870256346a434c04304b2085a26bcf7d1fd60fd46f440ab8156423423d909c81571b4c36f908e811f023c23f84830902068c05588691d923b1426b8cfd1be5135e0478483015621a44688ec319ca3b1c23f8ec509023b240d188a109ae3a4a450c44b028601fc41588dd11ea21f433a87970b4e1f5437991ed08b247ba434c0ab0346023c23f82bb10d204944508def1c9a3b0490e813720ad3b0623f81291ecd228643481250156068c0478481057628b46f78e5111423a7a728ce5102523db274fcdfb1c2604b47254dfb825204dc7b248698156068c047848108fe21a482d92111bf537f62d691e89bf7120423f8f2f20b537c648f88249aeb11a42d6849890d3068c760886899fb11b48f64cf79ae635d41a148ef8b52126244fc42d08cd21a605581a3011e21a474f889e90d3068c04780ab10d223bc44fc481207d02ae047889f015611fc2418ed08157068c15d80ab024a37bc055889f0346023c240848319ee228409c81351bf5135e2d491ed22e2486426b437f85ee0dfa67bc1351bf902ae0d180ab0b5247a404784830902068c055889f1dae16a422587d50de647b422b846922e23adc2c084d702de06148ce81b924322e9c5d98cfd19ee32dc2958df09e6313d429c4e75826a04e473a489f834602ac047848108fe227c798907e9e6711b49024f318b661232781c79d0ce9227e0d180ab0b5247a444f4e9fa3aa115c8f64e1da2360b2a44fc1a3015616a470e8499031216a422b85850fe6227a70ec1a3015637862d4849e913f074444f81d28157234405581a3011e11fc15d8de1024a38740a081451bde39d270ec1251f2205346f78e1c9bc302ac0d1808f090211fc74f8de1242242e26f0c1a31d3e023c23f8481015623446f0858b121648448584de19bc211b424e86f31e0642c274fc08f08fe120405588d103463a7c797c2bb20893cb60298cce9e1b1f5c15686c69e07166c4854e9f889642c485c8a331d0137867c88f9d1f36242c2c58de1089628cc70e4e8f80ea44ba468c1a30b5a2342745c3f51d153a1e2108e73865a0652468cf31034502ae0d1808f0902120c15d80ab024a23442d08e0d1bdf11b403a8f2e91a3049415d88d11ce637bc2368e87027a051489a8e8e9d0f37bc23681251d36052c89a8e869bdf37bc0a081451bf537be74d814d1bdd39ce09280771e8e38360958139026a386a468c12508d214642a788d11bdb3c348dd48d182563a7c03b81351c4644bc0988f0289af1bcc3ea84d70eca204a26bc6f30faa472c40888130e961f0c394852109ae1602055c1a311a211b48f680aa9217112c224879d121537a61b8829e9bc31bcc6eec46d093933d61f3918a91e71ccc7c3842f08cd234605581a311a223be15d86f302d2477a468c0ab034622862d091fc8157068c0478481090633d44348ec102de22846f48f9f1d0a37b405548a182de3cb41fa844b089205a46ee879d0cea23b447788f311ea247448f88ff11ba211442988a111a220ac1ce853900fe0bf42579209023a38340538e7301c537766f08ddd015639ea796c16f0896388c7cb879d1be337c433a4efd90ae06b267ac1a31d8233d277ac5a709313b062d391e89ce30fd41654cf590d2023c2408483089646a46fe8ef514663bba434d1970347023c4348cf50345374e0c48f3299eb11dc2418ec108fe28b482748698346023c240848308fe11dc4348cf51dca3ba47738e71030a374c09a8131027237e474691f51dc5374e23b848302de112c2248efd1dc61e7433a8dd311d93bf623b848308fe3b9477e807502de112c2388157132e1e5c33a88ed123a2114904912f1d193bf60b78df9089201fc4118dd3923a21146e9811e9ce3023c240848308ee21a4774847f1dca39c48dd81391dc539c6047848308ee21a477384811dd211fc77281a30896112477e8df923763b8c3ce867511e623fc45088d10a6e14e42c58f2d07de39c2796c1d1029e12dc7464efd889646ec5198ee290d3068c047847f08ee0aec7968efd10d206246d98139213d3bf60d18f2d011e11fc23b82bb08961124434816f031242a46d9909f0f3a19d477e88ec90d3068c7968077011e11fc23b91c901460a3c434844b2152427c7fc879d242921a6047847703463cb424091b510d1471e8e28d4aa36b068c799c077013e016c2d587d523a24752474c91911d121a603b80a3051e472422590ad214a1e7433a88ed123a21a48218ffe9e5b068c047847f08ee46a40b781891cda04d4224807f10463bf648e8845023e37de1b88ff89ba304d46e8487f914a21fa6e8c1391cd537361b18068925b09544964dc58eea0d0a485d1c70ce9) (ReplayFast.packedGroup 6 0x3e1628989189efb2094034410f820e043c1a145d58baa17c42e04f6385523b7a797c05f01493c362fb82329d9301f400080949d8f195c761c29104d13b0614b8df69d2706048d78e618012024a724c02f01bd38c632882970d612ce602f89c4937b17a426349258492096c1a1492380be027a48fc0950016099a48ec0532231246601c89bc922319a48f3490f825e4542486c75d225123e603a912a91c3140459c48b58ec642f22f7c7630bdd17b63b185ec8edf1d7c3b747cd8ec21f323e7c7610f9d1f263b087c88f971d843e54435884a10d2180c2ed06010c161768304915f0f1c85f437d85ee0df244dc8af1135229648c88b4903b246440e4015914a0052439c8a510e521864528860909f22944274843914a210a41bc8a5106d22ce48f88b290b7247c42d4353924a0d4a46bc9251245232649288e0912f249444b48179222205a463c9111191223e48e888e9173247447c48b7923a235a389c90f0e2522d648687128943231c2504453916e114a459c8b508a5224645c8452911f22cc229432591220c9240ec88f0649005640e80149033206400a4817902e005270bc077032537de24190e88a070f542814de98ed246126e9c769230d1e9625487a49b931da48aa4dc38ed245626d9c355227d2d0e3b28b429b5f1da48914b458ed22d1221cc42b0871029603b80a487070bdc1c1438185ee0e023f0c7670fc112b621684ac811301d4044408b80ea022a041c07501051dde3b28776816b0bec05a431985ea0c62301c7690c0535c63b490c48c0f1da430345ff8ed217fa6b7c769218118063b486008c0b1da4302443f885610fa21dc42b0875170621785c083c70be40f1409f80ee027a043c075010d021603a808484bb1dac12e44d38ed6134a26dc76b09b513563b584d489b31dac26c4abf8e4a455a47fc63f2275236e47f88da937b04bc05491a50101258602c8901808643b247ac51d1b85237602c88cd821a2236020806a813b0434796825b0492245c04e81ca907b244441e80be90e30a841a1484591ba2402416c6571159027648b8077080e0b4c1a1805b0139209620c856180aa15822b4c407054e0b9a2b0c0570685135e28c85a50b050d9603a847102ae38c2039c25f00e301c400b8072815711a42d6849c81471e7429b408f814602ac820847f0902413c82a8dd3014602ac04790530dba41446b79041090241540508d7108fe413c26b818f031a0d0c1b280531199135e23f8481234e0d967b190550142414c366904f0faa1b748288d711ade0aec724828909ae063c0c6834302521dd452e81690b460d9479783ef1025135e7b191bb209a04b4450448f808225821cec3250e2643d444640ab811e11dc36f90488147023c055848f09ae0e74412882d08fe028c0b78561241a3fac1b885438a860b0414f4561811e02ac24784d7073a2094416847f0d9a36ac42282bb051226f47f540a3811e02ac24784d7073a2094416847f211a1b748458daf1b56028403b86cd0576028c04f828f055a016c7f583430ac2483442288f48ac30aec1448a7b157a15842b48ab30fce2afa416c0a10576371c6e4887102de245c4168db3213e04e46f482c11ff2150e2248542905b1b346e38845057639b41448135105a37a2438d0a90dba429c6e48dc7014201dc36682bb0146027c14782ad00b63fe4503834310e236cc84f8845027223d68e2837105862a645558257050921c66e382bb05122af4556837d105b0b0c5558a95070e0d6c554421784ae0d0a107c217003a083a412c39d0156023c24784d70d9a1e5c43885b1014220b423f908d1b5636bc36e8825211520b605086cd1b8e372485486dd214e209641281870306426a050c07700ba0aac050482580ee028c04f82ab055a016c84d439d811e02ac247882510e20e7423f8f8b213e0fd40a2882d234e05bc6f448cd807e098403648a38ea61f0a416c47f1f160514224882d245d21f61ad80de873b123c438844b089242247be908d210e16441fa81450a6e234c46688dd123e23d443e88a310a619dc1ce8df702de466a6fbc2fd0b8601dc051809f051e005c01282c5046a079c1098fc090e346fc23f909f0f3a42a2412c08f0156123c91591a902de023c055848f00ee2094897920b1e56482442691f311ba0a3c43890431fd537a66fb829e9b87146c3994d6d84d623460078120904b3df4844816f1cc246840a08825123e214c2ca919a908b27641c086691e19135e6b6847f090242aa247c47708f21b7c84c40ab945a135c2478e4d011e123c26b844911a205bc055858b1bd20fd44228ec31b8521161fa84491c2e0dc408f8845123a21440d84e179ffa1e747fb4de99d2637a2055c4d7091e02ac468816f0576023c36683650f2e37a41fa8dc3031e166c57b8a6b08420d8c1b08f2d02cd370e6e1829e9bd311247a48de90582150a468d1a709ae0aec70b40ab891e135c04780ab090242947c790ad028a0fd43ce8ec111a2469a762c26106853b0624090ad214a1e747c78145089220b48fb448f89ae023c15d844908ee1b7c24790951f0a05147f98e17234e05bc8cd885306e23b0270bc289114305a452e44d780ee023c36682bb0a32168c7628ec70faa0d942c087b309ae04944508d1d08e2021400f84669a3b04ac09a8e1889af3b1476391bb0576023c36685a306ca1e5c3ea84d7031e)))) (q (q (ReplayFast.packedGroup 6 0xc2406f5363905620d403e800101254b1e32b826a8d3b11cc96346958d2a116434e53618d764d7e1178600a6bb00d44fe822906854d6e1ea87caa6b30ab40c38edea6af0a4c134535580b227129a9c47102ae153a9a8c81310221d2c5a1530b8076172c985534f88d216bc24e534d80be44929a5c77b0f954d261e683f8a68f1c5439184c2876b0ed41d053458cc21a629a1c6fb268311ac24b533f8a32119a99ec03b00f94cee0008080a6731bac36253378b96434a99ac7d50d914cce1f587e0a663223c476867491f3011c47c532f90ce221a125c6f104954cb62308696a65711842a753298ede45d41fb51cb8b46472a993c04502ba022a992c14301014c8e09b850d0a694c868838df10cae22cc03f807d02320014135531f88a6444c299531d8eca191298dc25304e60ba298cc7b70b62154c98bc4610d2540460b791ba818740440615315883e0ba28dfc173237e22f2989c83711890056054850d00294c460b9809290c3218447b530f8f6e1532986c1d903dd4c2e33990d700f94c2628688b2a60f067c16553058592025c981c82f10ed4c062d18552a5ff0a444179117220a4bf600592d2a5f717e41a152f986ba045297bc82f25cd440e2419102a5eb198436352f3906e22ea972c75b25c941468288890a4a7494c2b652f181fe0392977c4cb0ad94b4632b88bb109e21cc96852ed90e206360c6809ea5a34b4408e52eb8cae19cc974c88511214b9e028848301254b961048316a5c7195c45952e18faa1b0a96fd1a707ce47ca96ec18f234d4b6e2b692d9899210ea96bc297012d4b5614892d38cae099a48ec059098e247421d52d1801e099a882c48922094b3e1a5876ea59b0cf415847878aa6153c3aa87870e654b2e054929ca593235c3d052c784f2021a962c29d23494a1e0bd8591250d4b0e8ff9277106e2352960d0e921b237da95fc1730912025c3578845106947ee8fd806aa57b08ac2de81e2a56f014c4388925256d4aee17e81eaa5730d0c95bc1111e594ad607c84d8a1e719448794ec5849a3b12959c485111d21c604f887122494ac61ae83189087210c46a52af805e029c10982fd01794ab615582ad06854aae25d925ea553138c0d752a7831a063c1a1487187ce21c2952c4a9239947fe2c891fea54714642a652a183fa00d2389c89b0e254a7e1948194a53b05dc94dc51302394a6632d8266a52f14340b9811d19e206ba94ac50d02e646d408e486382221582120c88b10c60902949d0eb00fd3b6e25b8edaa523436404b528f899e12b2946c4f9035d4a2e2159110a51305ec2ca9287a4ee4a160d7928390ae20ca940c04300d549fe0848342a4fb018c1a15277890e49da93dc4af24f302a405f527782f6024a93ac051090605cc094878f8f1e024a939c46f0f7a12f42aa5271807e02121b9c37306ea0e72937c47304fe011c045526d88e609e4044526b907e20a2934cdbd1091499e0c08918a3b7010c8ed5265890e060404b526381be1d7407052618142245c8d4525f8cca198c399525d81be03843ae8316a4b702a409791aea4b3083410885dd063143a632d81d921d1495e75f88baa21311bc23385530cca442292ac8f50e661994233525391662362928c6610dca3e32925c487249503a6017821081c703a400d80e29ec712bc8b0424b9ec60aa405081870306245c125841905cd173e47388c90b9d493e2378693113f1ef43d688f5113e1cca926c3e106f9492e0c08092a493208c41788ea9083206c420524782de469a922d0e11bed490e6f88080a483014c0db8187030648fe4928068a47b1ec4399523b88de48e63db8692923f20ac411881b105e247a91bc00b012948d601d81d92467020487590fea463437c0384f7d84e63df2917c8eb245b20c46f8807ea44b00ec912457b894e15ec26a522583b24892915d11723e91e3e870808087cb0f943c787e0a30317648c052278b721802475c2911bed0c964758324a44b020490fd0eb04cd486e25184d4a43300fc04352159096114a906c6610dca1a5a876c04300a643b2905c50d02413df602186eb04a20b942b482e90546437c7be51ff8a1214d286fc11321bd47f626880fca2c314248b051f79d7e02028fac8230101479e37e85db0d2d38e63ea8e38a3bf011c1388082a3b7096403451d580b201aa8e8c00504cd472e3ea8580a39302a4099811ca38f0d0c8e2c0f301ee00d28dfc82f012546d64258833012546c62618554a34b026486c8266a31708d41645187804601aa8c2c1d904cd45862c68534a2b3436c04c515780b200d28aac5c303dd4546148913f1062025289fd1070cae0a44459801304cd005632b81d9002a22ea881c29122063b1a89dc017013d44ae8958266a25f1584034512b90e622ea2eac1e10ba944a620f81d2a247097c88cc10d00e143d612f82e6a1d30a7413350c5904601fa860c053119942fe3658587217b17a42648434a173077c01a50ab8a1a047a854c41f0dea0b9a84ec89b126542560a480390101422e33a908988a214da82dc7d51021415e0858924a0ab12dc29a5053924a01c27f9c10d1fe5414642286aea09f01640365045a1ba1434822811ca09b20744985049a1ba143409090458022223a820c50d1fef02a40904ff384a201c27cfc04304a201a2412c40710493e6e0868cce9f230aa48924f8f924a01b27c6c5f50d89) (q (ReplayFast.packedGroup 6 0x519c4618845098e17a4a3086aea8ef0b241a682caa8cf1b34a575421a8f24074a3e8ed5052e016423d86cd296e3de41b28e5d2972124ca108823267a3ef4021825900de0434a3b5421a8f24074a3e8ed5052e016423d86cd105e22e404b816f2842519aa5cc3651cba51f476a88bf117a37c44178ec8a96f51e480e947d1daa0a5c02c847b0d9a167c24988c3117a2114417809702de05ec83e9421a37a508426354b582c25242a59d47320dd52c60a6807ea95f166424954ad85fe2b7aa55c1d921fd1efe3df8732a93f1464a4f54a98e0a4202a53c05f051e4492a52c05f098d528e59c9080a9430c1c12b820ca93f16842c2549da6060b22a48c0472921526e3998f87085e4cfaa4cc5ab039d525e2369136a92b16742495493808e09ec043549184f6022aa47c6ed210152361f783c2a6af196c9ab548b8f521ccaa44c05f124610ec0b784c90ad9521e3ff81d4862b0d7418a5485892622fca41cdf1108e0204001929ca903040c0d7492d808624b2a3fc1e3006951f69a6892307ce05bc147805f28f240743668da1098e24741178037007e01040218e5d1e4e3ef4a3e8071046a4482a3ed479203a1b346d08da301fe437c7bc813b010220ac41489bb10ae0b240d782390b3e4204382906ea8f7196c0ec86af28ba099aa31d463012951e6385906f088e1c1c8405477887a3c9aa3ac043209d51ce2209064a8e303fc0da546f896e2b1aa36c7290e2e130aa35c12500fd51a60a1807e82f301340bc8092a8cf164c83e5465a4c612fc0704875802e21d2a31c835108a1ac22f3c0250bce131aa30c65b1fcd517e3188aa0a8bb21cc481545b8bd217ac7579064a8b3237c41b8092a8af20ac40d90e8a8ab43a48759094a8a711148325451888e4202a27c50d02e6047aa26d1f31da9512e01f90d4a8930a5c88ed11d00fd511e2868918a043104c810444d889a0044227812106e251164269443903609aaa20c15504ea020a090c37102720482a1fc1730362214c4288847105e025c048844900120472a1ec35b062950ee0aa8082a87305148cd5437861a0832a1ac151082e0f0aa19c24503be0832a18c0af02120392a17c137023950b688a807ea8570a4404a542984a20ba2a13c5dd0bae1ccaa12d3672129508e0dd8922a84317a43e286b2a83f163ca0ec4790925506e23d847920fd4cb622b932ca8331e7432889faa82f08742f7c5b70bdd505623d86d10925504e37d941188d6126aa07c9310f9950362ed847304fe4832187c211041e07841878732a817195c1b884531122212c40d8121001e4b1a044c47305020222a04c05323f646a2a03c46d11f15016286812d0239500e0a285912803142405153ff8dbe195c24991f9a3f219ca96dc509116e20bc2c8927702f6012c96d467d88de118433e8554a7fb112c33953fb89464fe607c84d4a7ef176c34a53f580d610ec078892aa3ef14dc8fb88d4a7e711ac2d386ff092d06260c48922a7e31ee434a530f8a32168c98753ef82864e1e9c3807ea7db11b4938527d80c249f29f5ce9310454fa69108606a7cf04d47494c51805e00740724c4598a213ec622532fa65e0c129f2c42b08cd4f8e02f843aa7c303c48e653df94e6299c2708a68a7bb00bc10953db8206293205dca4714c202ec5334c358c72131a619c15f01c52ace7508ed50b963b4a06dc47102c2022a066c0db019a00d2248c4911565138e26a84e296df30cc61a8b6f070e2dca61acc3307120e3461a53d784e64d12620c0a900724ee40904c3985ea31049eb8c3907222dba9ecc5f50d8a0abc02f84d5087d30ce5b88c33072630ea9ebcc41071e0e345be4c4185ee0bd46208c33072e2dc29e3c2f705ea4f1a672c7b319c94f560ac83be8637037418d53d381de03ac01a53d188fa02529e7c6bb098d4f3654f862d16394f2e0ac93c98f7615429e3c159082e1eec1de53c58b96396a749d0dd105e121c74953c385fe3a221cec6e7268908de11b839ca783174c47a5243a4ca2cfc41880032485328e65180a91e4d4efe07a8034a77b17ec21f53bb8dba1b8483753b9909620a4040431b8eba0c6a9dbcab31562139c55d47598f661d642a853b58ef64d2c3d193b391ae24ba9d8c47d012d4ebe028848301314eb683581811d994b3e39e92ce9843207c4944905a2e62412315c8951241185630a862b0c5e30829d5ced31cb641ec9338f24a75311849d3c7690ece1b0a9d2c061098d4e8e02480dea74302bc06f4ca39e4e40f483e8ca31da94e7e2e58d2aa73b02a4651c131167f4994470d0db235d138e59f88e1194613a42718c989947324c27a8ca291c313ec47084ef191d4e6e9cd939d0c5e188460e539da736308c3148caea73718ac318862518354e6625b9388a72f194423d888ea72b1b7c2494fd38faa3f4a9c9c91f00fd4e463698674a71f398408e538d826e143408e538b807e01aa9c4c149212a4e1e88a8534a70b016421d45578a1211e445945518aa2115c2ab538387ce0ac29c0c46d01094afe14b92bea6ff04a403f537d845a0adc9bdc3e707d2161207bc0f701da01aa87bc06b00da088c87b5379899616346475377807e1a729bac16104ea02229b9c08126e33afc48149fb93f602029b7d0df247d472628691c8a6db12dc8b0536b821a01042038413083249742b080af247d4da62399134a6cf261c24953658222) (ReplayFast.packedGroup 6 0x1dc020956f1e5a27f408892b72af6567e3b4843eab3b4d3415289231f22014c12f825b098e10ec55f80f9219d2476215805300ee27f448e559b84ee516a94cc1d9253149562379254ab33050c8ff457182de15c2acbc4792b2b144c44752b38a12196c95955938dfa4fda976c05325d956462898177023d563e029958d808243eaac5c2f505ee0f02ac4c47b1e51561e07980ed274556161c183e1224950762cb941cab07115c230869aab0322fca0f557fa6ce0202abec75b062d55ee3b580f9068555e638b87270bc54c763b4931caaef11bc3e08159132d55d645c88bcaae704bc08d557190ba07c2ab7c1091e5955b60768114aad70c34107546581ea519294ac12d25294a5e0969296a9f30b0ca7c4ec988fa3b22948c29d2521468e09b91a2a4cf144c9334c41825e310298cc46f2631440e02891029c631b4c718556184e655828b4c34b22d104862868120a89f04b4a2754c78b56531a226c01308994d960209364a6371c2c05551fd8dfa4c6a030c06123f9479e13991e68943109c250554988e65522a81c60b2a0550c60209430a9eb0d2ca7a5433808650caab4c3cd29cd53561e994d4a8fb09dca3e54178c22505a9e5c5b127954dd62389374a08304cc82054f3831e0fa4052532788e24c9aa5ac47129690eae1d594f286370d7418d43b58eae0ed2ab3c0f12339175633385d48f4b1dac3d255658cb609aaa2dc46f28b5558e20982e8a1cf010c87355618dfa176caafc7b70d2955762d4910caab716b49a155598da61abaaabc25900e15556284856caaa71aa42b7546581e2133ca3242f385e60bbc905517da2fa1b0aa75c04329d553a6039870904be53a424f55518b7218d46b7554f8b4a153aa1bc049286d55362ce8534a9fb206ca7e554b8dba19ca82bd54b00d6415c036554b80ae0154829d0df20a555261408086aa8f0024429883b017d55162ca84cb08fe15b2aa1c46b2a831c0c24d553f821a3e7aa9ed1a9270647caa9dc297224154e63038646aa6f52544c39468aa6b061c76255338bd632aaa98c59f29012cfe14b8b3ea7eb00fc02c93f4aa5f167c249552d917a20bc45f910705224bf4a15552b90ba21b2886c46b221954a60658034aa4f142429b5525904224843d15193885a464aa91d2cd03294b2e09392caaa432084490551f824e49e2a8ec6f70935546e212850908fe223aa8cc48725b5545e88392d2a8b305ec24385910a125162a8ac0450115438e14890e32855544e2d08496aa23128c269550f837e01aaa86c5092565493632886cf0ce53e460298f90874b0e94926509d87a61e041bb909d0f9545a6a7a9169259d542e239808aa803163c9cb88cb280144ee89d9380a17310ac03190b8aa1303c408a55078efa1e8aa82c73f0efa19c43d04e9f80ea38367068e9e81bb1d7406e92b0aa07087c35388b49307118c4c181bd0b0954061aa876ea9a70f4ca69498b88ca01dc4c582b2a9ff03e40cd54fd905601f2a7dc7a10c560dda700c1371c0153e61a6862d26531cf499454f787c20aba181c743060553d639e8300a9e70d64a78c757062d53be06a8162a9db00ac00c94eb84a20842a74c1c905d1539e3bd87cca9cb0f8436354e385220b2aa70c185031648faa6fd1b70f95005601e801491031dec1e688811106207c8db88a912521f341fc85910f4523460c089b684d3445c86e826904ca114446854dd8f46235c48a529189124a4487454638912518aa6dd31324c9434686881f0a85f16940e751a38a1a50bc8d1807ea9b31eec2a954d7867a0ae2a6ac7810f994f5e37593d6a9a71e042b187cca99b1d44a6654c1a982047240ec04d009e2072a68c0a90189533e1af8318a99b0d7c3bb54c386be1d4418b54c18892024aa54c7b7051151f6232845b0e021ee434c547990ca08eaa2dc7c10d315136215842d27c125964b48965006950861f3806b00da03dc8fd811104460d0a58ac2cb22360202588c0410229292ea1086f3210a51e480e8a4b051e0a5ca264a4ba8421bcc84287052102516ca3c947d20fa169c5258acb16224d846d78dc90e322c3ca6191271629292ea10947d20fa169c5258f79093211a42cd9076a8fb292c7bc859528421c14a548ed528fa5312a54d4c128421bcc84287052102516c5258f790d9a05ec04b88351066211446d86af08a215b426494a9270a4192a5fc4570931292ea1086f314954df6166911b00fd292ea5f907d145a3b54a1085a928f24074842829726fa126422b8705298a016426394c7299213fc27e84f114962b4c56394cb8e9e449aa64c22f056d531e3ec818b0b095316a299080a6fb52fc83e8a2d1daa51e480e9085052e50842d48acb243a126483b845726fa53140868f27098212dc57f54c594a201ac27c804109822bfaa61c07100b2131c0358227008617841318b0f06d22c563128b14a9831214a609084a97f508490e90770b1a1564a3c901d297e0164a3e843b098e3b54a609085052e1c142d98acb26c208bc39682b706721352a60c6f3284152fe83294a9a8421114a545459a8b215b2a5ec83711bd52ee0c091af21b64ebaa5cc50d06e204847a39356a91f0d9c1a15421a0de5084223948ea96f164c24954af812e4c0c16552ef8a124bbaa33c4b71e4d5186021830704aa0832a10d06f28f2407436690850e1a11eca59805928fa3b5414b942120ee))) (q (ReplayFast.packedGroup 6 0x104af680e705f60d0ab8ac25f0dfa09dcab1554f8a32054caa7510d8b424432b89c27727e15b3623085549de311ec778536b821a5b349b55711851e4612b82d3a72e095c3e09b8f94ae1b05cca02538d814e4e32b85c7a70e651a6e3e0846f0d351c8e39184be8cfb1f0433e570982f64b9a431c04100da218c038570786d60452b82c3432de20b9cb81c3df0d8d5c063d48810ade30a8cb7856ff8b4e127ab7ec4010ac15bee3b487650c955be620a82e8adef0d041978114adeb0bd417c820cade71054b6f56f1854e0d0aa89c4692a25598617a9660addf4a9c79756ed80920c34b5d9437005e078489c80e6add709bca1b514780ba451ab74c41505c543d620f870721e9585e38a871f0ece585ab73c7150e421d94b72c5e50c855b8e2918466adc30dac6f756df84a61c1c1744a37882628dab6ec709235201cc0dfc1bf093d5b6e243888eadb309bc17156d782b20ef2b6ac8852d5d5b4e2f28648a42b144c90a925aada3094ca3a56cf81fe031ab66c8251f3d5b2e02c8068ad93142429956c7851e17a4b2656c3861a5b0ab62c02f003a039ab61d631286d5b061b793d4ad7f441c13356bd828e0202b5dc26f2ad55a8e20996a2ad731d943b38812ad6f075407681d0ad6b1c2cb5356b38f2e5ac63e28810ad5f19443688674ad5b19443688672ad570a7448fc91f00f95aa62688342ad4f16cc24f523780fa20ac411881b105e48dc9694b35821a2cd2b52d0df225d5a8e13782e8a8330534a0c56a1ad3a1d4c326569f854e1f5c364569d8c9a192c2dc85e4ad370dc4b4cc13504d247d2b4bc4550939071e23485ad038d4bc6b34817725e15a563b087630d595a4e020968cad233bfc02f842b00ee01044fe968cad1f10143ec8812ad1b014c8f99421a84246a2507c4690b5a283a951c4690b424a8ab45c2fd04195a26aee84d30e36128caf6943102a20c5ab43c12f2cae47d2b1cc0532c6e010c516842b1dfe4a84b1c568582be57b2b41c4852b81579e2ca95e6a553137495440c3801e075c0615681825206baa93c5912a4d59fe02990e6acfb0dc4134567b80be10acb1b92a124c159e6029963724c13dae09a81291ed54f260af93c8acef02bc0ca56758a1e223ab39c47f2b2959c642295b6a77304a49dc9668acdf10bc0f08034acdb34cc69a8ec4acd70c1c1a14bbb8c4e2eeab34c1292539599e48387caac9b11ecb26566587160b2ab31c987267959861ac8342acbf18e4386565da75245daa1dc0472875596e02f84c7269a08bc9c156598612038ab2bc4852b29595605884beaca7169428c9220aca30dc49ab46c18d7a1b04322564f8ca24142b26c6510d5d282e5058678ac97206c9695649a25a0e0aa1dc27b2875591e286962cac8b1dac3b38586ac870a4c32d964183b244aa0c3c4c7124617e40c3818324633b14918563f8f3a04e429b563d81ba0c643ab8550ac77164c589563980ee10ac9a68923030e245c9ae822f0f4a10fab1bc043022640c2b1ac22304c558ce328950cab23128c12e80de99e304acac88cf12bb5488e0539222ac6300bc9d1562f8ca2120444755c582065712b16c79d266121ee42b887aa9371ea43d9949a8f231e441c0562b8bfa10fab14c12b2b230dc4ac855e588f25792b13c7bb260158961d980e2ac4726f4adb562187ea5862b0fc2932b75587611a8212ac3704ac0da55fd808e57f2980c5192601422e3ce814521151f6e3ed8794ac330a4c16545cf8b6e173c2f652f1835e029c97856178f862032b0ac5092a89584e1fa812b2ba213d40d655e182225782b08c50d272d4b3619c92cca8171424a05560f91da0014b06d11725a5582e1ee83ad084158261498ad0a8031424a0056078a1a44aab02c7d50b46204ab01c39522d13d9e7b3811aa2df45bc3b7560185ea0be410955ff865a098aafec27b2be157ee0019404abf336f405e55f78db225d2afac03f08e249c404395f382c20a128c8d191059157c60ad8082abdf0bd417c871d0e5e177c10955ed8082042405780e0986704441848c32abd70cdc0ca55e984aa09141a155e789965702af2c6512b29578e0768342abc30c2c9d155df87c60ef2aeec109015e03f2aedc1772ba1576632b9184abaf143409c940aa1771b6437090baabab165c4e752fb891e4bec26355b78cb656daae9c02f04195746095919aa35b049c8d655cb8a1a572aae7c8610ced4cc632886d32661573600780c4ab9704b429a42ad855a063c05255c9aa36232ca014217848e085aae3d495208a22f2ae2c13d0369451e2fb9146ab8704ac1b893571e8e5642ae0c1770a2615b2adfc513242a4b2a50cd4030f3a2862adec74910f156ee1fa812b06e20b2c134887698c30fd41b88c60a4a714242c89252ab730c3408a538392464e0c9a655b785261abaadac3dd084156ce029803f234e50848f951f9a3f25072ad8c1450b22500c6f9919aab5f05040d852a180ee014c02189fc8417082c95040e9803603a2127c24f0616083a0c6c05b031956b628681370a6d3d9620983c29dff1da43b5805f087d19f623786950cfa1a6a6fdc1411bf53bde77f814d02923bda77fcf65028e3bfaad5c4a3097d56a615281870149569eace807083134d3415282a10312017cace84c7087601c43b4825d0e62437aad2c10d1e59568e7c981491e015686ace934d054a0a84491842b00a6) (q (ReplayFast.packedGroup 6 0x21b483c8dbd26ea30dc81f537188ee195c21295bea5db3e440c48fbf235205bc9768f7b145a3e1483f52ed82763e448f98fe9235205bc147803d01024ade415881b230a114448c51fb829242548fd88288313014c03b81891a564adc6be842b269a27f46a1828f006e00fc9b88cc8a56f34ac2128481256e47cc6a1828f0cb607649768cc91d1e581c6c652ed851e34ac01d9370a56f4adc2208d84a56f341c69583330e5e3e4421886070e3a0cd402991f3256e33249bb803f2e8e512c6d085e521f60b3c1688d9b00d25c1cbb352b7a3e6350c1479299103620ac84a931b1b1949062e58b1ca0a704d43df4cc18a2605dc09484852772020400888231be222dcacb88bf0ade1a84a0e409d99820104ad080532b52569404e892504b64904b444cc1831a4bb419492b68f7f00ec04042a18cb638ba0c4c18900a60a8489242a588823f7a150c04100a60a8415292b92dc224920c4c053031256a48f991a90542060c8294605aa6641b20c4c189007e014ca108cc0831318143df81892a8639720c4c7bf0c0a0624ad3d5431f7906263df860503125cc4aa1976923e60a9415091a914961784832959d27c6569c9cd836b2af55da6aa19080ae630624b9884451eed5cc68f981892ea20a3c2228fe52e623c9246fd5c1109e237a737c4451cdd5d5682288caa9fb01a4195956ca6e3196ca7e91848f7f06243df8fbb088e3ed23dfc18926e25db49b881890f7e396c2218e528f7f4dc40c48053224a0a3c3df84431e3a3dbcbaa90eb00f54dc6ba88e551ee23c7c09d9371269a3f7c147972ea6e30624915d05d168f111483648718c4218bc98646058cda06242f08053168e096cace92ed2ed648ac8f991a9051e0b54438937101da18125a3c189168e48acbb4976da69a0a3c22387bf9cb63c947dd8f770f7e3f92bb4cb472ed15dae368847b2ed65db4b5685cb08863ecabb6c6d111ee221475f88c32eda50742218f6eaedb3c8c72c807b1ee95dae72d8f251eee41ec03d859726cd5da60c4922b2e8b111ca99c44120c52d1e0c48f9123e646a41508b471d5e4f8cad3860101e21cb426a85770e16127a5a3d76b00e118167c891f3054218148d4816f168e5d14a899768968f172c3678cab2a662d1c2f581031edd5d1698d9744aed746a4ab6836b01da06248f9828f26e23e44150860502de0a9433685e12ed606529b8d7510ca23eec7138f3d1e0a3ecc367813b090217ac04093710d5d5dae38595132ece5da672d8f25288e41d2bb3c5cb0d9e306c655861b195d5d163289744aa673c9478e85cb2a655d967bb9763888a3dbabb0ce5b088a394abafcf25088a3c72ba2d0631eee41ec83a842509025d12b99c5cb2e655d7681d8445206548ae8368e551ee23ed478f8c4f8b9604ecb99418984be47840c44c37807a04f49154be1986e2f840f38c4eaadf0024915c2ff01791a3e07884d8831348acb6e81890d1e52cebac8e548d1f1a3c91596dd145a06243289751296655bc2208f1caadf28b40c480532ade5d6e2209060aadf55bc14780a52e9b05bc7c2556f825e5a1c04084251056206cbaa54b39e3e41acba6905ca4571a3c9158e2729661c1cb9b8e552ade105412f82e7051e4a64717556fa22e441c47688fb2d5a170cab754b3ae6e3954368866d0e0e381470a8e45027a52cabacc4411ca548aeb9b868f2ea248ac7da97591e3d55960ec9564aeb35cdc3288f7102760204415881b23e65ca6b888fdea4571a3cba897292ea21a3c383922aaa5f37c445f952ea4575d649158f3caeb31b44328813b00f622b441585c3108a55ba915d1f31e8a0a3c09781d924564b4ab94cef90b3e01f4b63c987282955be12f80710da25ca4b638646a967058c1458b788d1f1a3cb6e81892ade52cababc51302620dc4a22c1d90cb65112ab7c25f0dfa55bc0395445a88a3fdaab7c0532b52437c150956e8d1f5cdc3478f2720de3de472e813b00f620a442b81030b3e06bc0b7844112464192ba1c2ff03e11a3eba182a10d1d5d567d992991fb95d4e2208f6eaea35d3c702803d1c4d5d3e01d80391e095d362129686a1a3051c17f90d1010157c613a95f0ae970104ad2814f23e60b3c041540b8266502aba4cf4702355d1e01f805328964fb48f991a9059e06dc03451fba2264db2660c05323f6029265fccc1197e0d0ab7ac0432de95d162659252ae87097c37e972900e15d0618a80709c9f393c0958e1eae7f05941e1573d830658e2ab7c053014a06f4173515f826a457a95cd56f25715ce613b9738ae7703b40ca5573815255cab9cc7012df15b86084806aab1f0f8c1c1468f84be1bf4b7d805300da007c038958f1f2201dc04f80ed0d1e04549f196e0ae6f47cc1509543235243b47c8958f04be1c2403896d3093e03b4b838def2d3a4f8c38d97358aee1352b99c6510d9e22b23dfc7bf00f55cc609d972f81021efe87592988f5f1ebc3df56d38eca1da438a87212da55cb69b3807cae570a2c170468f81da1bf408a836306d60ba432686810d1e119c253857d09a95ca602980a505ce03b4b93c36302295c9625d80b101c1047e08d811f001e1144135572387620392b67c25110ea083c7cf82fd2d9d5c8652d861114dd39860b98e612809515ea2b8080ae3f0cf41958114ae3b4d741168342ae330cacb8c571b826e3a4a33ec2770cf95c6619482b8ae2f) (ReplayFast.packedGroup 6 0x1b846cd833308a60aec19882b1055e2bec59c8ccd0d122ab4573c2f510d234aa556cd1308a60aec199868906620abc1588b39103616741478385088251a44149113028619b41758d49196a4614228865f0cba14d429b87410f42249c452c4b1114928563708e90942333fc1488d568d13114c6898d6707ea2bec15d8aad05060cc4193842106660be417a804314220abc5738ac50d1a1a241098af904b21b846a9829119f528462298d1307ea0be417b82f500864a844fa89ff071e285434686890426284412c86e11b352ab65568d66979317d497093d8955b114c68982bb06620c9c21083f5155921a613e85db10d12bee6a18d1308a60aec5e49493118200fc630847315f60a04b9b808b02b635f46748d8d1a0e11dc028974695f7318422982bb06622f24a49832708420aec1998331055e34ac6b38ce904fe0fd457d4c6188a60aec5e4949311820cc4193977d2b8e108463084771b42359c67486df07ea0a446b5c173295d318615d833306620abc17b8cef1ad60a4463055c7807e1cbc38e82f905ea09ec10a820d04b2177aa49c03f00ea0c9c17b82f500a628144fe9271010e255c4a991a72c16256c1c38d2b2926359a5e4c4532b8e0aec1998331066a344cba18ce9055e0a440b9976d050206445e4576d9a260aec19883270842359c1fa8ac4ae87344c01f807505760cc4193805313fa55242108d672be30fd44ad55c783ca230401f84530576344c6d08d7d0dbe195c23b95f119d2014c5029271010e0a148d3816102de571c6c655f183b20a440b9805123494c0e1c98bf09aef2a9c55682c1157135ce86c95d89a7f049ca984c2d9096472257dc29118592b9e17b82f515b72b6c573838f15f534966a484431aa534069818e7098db0a4454b4a819a62110c69d493f872a0e2c63644539ab25dcc6898d7708a633a2460c075127d114e229812900fe11f40b98823105e024c025807f1052215c2cf8447035e03fc4608d9b0082097c03748c1aa62341a459c1d90cdf00f4ba1445388fa05cc680845319a604b428697852ed9114e1988335032205cc23e8da11166049c0548d8d0b3a143494a9405001a212c86e88c108a6232c3379494927f00fc8ab48b39b4201d40b9847d0e561c7417c82f705ea0bec01f8941127e2a0453f80350096024c418882f117a22cc68595f10f8634946b948b3a3c611f42ce812d0a1a5254459866f8cde14da692c38f15213406198833503223324238978726ea34947478d009a4b05cc17a8a7f11f2349417f8d3eaf0f4dd4bc3978986e2359abc3c17305ee2a02bbcc8bd282935de68997731ab25de46bb4ccd888233326bbcd77196e05cc1988327066a0ccc65f819105ee2a041b89787198935de674812906620cd40c8847d02e65e2413b807f104620bc86e809725ce024c004811b1a860a741b88d791ad64d542238d76af1305cc53d558b82be562abc3c27714f55e1641790dd1cc15e0e14e97818cb6247abbfc4411af95bd613996f4a5ef4bdc4114db1888236c2bbec4411a615dee2238cfaaef34ddc6ac577782e606bab7ac2512de9562e3e0958aaeeb11bc9455773813a3562bb8c2ff06e22b62bb7c2ff1acd5db62ce8851119606bc27c8534aed71cc419a84d527c54ce615486612671455e17c82fb0856455abb4c42b05f20bec020915697470d1c484c387121222ba5cbcba3071e2e5abb3c29d1a795d2e3a19506aa170a04a85574781524a52b9bc1610f820a04ac55731a1ba0482a3fc05f085601dc9f184c70f4a17e4a3f572f8bb24952b80d33d2de7435cb5655c7825a571ab70c00d272d56a638384d1099a17cc2fc95a8adbb21440d74d47828a351ab44c7ab2b7d58f6a868822ac0f0dc47ef55bf902a20443ba87d9068556a689985a319ca1ccc3e99700ab431e5c5a0559d80224a722ddc5bb0c0155c63ad8732aa67079cb5653c18bb24f02724ce49286d549e02295f0a5db0764976540b86ba58f2a00c26f2de533062cb8cc0a5db02a41b8881710da559295bc3ef05d143b61b8956484db003c136504d86aa08ea7c8c14b1a8f1e7429d4d2fa566232ca93409da1da02720c4c3f32099027604e81891f22369a0c4c09d1dfe360421281891b124adc5168d971a5e332c9bb803f2e960d94a208da31a1236446b48133280134be04e92b70312362477f8d811a5e4bb401d8a2d1b2e3bfc6c0842504be56946848d470cb65a1a95bc09d0312362477f8d8109021094697832f00a6345c95b8ccb26ee00fc6d18d470ca21b440ec91f3013e0a3ca3d912b0bd614346cf8d9104be3a3cab68068a5db110c6cf52b7813a34bc01d91f31a8e0a3c094972e8313027477f8d8103125b74b9b4189888a367a04ecf91031236940c492ed013a3e448338e5f2b3a00fc827409da5da062495b809d145a3e44833907f1e525d3449152b7a5da06247c88fbf20ce3dec491934d2b423fa40b7828f1e524adc03d537190c219ca46fc8df25954bb60c48f9125da3ca404e9692a5db3e440c48fbf084a4bb472f9377007e42147f4953320e211dc9b88f7b145a0d94a20907f20f2502c81f55339f223fa40ec9377210a00fc01e805323e6512c87d828f04ea420caec903f0b9621b417f9570a6e33e447f49377210a00fc212805308ee4dc483f818d25ba47cc04f8925051e05bc03480a9024e4b44aec80ff0a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x343cad18e1e9a1f343c73b813b1e6d343e09f81431c1533fe3c0837699f711bc3db839c953704dc0404a97895203d405a487395462a6c1608a96909f213c4398d6c99f306a46c24cef888e366cb68977e99bb37c403e800726412b0606284f501790ebe0228e8f029e32ea13cc1a905ea36841d78d5904f2350c66496f5013a34ac674803b00fa20ac42f881b21d2369437588811b36110c4388d7d15c62ae44b8976904ee5dbc68343af9a8606a41d78cc91582014c51688cd1b2a341c66ccf8515cf05bc8d44ac1875e332415d8333066233a4157829112962b046cd8443142a35f4695804322ad2b0615d833306620abc674829112960bdc56182f5158211f41d78cc919b235f491788eb071a20c46b38df1267a2b9a66cd35522ae369401b9780997f17a4adb43af835211cc8988089226e34ac6b383af1a0d09e66a182f724da09e40aa9789155532ee38e873105ea0bec25f80e69793001487f4b258082443a57dc27304a6176c1074ad785f20bd4024821295ab11cc89b408982aa0222569c66108de4cfa566c4cb12c52ab61318068954308e416449278c2618b455042e185720b82248ccfb088633ba229d0ff052647ac16443af85ee0bd4bb841a98922368422981a905f20bd436f83af1a564a84021842b1afa33e44158885196a096410985c321e2350a1d7c45317921b7c1d78d430cae4c2c6cd8881a6aa5dfa1d7cbc908a6344c0948da5246a350a0d4cafb08a60ccc1988327066a06a41d78cb7052232fa1d7c92711020ebc2208cee875f111c1d7492788a628440d4488188a612440d482911aaa1b7c23e8d0f2a5e114c0d4829126fe343a344c8bf117a37c44178ec8875f4d5467d41a988a60aec57d82f506660cc41578ac109222a9c1448287070a07940d486cd0dbe1b643708d231bd637948b48ad30b3e2b2c40387ed158a1b24161863b152d06a657d8453057612441998331055e2a9c14381e505120e1417a8ac115a21a240d48acb10062b4c2239168835322041c28aa705ee2b0c17a8ac10b3a165c0d48ac5075e1fcc56a8ad72e964ecca6a41a9910221dc41788791be22bec0d481a500fe4ec465b488190ee20bc43c8df115f632ec7648cdc8d13122c22982bb09222bec1998331055e0bd45608aa705120e1414381e515a251dc16586890d3e0bdc56183c712961bb44408aad124e2b2c3f888030ffa2b5c5698ad50ef61f2ca7a918f12612ab6221804322ae3462493c69f08a60bdc56182cb078e0e1455382f515820cc419a81a90b3a34c452f8199076e1f5456a8ad70e864ed2440c49115f6114c6908de519b233ec6a9865708fa247ca9680050002124c0d291a48d131c34304916915a61fdc3f5880315aa2b5c565874311020c02248c45305ea1a245568491124e33e441589bb164a28441648ad1154e2b0437c868704fa2afc5668acf03ce184469d4a1199fe2842698c2cb034a29f267fc293052e3382630c27d07752c9667c882b1376249c248868908a60bdc17a87b9164a1be455f8cb518c20b2c16483ef077609f4a528ccc98c333fc2488cf91be222fc59286f9196a249c55f8d1308a63184a4a847b294a36fa67fc49119f237c445f8b250d121ee4689941d1052215c41589bb124e114c17b82f508de33fc0928d3907760fbc3f982cb1a62475c8de4d39892233e46f888bf164a1be465a8d13283a20ac40d89270d12114c13e867f1a92378c6a78d391a624a626a4c46f00ee1464233842b1af934c66f182931a9d33fe17b82f5077a4c041f78de32c32353a67ccbc926fe344a592c92709222ab468984531be222fc5688b2518c2525423d8da498c3377c1498d4c964b114c6898689155a12443dc882b124e206c6f888bf283a2c9438e873108de14642d1930102be130c2a64b259bc6353c1499299186209f469c4927955a19843738cff08a619b43448385155a12443dc86e7124e1a7c5e48d1305ee0bd455c8aef15c62b44591827d0efa1d0c66f87a1267a24846f891b7117e4d6ca0e8b250faa33e2493c2f705ea2bbc5718ad116460f3c3be8743052253ea2bfc57f087512462298aad0d9a1a2424889270cc233fc29286e11792344c6308f8d1a8635f46748129245d33fe19883351dbe1b1c3ea8194924f114c36c8da48923114c36c8da51a2634c467f859d08a60aec3368689155a1b843dc89270cc21b341998327092235dc13e8db105820b0c6a48a969b6f019c03280349b631a2455686cd08a60aec33686e10f72249c2488d7704fa19841998327158a0afc54d8d4984c63e34bbf44918cc21b341d684910fea1b1a493c38505ee0bd41de8a7514c6298453587430efa201c3d08a73124e45cc9674cff8cc2114c37086cd155a33fa698c66108a61b843668bc9155a344c0a18cff9bae3e346d84aad8d121ee4199845305760cc415886e7155a2f2657d8cc8955b344c9bf8bc9155a1a24229828f05ee0bd441589bb05960b241f783bb04fa366c11c8d2a999b36dc11c8d30996b110c6cd4bc98666114c15d8331056219845e44aad8d120ccc22982bb06620ac433086cd0dc22ab4630833308a60aec19882b10cc21b345e4cbc92efd3186397871d1bae1ee4237945b0d2609f42f14bc986660cc4398833517912ab668984530dc20ccc15d833105620abc57d8c6128d22ab44154c6199b22ce46664aad88a6) (q (ReplayFast.packedGroup 6 0x2f9261fcc5d16f60e4461f4e25883e0b7430488090e02154481e85cb1e763ec471281432f69430e60c8caf85ba2ad2656c22b2655306e19b8925004e01b260ccc19218632bc60d8caca65708c4a944bb18a6214bc57f4baf86aa4caa5abc79d1a752d465a88b57175e159c5dc4b578ac6157c5d84b5196a62d442ae8b56953b166454e8acb057e2c4c5358aff0ffe14c42964b178196036406e952912ca257ca2684dd12c514b653a8b070a5a2c5abdbcb21203e1b4480a4b218dbe1b4c8384b0b96062c2c2708b20af6b2ddc5be852b16e95df6105957caa530364a94570b844a5c2a44ac781112a46dc67f829326b5461e023938090fb01c48c3887d2ef95b760b98e932db9568686e885124d91af635e82b0aaa705ec284847d0b3a20c445f88d9012e554ca4a4f318a1a3cc4ad6554782f64a24aa3926ca54756849514d4f80be353aa96c47d2a5a4e52bd9d10725c60a4c00992d2af6305ec96b548f80a60284035806d1a4203bca47435b83fe0d6abd7ca7309ee299ab85c22100695bce39c861f0edd4cae35483d50ede241c3e7448d8b4e12320f9c6f903e5444603b9110a5935bcc03f45d988b24caa02dc923013e016c26c45d38e7a4b3c964891483e707cc92f87b10bb21a520f9c6970d3217642e9970a83db07cc00281ecaf5b172c83a57ab8df6126a335c7170cd55ea69d790d904c94b1632d92c49e773da42e58f3aaf4f40ecbd2c3711fc95b8e7d683711f41322ebd28f7698ef31dc1c38c8a8b7f1cb4393852283c700cc0f1872d0e4e16fcb714c1d8e5a1c6425f4c1b8c2e307260ccc192f4e306c3068c1eaf4f189c30d8caa983318b4309861f18315e967bc85cb1e795e8e31d8de89ae31a7c6b8490986a21cf448457a18f4a00d421b80fb09b15e76236979caf3f1a9c841579d8e16126abcdc1e71f755e662d38ddca32b056c8ca5797850a4352bcac84f11ed2186986886121e15e4e42788d4aef306140c595e8a5b7121c0a192daa72f4e5cbbc579182f649b2a8ac46d11dd4fae081951e802b014400a519588e60a04a8a517f82de4722629ca9b189b04dc9f543ff87160fdc8ca950486b70d6ca7843fb87fe0c7c1fd4c4b8e7a45fc9674beba2ea4b3a5e7c3c9078e2faa5e5cbcb18962f342b38c52979731345e5855d179d31362af856318995e3e93b931328395e360a1813b1e3525ee237897aae970e3cba55147848e451ab39c4252ce542ee36f90baabab0674aea4e31891238c29a9c5a526a517062eb85c0ae2711b4a8e4cff87a633fa6bbc4731aed594e3809712abbb062cb29559380aa5772952c2732b2503d607a92a49a3706a468d4dcf84f2373a1b9c2ef06e526d693e89b4861f580418752af80364aba3c3c4610f0d5e2e2cd9386a6773abc236803f093618e482750558b32415296dd2db28b2208c99d54898a2652229a9c51926a55e262c99038af0f0a442438181227e4b44418800d01315e06243882f111e003493b577d80e2461c92e81ff01bd5936368964ca5f7016497d562f884a58babb8c137091205cc8228823264a00040019294aedf110481950e380020014871576d851e43d24e6c053139a498265fccbf29495da602c90e69c1722fc70588bcae5f174cb9745c183c217ec2e05743829e477ab9bc65125d243ca229c6d708a55cc68be82aea72319449c856358dae586614b8e90a48b0a5c92252d789124b5a77ecefd1065582e38296a6a30f006c8c355a385ea0d6c48b550fa352014ca87552f87720f0c3c58382aa2f04340a881caa7b316cc9ec54fba3f63c929ecc2d5093d4c86aec8fdc9b9305343df4c99896e2c0a609c6dd19390b5660982d527b201946e48d2119314a1e78884b7202d49e680c81811d61372660982d504461bcc1584c139826010c03680532d6a326637982b298271c149908c9927b20434366846908da0a3c60994812d6a372425b8fb720ea3a4480b4dc99e4a3c147488f10982711a42608dc908d61784525928708da304cba880ff24f25d7a943cfb7250e41d2609ce5b1c4e4f146095279a12a05244138dbd24f14a1e2e58c1299274f147134c8fa0be111483a44e5991e139427e8c929937009400e806c9827304c30e8c9a99334f640898705250d323e64784eb1931527669082b0a9271c8c69c95e8a903395c25b8e04a7b31bcc0e9807105aa36ea0e9c3db07ce074a9e7c72d04b94ece19a873109a94c8699096b51d5e0acc35d96a6a6433abc117876900b210ec51691a91a42060c26a872d0e62437c0388ec526c25a9a987ce5300a237d262acc550c32315a970c4832587527404a528785aa58d2936c595290148de09f9286a3af014496150db8302472486d92e6a21f0714035508b8276459403d497b8f6e25ea844d73111953e3614892369cef0a0406d4e1faba2214c4288e0b908e20bc7304ded905e44126f5c9bb05951a1e343849a9bcb056c89a4de3909e22ea6ebc6510da63c0a6dfc5ab20b536c62ce86df292a22fc8f18749211535de1408d6d8f720e726aac03f2a91353e9a693cf0935353636c847b09252276237930e87330dc4134889d073116f611585bd0c0535260b992e69a7701fc4158829110a444c84486768e471c543914d398e621c7425f466380920c3410a40ef81da03bc04f45c18cc61702698d5171061348e28c8dec9a4344941f3809e9a1f) (ReplayFast.packedGroup 6 0x79493787c310021fec3ff877918622ebc4d485d9169e2e045d68ba9174e2d84a69821b06aa0afc316947912612ebe5dc8b83174a2ed45d98b630e761aa4b338bae98630d74a788047076a0d6c0414baf8c5a54022ecc9d30ffe1fec40082d3003a0f7460d892706ba53c41da804701064b941ad8a730e76297c53b85d914e2296c536861f175d2efe2798a7293a7007417a82d30676281c4838d0f13a6453c60d83dd14c6036406e8083177e07fca6197ae977f0d74972890723e603745338a750c3a2efc2958a6b1012201c3264bbf9fc20dc481b42d785ae2efa4e9c60906ba0bd4169833b140e241c00e8197299a274cabe826317c5274e3048d0f299a0bd4169833b140e241c1ae801d13a64b940ff8be394b618c43148bbc93a73754483c0d502cd17665358a590ac629da16fcf730b2e41a2045c90729a900762ec81970392200440481251836249c06e835d0c1e0b7c03a8c3108be11644e9808b002e00745f149d381ba17640cb81c9100204946188c2308b20d744938c1b10120b7c4e99135062930c61ae80dd032e249c60d85d90392202440082df024a30c46a892e51c1e2ec47104e0f88e61a4a618c35d01ba065c4938c1b0bb20724404880105be30c46a8c1251aa2011c0414d519baa0c52618c35d01ba065c4938c1b0bb20724404880105be30c46a889d386ba4b942ec81c91012201c0ff89d29aa319b41424c31824a2ec6238927085bf04947068c230d8e0b7c91d92e508de1a622ecc1251836249c0cb80dd1762354470685510bb21edc3ff86c705bf0a2416f8e4f186204ac09a8e0e986304ac09a8e111862388a727d00d1c9e3944618c6d3052630c2727ce2d02523d0a712c45b08c6153a16fc2df207935460928bb101ba35442a88d689c43388409c903c939f164c4e74e21a07a04ac7ca4dd581b2020a256c3130196036417a95292cde117422f944d095935a66b4813902563dca6b4d037025a3d7a6a8cd0f1d1e2ec43ff87fb1a1e04941ae80d901064b941ad89d3a73619344e94d0f97624be266bc58f2a5932c6092940b062a307c30782dd011607ec01a845d0b092ec620582d28a5b04945d8852c98bb04e481a4c55826a38fa61fc1392019307e22b8584979713cc547455f98aa157c549855d150d2c3673a90388abf157c2b18b0c85a70d740cb84212cc2453c0de81c30392249c06e82d31ad21c5418c9645026a04e460f8c3f0ed63a3c2a887b705122f2a60fccd71d1e3752169d6450eca1dac1694c1b924e065c8a780dd06ba0f6c60d84212cc207240de81c30ed61d94b2282b1183e0b4c61fcd690272364260fc5510bb21ffc3614c19813e0aba5f1d529006a010c18a4b9d87ba06525cdc3db045a5982169c9a916a22e6c169460f86ba032c3074b9b86e235424d2c9a5135d2e66031962a93532e645ce84f3173526964d284f313512a960ef821085bf3dac5f142dd954a3172119c075154a3c6c0978e4a832f453c06e8197187e0e8411982dd100a5ebc3ff8c1e8467107c1ae8c3f063203640cb83170742477c16f8233183240d4827976e98330b743848c1914b932be24486512d55315e7068a5c987f065c3ad8c3f18ae036416e80d50106297420f8e0c98af0b7c16e8c5698bb40dc7228c5982923c5a61fc75b032e0b7c16e8c3f18af0c5443a8900987f03743ab819701aa20242a84c2388b25b3260fcabd07222aaa0cbc197062a307c38a82f5081224964928862832f453c60f83130ea208cc61f8c23083e432c8ef8d0f013a065c30e4c3f8466453c61190cb2816477c0e4809d032e30fa60fc41f183d308e129864d0c9608246114c5596322c242b38a88983f0d7418c914f07420c5c119809d23be065c60f8c3f9832187681d8f771da65e9430e4c2398360b9260fc2512df60bd420488629833393c09a81291ed12d9e3b2876710152d362ed864c886f10dc25649d393a63da4096905893a704ac09c8f928c3b05cc5a642338c12533411946158c3a185430c8631183d0b4e2c38b51207108ce1698c190466274a16bc6190c622d9a119c2d7046618242dc89010462016430149d38c32517a256c4ad0f2a1cca16bc2d713a632ba493c76707be598216bc2d70466306417289d304124f3416942d785a6306416b8c1b124e18b430d8b1e924f249c5514c1b87b61da411796608c3b1854658861d18450b4e1698aba977f2dac30e8bbe85a73064119820905a5274e4e98c1984a208ca5f2c0d521952f8e0958e20954b2a9409881391c112a960a3915e93a718a43128aa48c1f0c6438d80b48757051c79042d385ba4e6a119c0dd06ba0bd418a957d062e530c1d580d50e2a2f8c010802b08b6118c4b5855505a6183c5f28c191d3e0b5c2038233021d183e1698be306ba55f44b594c305be183a169c0dd07562f8c22d831501aa118c2aa835d2afa25ac23283170e32530c30482f513a60b7c16990cf2e0635ba4e9c0d501ba2f9474f81c90c52274a5f2c9af0c4e266a5f1cbe517c5183e30786210c4a32c25f1c35d062e1c64a61957d062a18245f182d918363154307862518b1306e03286030856306a5f1c35d298655f45f1939a98374af4a944be385ba306c62b863117c5306e3148a9497cb0c5406c80d506ba55f4a6180cb05ea03748a783ab062e1c5460d970b195a306416e80832186389461f860d0c4e))) (q (ReplayFast.packedGroup 6 0x27f2248cdcf11821cbc38e85df2b8e12446668d9b0472110c699449185760c9c1998263011a0cc454f939f055e31b46a944238c921bb421186f31b09108e460803f00ea06a413c83650922469c8f9805302de0a3c4fe8d7d1a860ebc6c6842308ee341c286813325a1192637686490de6249cbbd8cf2924f249c3798cc913523614148827908fa195c7c680050002099c4d6d0d927a126a63798d4b0dda26962238d52924f1bcc4938dcf0dda1b346ac8cc9134a26a46e58d4b0cae4c2c4b08d32935333bc6cd8d2b2616195c6a149a58de6373c37689a50cae34946a549a58de6373c37686cd1b0a33bc540930b1b35262e99e8d2a9307010caf7497fa1c601f24aec6f71ab119263249772924f19b437582791abd192632486e9111524968839184911719b4325c2791b090be6336827905f20bd411a82391a66010c8b5820c8c931b346d086f300a633246c28cf91a8646a4516912502de365414784791f0a3374683887923165692312c2352bdd12464608490802b109424180148c3b011cb00461599e60a446a545d9884a19d4476850d111d16e6572838715e508861488d7311d5007600e8417003a0d74adc82208abf10bc22f85e30bca1be4256422186360882296c795232512b622a86990bc910de611945a880b249408a439d8eb61792123c90f048e38240938e1a85af395c0998e0483f7010c0fd42d39da654b47f24247825a04cc6ff4233807e020a118c1292e1d037601c80dc845b0f741ed8ede844b43dc8924221803a0ea41108abb09ee2aba0dec251037908863b2801d06ba0bd4a668417080a0454b30824d10c5081e01f80da83f7091455241c1890e48520dec04310ea01b20cbce5702523dca08bc46b093103760a4909524d6031a06cc6f90d2900760cb835d003a0cdc21081c9022e0364122831481b30374110822501b2032c0de81c1006a25944bb84f312b907060168b16837b530c12394cc822f0d740cb801d066e10840e181bd0392037417a81fb022e53c48bc87e903be036406581c1201a081c118855f04665134031822c846304e409a90271d1e3902103d00d183e44d4aa78c3f18a9070619b8421037a070c0ef87ff0ff61fa40e4833f0382081c116927d04621b2411991d30d1e0b4ca4b93690c96185485390bb16150b4e58694a9276d08ce2ac868f0abd08b64b2803500ea260c4bf8e25127a158c586420792ea253c15f894483830cdc19f822d131625949ae895f09e625e208bc1fb06ba065c00e8337084206f48a780dd040e1d44a6187ef100a0c6411981c1022e077c19b833f045a262c256411785a6045c53e8a79057e2a32169ca9915de0afc56141c186ba065c00e83370842077c0e181c901ba154419f914f201a07041c884ad173608c4364852d15ea2bbc56186a9205908ce1ae8197003a0cdc210914f037a07ec57981171521081e1038233229e2bc41ae8197003a0cdc21081c9229e13cc5754233840e0d740cb801d066e10840e481fb037a045c5e58a88840f0374583835d032e007419b84210386072406e855115fe07ec1ae8197003a0cdc21081bd229e03741038bd3022e320a103c1fb0a5e0d740cb801d066e10840de81c9067e453c06e82f5040e0b4c313861b0c5a0b5c1c8900d04723ec42b08043021a0c64119871b0eb62cf464e87f319610b5e06e835d1406280463f8c810eb632b418c42d38a5e1cdca80891511ae2ba41c89506840f2f1408b8bfe83f707ec0cb801d06ba0cdc21081c3039203741038a6a83f70d740cb801d066e10840e1914f01ba1d44a6187ef100a1fec18c94cd03f6191c9728a5c83f7077c19f823116f500760fd8609299a07ec2ec89d30c1e0074169833b124e065c8a780dd06ba1874312839d08b6115422b84590c120bd45f182d70eb65df46e185b9086d1896304835d04c6019c032820503ee192431289b1135e00d2324c9ad12d600d21cec1fb0bb2274c00e8be306ba1d6c972861d03f618242ec89d3003a0b5c8ad839d244d07ee0fd87fb0c911e7e60f849c8ebf1aa49ad464983f61876400861d0bb2274c00e80dd14d613cc533461d803a17644e98a72840f2efc53341fb840e03748a7892718360b4c1e283dd003a17644e9835d16ea4b94445879f032e343c0fd810d062e0a3439a880b0df21bfc1318551135218744d28649169e2eb45d4875f16c126965a98bb516c61d7c5dc46498a563e4c2cf90a08c3b2eac5db84f3178507ee06e833b03f6274c4d284ad021a016440581ff13a60d7497283dd153a18742c3907b0df20a2230ec3dd27c21a3c39684a71dbe488430386490c392a762ac868f16a1081e445835d16ea4b942ec89d3003a0b4c1ee8c1b124e065c06e94c3040e07fc40294cd209e2d2c3478b5115392d2e1ee858727c21cb425393e90c8d2a762a88a9d169642425bdc93909592d2e24f8441213d2a7624f9019153a41aa3cfcb8116962dfc5c68b8b170a2e0c3a2877d0ac614aca7384f3125e2e2446b879f0ce220145c3488b8bb2274c00e880716f51d7e177875f04360d54a808913236e222c0be94e696f70374bd74b7581ba00742ec89d316ea2dec40384f116ed2dee06e801d0bb2274c5ba84f716f5274e0e194ee8bb32f942ec89d303923a3ca0549d38bb23a3c97c45d9803a0b4c1ee83c51836249c8a780dd06ba274c3ab83b529e2) (q (ReplayFast.packedGroup 6 0x206c41a8ec086ef28446b1976719c5046614b84892585022e6c2808b05f21b3413c866d0e1a597c08c42eb876e075208cc279046a09646d2865108f606a41c681191ab233a4695953b1991046651694a51992262c6be8d9510461094aca408b85f21b340458d59023236146d281a905d628b4bb5977e85d709e4199833105d60adc1bb8ce9071311ec32888ed11725a5447b887f105e0a5c7189105012e0b2ca3b83cd2dc2159440e877f281d0dde13c82eb2d5a5abc2e18377071a0e2421e882b104626ec422881b072e337ca558ce0872f11ec3289695105e0a5c7189105012e0b2ca3b877b079a5b842b28391903a503a1c6c8c12efd0e2613c866d05ea32dc14b8cbd2a660a1c61543778086580218fc5b711ce23242e841b980a237b208ccd851ab2022c17c86cd035204640dc81531a0d06e60d482f90d9a022c6ac8119278e0b1c0d482790cda34346828651037219d43cb8c3906ca0a220dcc1a911ee3afc8ec83651971046668381a906660cc41938335023206e418f812502a235e467b8cc50b3201fc4c38d4c863f06a4163c2f505f62c920dcc1a9029e0b1a08cc1a902320ebc13c8ddf19b628cc32b8d56823309e4336838503520bd40dc83af19a6046409292c90b862b5c69b828d03ce2aa208cc72b0e3a0e143e18119051a30e20dcc2790ca21cac38e866d070a1f0c51981b9023230e414682c7808a32ea0dcc1a9029e332208cc0491975022e17c86cd06660cc417b82f50116358c6af847b035209e43288119201a4f1c20b8d6103720ef41dc87970fee5abc47688f7222e3afc163827b056234f469390e90bb2338c9a68d5c858f330c84a813705ee0bd45b58b5b16ba24245af41b9a01a09e432881a9033a32cc175812502aa05446618d030a1a425445680391882208c4fd96110e7e1df4214842713a20d4c45483fa82330be40458d5f04f219b438686090e561c741c2811906ee0b1c6b087c30f3a06e2163cd5f04f219b40d481570511022e17c86cd0e561c7417a8d85035209e4336870d0c12022c18f8385058e07941bb828d02ae053c3e18625037219243ce88051012070c68582ff17ee2fd42808b2c837318941c681b9181d0dde17b82f517ba2f6c1c3838f17be0e340dc42c79b4a049413c81a90ca20e241bb8cc9070a19b4395871d02ae1f0c31282c710f21d2478186731a6e170c30e438984f201fc4158885137619d424882cc863f0c7c6d283778526350a18fcd67063e06a40ce83330662105c15882f705ea2fb45ec8bcf17d20d1c1db83f917de22ac3a1918f06010c7e13c866d03520ccc19881e51ace0554158828717b1022e304827905f2046404586570ca2355a08cc2f705ea0e248a18805037204641c7839116b5046617b82f517e20e5c5ae408b8c120bdc17a811901162ff45f88b5d0fe620143ff8809181230146038c030ef61cf4967852f29b9022e08c860904f206a417c86cd06ee022c2938531063e0f3c1e883d3058e21e43a488470cea18ac60687f3184d18ae9678c4b122a235c8e4974a81171b343cb87ff0fca1fdc33a89d11822303447692cf2b2e022a298c11905f206a41bb87a30c1209e433682f705ea149c298834b259e45a44898915110618ac5ef8c0f077a249a315c2f90d9a105c3f98d790c5630a44938be68c5733fc44a94ab23d60b1a298c2f90d9a30344ed8531184a105c3f989211af2309c8db889529ce0b1cb2b88768a4f20143f588031822302c315852712411e8e3048899113645cc49492cf0c5614c660687ff0a6118ae4028803071a302c2cc974a8a6330345b58c2510125d2c2978c1486ef0bd45f98b5b082e1fcc40287ff101235e45fd8bf717f22fd449a878107a61cdc29783770c561e8a08cc1a9033a0be417b82f507de04645f883c70a622fe41de877d1af224d41bb8897125e22a41fc8db317ee1fac4018bfb17ea164cab4493586660cc417a829305622fa2298c3c70ffa1f943fb8bf517f62fdc1a883f9114e149e8db859329a904661f786090352067413c86cd068e14c41e383f91156229c454918f22e646dc46b92cf02321e5c3f287f70cea276c61388ed2b2e535208cc27905f20bdc17a83bd1af211ec293974b13be2db408c93308a4f19b42938303124e04cc5ac452793be2db461293311006149c60b49278e860c040f282848a630fbc30481a9033a0be41998331064e0cd417b82f517ba2d744938c07077a24d42988cf6926b0fbc17b81a9033a18244938c07068e09e433685b1180624d43f58c090b2655a48dc9348926b16c417b82f5077a1cac1988c05101e45a43f081e5132e11c4146453185ee06a419a852f0a62300c5ff88030b56486c60284eb1801249e1a387e50fee30246028beb26910e2617b82f5124e0e24981492785ee0bd45ad838716b90e3640287f7181d06e61c28331064e0bdc17a87f30ffe20242108c29180e2fe46128c17071a4b3c5b68913037246dca698bc68c930bdc17a8bf3071e2ff2312c2f705ea484c248c2f705ea0e2c1ca8bf0884743c449a942a85f30be44ae82f90c921bb42118cb505f21bd46af442391821bd46ae42f98c92230437686cd0846023437984910cda09e46e58dab0c2a0be402892e08923230401f80750922068c4d2808d05760ccc19882af154e249c3128284934b023430a82911349249e4a792c30096) (ReplayFast.packedGroup 6 0x27d64fa838f13fd15062a080d709812fe6013801f00d92fde22a801f010e0eb40424b758b3a2dd25dcc953070e255a1aac3551771288e0aa93809437286c5118989885a10ac28084e713124f8450b4bf588aa12625f2c45509352e7e007800b21ba20bc5f24b97972e0e1c1ca8b9e97e7051c3df4bf18a1a04cc82a4bef8b4a2cd2049c47f00a205ec0498beda506466a5f5c0e32caa037a5f4c46b0dfe481a5f3c049061a09f40a88e4897cb05cca604bc7825e04dc79046a3978e1a8c0a08145027a38225f1c521284d2f7e80f8b511dad2f6e61e8bdd058630ea5ecc3370fae18025e9c4870a1245425e7c6d302320a5c000911e962f0d9c58b4bcb825e04cc71f4323858608ec19183fc97930fbc36682c310e50e2636983892d5d2f1e77b86a31bfe052c70d4bc58f161f0a598cb3109ea14046244bc386520cac193832f065a4dba5dfc255008601c464d835d04191a8e5df978d0d46392a5dfcef71c252ee68b78242976f474403e4bb586c60f6c3f9834301e216225d7c0f92e69228e34688a286fb0f8c1be435b87660d6a5d6c1ff287921f6020887c8753070c90142d986c20b64210435986b20ea42104bab86a20ff48ba96f2971b14642a94b8b88f252da5c4d27d087d2e1e014801901bd2e168c1812f024e38525c1c769045e0d0a5bfc9b32b692dee361822f0d8d1a8e09f81451c0516f62de8603085e00d2350c50908fa1674aa985570d461a8404b94bd0add2dd623e8e0b092509061e4821b069a09025b6c6610dca1b0a479c4bb097a23ca5b1d0772f5a3eda5afc6f92abd2d761fa814126f92d6e1488f8d0cae0014000826721b250aa5acd1f3044654f25a8c291052e3fa25a7c5132f0d2d2ea6d941e9417143409c8a0b0a6d2d26330846f274e464c47a9110967b280c8884b2d90564cf2592c7b9061a09f4a1a4b1784461fca588c27d0d2910de3e08436961b075cb0e49099212308a21bd45b121210da2aac51d0aa92c2e2cc8b0788fa5cb257ac5b10e0e2052579c5b129b12b3e4bd86f9159d2bc63a7912703a92bbe9aa965a95d34d9c99e4ae58d72203a4c3c07d130e4e5256bc4171b7d2b3e9e093189593060ca9a42d585aa127a561c82f0ca2223c006910495530a448904aa58ed61da421c4a9f8f2e4e4254ec07d153343848824a818e521c5c3c991b081b31ee406c4199865a0ca40cc4a11ae460382501c51b08c65cba500c15b2921277e28c85a31a4615324edc27d0cc50d2e1a58c4a93a71e9c3d8919293a31d5c18c49b196920dec5b8457d8afa4fe24d4c21b057e413245ac21f0d5622d218ac0d5062926962848485263d262e1c183bc93070a7496041bd84a206f464d8071041a1d6c1d0495d8de2097c2b4824c926b194423e829d123e001400089ad25a521c63288870925343cc47688f7105e3afc882800100f9249e2c79424922b02c4024815f061a12ec073490988c249cc95548e780ea00fcbd048d79a420652464c0630bfa131a45dc29328f522e613f932691531b7c1c4489b88da440244cd3d30229225e32b8f02912b105440648818cc21bacacd48718d9e4c2a42ecbc900f9207633085b5100f1b9c8f2480594b629c41618a648fff0f9c8e347f387ce578a180c743072a0c02087c2f5003a0ea419e8341062a043c90147518ea2533a07dc0fb277d0e9e3a79144847f1d1c0f3932f047d0df61d3837c8f4736f42e196ce8eff1e74b57472f807e1cae12f904e8e4b0384072830d02d10936126805700aa48c2126c06b00da093486f462b883e36fa29fc53f097d189632d84811175187605492968bb3194424488ba8ba30a741e9c03b123d0dde2e8869f1ab20274045833306621c941e9837712c209443158def057218921bbc5d9199235641e9809d19d2174469583771b4211ac6a197ab0c39189624f880705cd1876874886d10ba0a7401d84890d3e366c55f8eaf1afa17ac438947a86ef0f4c2e8869f01161cbc38e866d0bca18741bb8d9b157e1b3c7578cab0bd635f230ec72f0e3a17946ac85d10d3e022c193833504be187424f80710b662c4230ec08b0e5e0ccc12f904f2a7117661e9979d1ab10f4e6c282790cda17443688d5901161cbc38e82f519de0f4c2f28b1d15c60ddc0f3825f154517466ac8da50ba23614677861c8ba3174404596fe8ba317446d285d90c3b022c397871d1b0a09e433688810bca0ddc6cd86db163917666ac81e507a636122e8cd590ba23694a8e93d90c4917462e8861d0bb236d2324ccd1118236aa315cd592dea09444c1461d8c3a174419a8d59013a0cc40cc808b0e5e1c746d28ce91afa05ec4b09355151a178c6cd862115151896a8e84590116127c39786c50d8e1fd417393b304be4e146f4461d8ba234642ecc059276610ea2e8cd131b2a1cc419a843109b6356404e8331033217446ac809d19d117460bd84cb150d16de2d4849c8a6317a4b26452f8a12163c8fb4527818a13e405e449182520fee0b98a5887f317aca3d43cf8c2625d21c6c5e928f5022e1c6808b0e1636121c6c08b07a60e341e782790ca2022c3668cc926161c1c6cd43d399de34aa17cc5912aa90b568f982d50931022e045833105f20ccc15891f286ef4e7c6cd408b86ee0be40458705157d0f3e17c8da486ef3abc6be82f906ee0cc419982b71d5e1cc419a8acf239a10cc56443b9a956)))) (q (q (ReplayFast.packedGroup 6 0x1b8c0138385183236ec4f187d10c1618641de82f70a82140c4bc8953126e24ec27780b906951866217842d05ea55c2305c5790502170c11a801f085a182c131918101ee09e461d8cd11442352a305c1bb1ce5159e4a4819f0dc6157c2b3852d1b9e10cc22a801f004e0a1c042815b02aa01ac49583390a810e8e22a801f0746180e04282868acf157c371828512910e7e4f989f4821f067c11186e30abe0d84131860907b625f4219845f08aa007c01385670d322f7c4bc806b021e254c3018385073e174c3be89568c070f6c00f802700d61fac141456787b6007c01385670fd601aa2b3c2871291157e2af82031291157e4be819f086610bc215855f0ace306c863880c8bbf1d943b3880c8acf07944ba895b12da25bc39f8c9111c6207c180895303fe25222afc45f08661154349852d0dc6157c80e90852bee41ba2afc19f044610cc217842b0abe0964301455f88be00cc00f802700621b0c3f787f513c91506111845f004e30646dd93a7162d14b62198be489df184c51484ef1325140e5228995145514062808503148914ae4b6867112e9140e2808a410c1a28f2280c61b0c16184c51f4359af6e40721abc7810393599c967419f8866117c0cf86c707921b8c4be8981129e25d44b78503126223a48b9950312da13dc406880b12f21cdc309876f259e0d5c4a9893705ea08143ad81c90abe14b41ac44f78c7e177a0cfc19f0fea1fbc39a44e989d20a5c1498ea889d313a475a43c9885e10ac5fd419f92fa10cc371845f0066007c013803112b6253c4ba82c109ee067c1e48c1b0fda1b144b7969712ca1a9c8128597205d0f264a7897505820f2422f842f085625e439b83510a021b1411386030c1218d43b789050c8514061a8873707ca255c1c583ff07ee25b4455955122e625bc309876e833f1b8c4ad843312ea0b046ac8767085e007c21680270faa1f4c39985010fda15e42ba89791282258c0cf806b12761504270895e89ef1b8c4a7895b086625d41608d5912fa1d9c217842d09ee1f543e987330a0216ac7a8450192b610cc4ba82c10dc6117422a8033003e009c018881512ca306c3a7896f0a9a257c353852b205913de4a7895b086625d416080270dc6117c22e84550066007c01884f7195a140440a896518361b144b783e50d4e255c812902f0716163c8068af320591406216842b0fda134c4bc84eb12c513de21986e308563d4c7ac84f72d2e28e456644f78dc63d5421584411ea513a614e8fd0886725f4217842b1ba610b421984e90b5a169c26984f686070e5418144f7900614044bc880909d613dc5068a29142e186448684c113f202dc1ca834a8a03007c013806a89d32fd421944e79436139c27d84f51469139e4c889891331110e2738443144e140451744e793222664273898c89b710b421580f909b5110e27784e9146910ce320863d085e10ac6e9808b0f8a117c00f8027085625bc03588b508662c5c365894f0d56420c833844320e110ce4b787c5085a10ac4a08bfd04ba258c219856720c122d6215876b0eca258c4bc84330c3236e23f5c455003e02145fb83a8835700cc00f8027006206aa320c9810fe21fac39a41ab92b625940d589368c7b190431e88090e6b00cc00f80270062279231ec6ed0dc6009c31e91251a4236ea31ec95b13ae1bb437c863d0c821824217842b1ba61b8c019801f004e00c44be896f12f225b439a83510ede244c47282b3129e22d44c087f113cb2ffc4b249e3885a10ac73149d78c8218244a481ff12b625f44a981e52c0625e23a6c44520b9177e22f8455085e275c3a682030d32177a4f0c9e513c2278a656c5b32d2d1b8e5fc825f1959190e3048975085e10ac4b686430ce2181c34f86e2995b10ac2178bf91bd225bc656897504a232c4309860b12f2275c4b64cb197f210ac2178de9195a32c41678948996325bc4ba845f129e1b14bcf4cad85b6252239ac42f0e6a1cfc39b85e5147d27ce1ca838b13e5275e21789d6995700f48684c83858e4daa16ac2d52d1932060ce8dfa98ff0b54a0446bd87d21af2296c3df0a5926262798988973f04a45cf4b59813a2d62579c15915e526a631689a88c571bd43154625884a189216ad50f05a9183e23f95e681d703ac3074c6d8556451a62ac8dd2d2115f6253857c989704a49784c49ad7256fa61ec0392d0d30ee12c966c8f0f11643c34c39adf637ba618c13f1db530ae2d18d22984f1d94b0b4c25a1825a4a611d6f51ef9306e217842b2f4526562778994843f087c4a7452d88be117419d83d90a592436216890c982f300c7854c15982a04bc0988e44982b3c5c09a8e0498233c9c7858f111e3e54b47444c0f8eaa10b425f4a39885a10ac51c4c0d876e25225e3c3db2e05278633889e085af2f1c16b4321838601a2121d607206908f612183210479302e2209012943f1384513453f943e1d5429f4bdf88be1154320863f0d252d465ef8c0b16a20a747e74c0b9d4a0a4c7584a43a02e3f841488ece947315d4269461b9486187c51c46178c2e186c5224c098ece1e148c94301868e0c024ebc74d0bc5186e30d89d6980f420c7f2829d1da5301609a8137206d300e2418b5a98030dc408f4bff885a10ac4bc850109ce24dc9f089628c5f18bc8694bfd88ba51342c449dd8a1a58ba30bc6130c2e27725fdc2270c0d27fe4b786a51301) (q (ReplayFast.packedGroup 6 0x185c28082050bc5067e45391b7115645cc29583cd005a0d44013810f003e1ff43b7870f0e761f2c35284da806300cc087801f0ffa12b40184033803e043c3f38981005a009c2f4852b003e043c3f387fd079a00cc4a484e70f0225d44a989ff0c260722019c02d004e043c00f87fd0066254c0cf893122e60f3c967419f8a560f3401680270bd2007c08787e70ffa25d44ff89570c261f2c9678711122623944a485ed074a087a019c52b079a00b401385e9003e043c3fc87fd12a60d442178387115e4ca445586090a02463c3a985e303ca53d2016c01f021e1fe44bc4027803e043c3fc8979004e043c00f87fd12e9009e013896f0ed200b4019852b003e043c3f3842f085a26044a98945079a4b3ca7c891b1772219c4a482f70f160e94399894f0ea60e7c4d44033805a00cc3b4801f021e1f9c3fe845f085e10b41e486c706ee1eac4a4852b021e0e941678bb9201900ce295801f021e1f9c3fe84ad033e25241e484e71302254c34f83c706ad00c60cf835b129100b600f810f0fce14ac3b48757085e10b417a87330f1613bc3bc842b005a244c8db89810ebe1f2c6b8894e805b043c3b48757085e10b417a87330f5214ac1a8876f0e7644b44af4027803e043c3f387fd0c1200b44b7401f895a256c00f810f0066152c4af842f085a1ecc3d4802712a600c41c3895705ee1ccc3b587650866258a018c10f003e1ea43d987bb006100ce00f810f08ba115449d854f0eaa1eec3d4802712a60e4c018cd6709ed009e087801f0f521ecc3dd842f085a0bd4399876b065e1d944e8844308ba11541da8888803f043c00f81ab0066009c0188965062e0c8c3fb8bfe864700cc018801f004e25942568455010e021408796972d720c8c4a983b506b601a2191c4ad12b625d4087801f08aa021c04283b706962ffc3a583228697043c00f8455010e02141db84e7070e0d3c81a4323895a256c087842f085a35648068733070e1e2c4ab4317895a256c087801f08aa06ac0438085076e0aec47c869d0e6a530c3f1874b0fee254c4c08bc50f865a5c4ba83cd12ae1de41be41ab895a043c217842d06460aec4ad87350eca1d2c3fb87e32d2e25d44c08377079a1ccc4e987ab0ef21e2c4ab837d12a60d7c18b825105d206ac11dc39d12d906ae216810f0e6a1d2c3b2842f05761fdcb4b83770f56274c3f18981095a256c4ba87330ef20f343c5895706fa254c1af831703ca00cc018801f004e25941a587cd126645744988865128a0b9c1a6862321920ff411d8941035608643f9437d870e22bc81a903d114e1b44a6f4323895a256c256852d2d725a5c270810f12920edc191900d206a25d41a7c6df207a09e44e94323821e13844a484ad0a5a5ae4262819d06460d3c4e984e7021e0edc4ab89750f160df45e288a312821d2c4b683cb175625e2273c10f12ae25d41d282c1129d0d3e17b8956864712b429696b9021e0e1c273832313a60bd44a943238a5a043c2708949076e1f0c3c28975021e13844a483b7051a07941c384c5033a00cc00f8027006225944c0834b12a653541da835b073a24c44998937128a25b4432915d069e188c191453f86e23f42296c10f0fee1cd2277c3cd078e2822262c4e1021e3034262810f09de1fdc4bc44efad2e14b427789488a5b12b46ac81a91a3657c481a44ef895a5ae408789d30511131608784c50a5a13bc217842d1a2e1eaa277c94909de131429684ad0eda043c604916d1025131608784e1095a06ac262898912d113be08787570e961d54270801f00621ed40b680e5143651342778a3509ba28ba277c4f3143d139e087875712a5138608784ef09c21d543a584e689c312b427781ab03aa14b4087845d181225a449d898109c20d2c8b38d1e89c310bc21687ab09c21cca296c08b2d2e346a295c4ad12b5140e39c860d0edd13de0198031003e009c4b2810f08ba10bc2168c090e6626048b3834b207113be0878033003e009c0188965289a303c4b184dd12bd13863d48e0c89b710b429f44c581ae1d54216854b098900b6217842b005a17fa219c4e112f10d2e219834a895b043c019801f004e00c440087fb13c9043e0878bf8886715642ae84db12c50e76104839c87471b44721439f928a254c0f3896c8697158c4a0402d88be007c0168027006210ac5bd85bd0d85067e4a289750586256a087c43312fa043c0cf8949040614aa0cfc19f021e19b4371834b051a25221a5c19f021e19b43718455003e0a14043419f821e19b44be8433085e067c38e85e50a55067e1a5819f0dc60f6c219801f004e1504035434b821e25f4219834b09ee14aa1a5c10f0cda067c11184330dc610bc215880d218e0d2c193871d2dca098a1a5c3a3086620541cf819f101a0fa41a582230dc6009c1de81bb18310e8e087866d0dc60e8c4a4439f8866067c40683e904461b8c15784330bbe067c00f802728410d2e219810f073e0d2c1d8866d03fe1b8c22a801f0c050e76217839c873f117c21789e1040a1d6c256434b821e19b43718455003e009c0ff8bad051a44dc7478085120e01aa087c52d06961b8c4be843308be11542b3869309ee043c1cf819f101a0fa42ef855f003e10b40138dbb0fa2460487b439f85ea0bdc13c839f20690d2e0cf8433021e117c22a85670d2613dc40683e9085610bc86388150d32177c2af852d0446) (ReplayFast.packedGroup 6 0x4e8a371c4610dc5287e5ad8f0a943737c4883885c942f1be42ef4a0d828604ec79c4a0ba93a44924edc15113b60c34086963092eb04344ba4a09a45e3f9a473d43907ea05bc47382c494071f0458849ff897a4aaa4fec8b70c1d0f663e0815f04fa0c341e083c307b20e0a4fcc16f2a891a6e13e869a85e3198437386c285df0bc417749f582de239c165499984fa26624f9c6eb0cc24e9c611481f88de1b9c40f49e58b1e5b224f1c50d2c7d243600d93dc8ccb199448649e18b621be448d81b72351275e25a84b106a5274e38085ab162526b60a8936493534d4498a49998dce4fc24cac0a9026203122b0d3650ac1264e0a98c8317dd26460da80ff225d2636084806e93130bfc0a380c093030a8c3ba957a92fb16c4b1d4979815214aa4bac4332376054cb9281852399155e2ab95808c175434305496f8f4e20324b4c05312d125b6a8884d30a36153239dc73b106125a6690824c92cb08d4161947100dd258e1b792c689af014441788b1012a4b9c147816f0d8a42f426b48078cc2201a371c051105e22c404a86e325cd257ea968fe292b720d41488dea92af0584938495380a2205c40cc81908a2510a4a7c5c52a491ea601e842500a21ea4228881692931674ba9494582aa542a4a0c1d9007a02a41b8812105fe213442f881b03d60afc132493b807e11ccaa481670109205e09880a903b20dc440b88491fed14ae028852a926f2194418492582e60dc4095811e92371edc5b38ace9227498413095a4921b1484233445582721152484c27d16bd241e37a9334920b09f4ab548e987d64bd2473c28f1dbd0096012805517360832472c0fb2b25238e2cf87fe91c314843348466916b4b8c71740d984fa0362457d2b31fcd030e00280c29157588471748a788e641da451d0790db2405a39ac341067606448bb442f88de1984372842d0c864e9c21793c10e6922662f48889917638ba3d4c7a911d521964239107023d207e33092388fff0fd4ae2439985260e623fac59719e11fbe01f807525ba3a3c02991f3056236ec19582290d4a01a23f6d1a723e64b7ca9146838d06242216cc22d05b11fae01e92ec87471b7c1d147cdae0e30e23e5cea1013a3e9a3e1cec525711ea6148892510611e2e76a809d203919be007866e8f0b142497997088eff1dfc80647818f3a46aa177c2ef04d51de69d491668edf3b0414b8d008edb52ac801475f87ea586a2e9c29325a5142e28585d28eaf0bfc25b810301811d4e01e93ea8e9b57b41a181112cb1089601f805304491d0e9d3910b08cd1cee88394ab1c5d1ce601f948e8e6b1f04349471d84de5be2388c26f2dd11c3e15382e505ce100414546e382de0a3c85f401f803e36da365c01f23891aae00f87fe8d4f007cb8e40fb803e03ea352c01f11311a8600f88e68d3b007cb854679803e54a2321c01f2221190600f97a08c7f007c569463d803e5cba105c01f0415189600f92a08c37007c92a40cd803e033230cc01f13f9185e00f933e8c27007c8844467803e119a064c01f0191080600f8200806b007c01a40d38cae576478c80d28c1b1f542da460b917a507a301c5611e1917c615c833d003a50ca2f6d10721d23d122efc27d27ed16f61ff912e8acf094404e82730dfa176c8fe82e503f643ba2b1d43d2e8110be00f86e508de4444501842e8abf383445040d38db6034a262c65709890fe614e83f88a572384925439185220dc4289818124ca20c442391070a56048a0bfc65b052e594440d9117220e20d4448887711f64b5c88292650a2e51dc358817f07211576009844f26e207ba2a7c3950a6d152e45f88bd220e20bc87f854180164412296c65b052652e4286844d001e44aa295c00f04c9140e1f39199056d14068da90aa89ef5d2496341ed8b9608e40f644ef81523d9a22ec01f25be014c01f91a7014201d48988ad3032a0cb41a080ef08ba2ab2273c5090b1e14da270c44d2bad136e17f8ae2898b573c45944ad919e117e6de80c088bb007c330847322221b94501923a88ab196c2868371109e1892221c7bb13bd036e13a80da885b198437e9339274e17c421643fd87fa4a92219c519239510be141932c81470534051442d803e198403b846f167a493a166c29d135a43a20f6c67903da0e54166442b8f4e48f21ffc10900390ff63728661055209cc12986c70fd20b8a1d9c3b329e10fde14e93b0879f3ca478590e91d110f3637a92bd0d910f2e2868fd487931e7450540c7a84a11249c440c1818e000c06043c780a2120c94a800324e90e9698997b0873f134497d439d89924e121c9c01f07d25c721bec12906bf48b46a4434795ca2052181c34706050d6e03b82b286af105c40a4351813a404a1a7d2eb1fbd0d36a968fe8869719444548672864755d4b26431796a25932180c235179d0bde223874c843f132c10f42cf82f61a8211dc34d07fd087e028945883931f4c8c041ab835642cc81586d7216d06ae0d590290d9e40b20d5c6d30dba42d20cfc32d23b9043e3a1830118421e82019ce4d206900c64d9956c805b54b47ec40279d8a193200fc01f095a043c22f842f085a1ff43fc87e70a56009c2f486c3005a0d4401982f50eae00c40d58975130227fc1e6819f07ee0e140e489d30e661de43e5893122e62524281823a83930cbc6b28de729e2094cb6f82090c8906ae2f4842f0c12))) (q (ReplayFast.packedGroup 6 0x1ea62c98b068f1305ac16e89388d8b111c7dd44d78152135a355c47908fa3b72178c0531a420cb40778263225d041e024830d02a2041c9d041d38b56198437391e50faa0bc411781d3055d1a768358f851e3d190e71d8f111f0a4062301c03b2d35140608680410dd6320c0e586ab11d248fa273c4b51149135e8448bf0886b1b9c3dc8ad687fb1a74131435fa22a139a154c05300821f0a152c04100ee014c8d493a70c322b24ad2424b807a07641b88817015220620b1c25f21fa01cc2b496fb0216044c86f96f10c05024e0b193770125058e2208e550126058c220824b155a0ff4766424b82c6092c55684410126058c33091e708de3dc41e39068849727cc049416396ca024c33086eb02c6566c13b8441054a092c556809305760ddc37584410cc2120c02882a91f6a00ec54d8823105e22c49738df711d605bc147965d103a1b142f484350992160c23184570a3e2d22154c4411f122cf47e242a58126058cb8a8aac849702747664163888240d404986eb02c6092c0b48e4d054a38cc7358e1906e20d7c6fc82a925ea0dfc531435f8906014457242a58126058c2209035049639340b4835f013a40d472686eb1d463aa401d969b051e4bd41bf82a486bf11041af8f708497024c0b18aad05760ddc3758661049614045b2866101261bac15d8377155a092c2209035026a135c7518ea900765a6c14791e489af2ab422084d70a57208c2184501888240d42958e6d1c6639ac6fc847f03020dc409c80510a0114ae22090350a56190a125d3a70495190e2208ea31d5200ecbb6969a89af20bc04986eb0cc24e9c15d83771bee0a3c36292f50bee1f7c216d0df00e50a961b88a6282c7058c330846f054a185c03b80930dd64e9c2209035085a38cc6fc83711326347470c8173126e3522216c66108de185c03b80930dd64e9c2209035026a264c2188823085a3b32218c08100763ed2216c441105e35247b841638cc211bc152861700ee110481a80930dd610c409a842d02c510c62128e291c0e38cc6fc803d01520dc40ec8952885b185c03b8441206a04d42188081104610b47664431807600e4783416382c624e2216c48309ad0a960498431085a190c2208ecd088239bc2209035026a0a945884643a67202846e1881e885b024c15d8377088210b47668441206a2d94295c441026a41ac152c52b1d26000c8fa40938882405432187a9054a11cc89b919500ea010455686e5146e1104330803301264e9c3c48ecd00a64b7c050818d0f8718643e147898f120144241844102e6090c280478988823dc2049c4410c861ea41528473226e46540199035146e16d4049906b088240d458483f50b221e248d392df1d0e2bda584c44108623a642c684cb234e4ad4584478994723aa2152c2a516c918d6372866108ce078c3c4878d0d2618d43614b4991c2460490646438c860a942208b491c7a117475a4b498c8611bc15284410cc22d9403a8365007e185c73b903508ba3a647728ea90b2a33c222ec03f06ca01d4029861908b92d1e42b926c8c871104321866108de0a9471e80750c2e408c028924b1062211c1b2803f1eaa39dc81a96291fa1190e152844116ca0d9401f8e77206a2d1c0c092e71066236c1c88642968f11041528b65007e39dc81a866108de01d430b83651f1635240b9812b10623fe442391071801190e3078f48854b2d243218a3d054a2ab422086610bb61a6c5a39034969328f43218b4896d700e4b5e4b4988823ed4766803b16912da683593ad1f092d263d08fde968f3b347ef8135245d190e1528b470c4a190a5a3c441054a01e45a3866d0c9610ba321c46f0c86147440f86e70bae17745a44ae7850633ea51ec441202927d609b8f309043050491747a1a49201f2152c441202a2ab451b87a90f4220842208a3d054a48bc0a68ae71f6a40d412c8904924351a47b848218f42208415249139d8a218a475c05108823dc493b906a90434cf4411882f088223ac76647a1854a2ab43d4804100ee014c30c86e50cc24e9c4898a3708821e845738f711f6a050ca348259105620a448289bb10ae40d42cd88e712ca27d23d0c04100ee014c30c86e50cc24e9c48984411ee2166c2208d831b0e4cf44149113104622dc336860f2b5a572c83584b50962197432fc28f100d197699e882b103600ec8c2969b0cba197c41089210f4128de22090688f5311048348441202a110451b87a916d205249178fde95cf176c7da4a378f522da484a882321ba11047668ae723911ea62209069146e2ab42208b65281a00fc5b48b6b128a40d480a8fb50f523f7a5b5c44100a2120cba38f7081273dc4049906a96d3110478f4b5f96d224ea51bcb5f08822d942398ecd0c8624ec0448a3682430314934812096d300fc4a28473146e190a5b2c4411ca92d7e5568441281a395259ec03b24e92c4622290a695cb05cc2804ad382de2b3623f84cb0b1a55524adc95b28552ab62208b4693eb0fd44fa9438948b12bc520c1432f1516feabc85be8127164404941e38a46078c25580348b7f16fc291871b0bc528feb9886c4947b11047664a398b2233c230fcb6916ca187c5b54a3780ee014c8f991a7007e49c41558167145a060c0f18035146b12ac05a4a2f898252045334a2b84fa48321bcc7af0e660d0c1bc83c09453094451b4a2784de5bb2510c30d02a2) (q (ReplayFast.packedGroup 6 0x3d8c3a642ab813a4052154cb0904cb099415582a8854b01dc77f935500a6027415242aba6aa1b12154c09304ca3eca152d35923524984217912484cb19b413c8061013a0994112c22523e60aac04e845d16be4b7c01f847300a601dc33086e5274e4ae4154818d0c690996295826500c20a9401d93550cda014c03b933d104622dc2238d9d1b3204a45e1859f20f618fc83a850d148247dc25a84b1100e0a3c32e8fe48a5f235c04f442faeea14742be8383085d0996152935500c209945168b6884cb14ac152866d04f20184297933d1056206c22393551eee3bfc9aa8053013a01dc8d49261224a3f9483a828f03b20994bba836f0afa10ba321c09d0b7f111c80d452f8a560a94030852f267a208c45b85bf26aa41ec2c98479291116fea538a148a5f19b413c803b1dfe014c04e80a1224a027c6908f5121be0a3c0b78fcf026e190cb4d80812b4a010480688232b46054486e938d01bd14ae47582a4885f5dd428d846f0cc24ef421f861b113e4d8434993450eb60a0c20796d6854b01841528077012610bc31f905f01265d4c729933d1052444c336859d1afe35ecad695cb0e8212c4403828f0cba3f72217c09300c20a94ba98e53267a20a4889803b0cda09e402987c3085e41846bf8d7b1fba417c09493b92b3214bc89280ad0e820a3c32e42a5812601840299125051e027472982a52026285483142a5a35205bc51686610dca0a948308f851e39141e1f796b080c3141c03080750c7e2e6401f8e77206a4ddc80a906b1d9a0e447ef40619732238c9aa80610a5641b2030c061173204a472a452b973216fc2958fb48b7f2e64766452b91c6141c295863f00c22e649aa85bf1102068411c8fdf12860a448c4894a8b7f01845cc90351caa3f7c2df84308a572e647668b991caa41ac749852a8a0f01845cc88e30cc22fd403a847326ee4f9480a8ecd20d2141c32f8d772069197e09683f517f241ac2cd865f287d2fe60968173090e16445cd95da97ef14345204bf580c22e6472a8ecd1f6a41a40b9814300764c9441488572226166c94695ca97df0bfc25b810301b9078e414911310ae208c45b814302f6121c0f1959880c32e640308f709737214c4288847105e4e3a5ccc8e315ca238c5cc8075007e4ddc9aa8061173639dc31f8bef088e406c81d907b02e604ac2cb8e9310a257425f7c47d1e7a3ddc7a88f7504721b840c0930505223d125cdc47d17324ddc471935500c22e6c2239075203616740b98d771c3e40ea5f2c17b028a466ca8c885097bf3a4c45e4bc388f2165c96c95c097332e645ef4bad919243e25ccc47d11c62f0c9aa8b99175a111c7dd8fe502e604a401d93630102206c411882f21ba4ec449282912076220480d4bc397862f7e57288e2978b4af421f4bc391c64d5451b88e317324d545d6844708fa2d247dd4bb9888e41ea5d6c8eb11c52eaeb9c88ff101918be0ec8b070c4218ba5cdd35516d12e66471935500c22da62238f7691c7238c584c09320b9238e04988e31d9525964b282c491c72c246bb80612ea62c249bb807501262da431f8b991fba40cc83082911d1e05ec9d88f1d1066215c4714b9996124ddc049901296d3024c80997531fba40cc82f8f4f05220fd45b2c145287d238e47190129613024c7d9809300c22064372866116122da476580932ea62d9423787c11ca600ec03e8823105e404c7ee82912762277c0bd906096d3566c7658b6588fa5d4c82f8e53169300ec588c14301025e144114b098126018476580932ea640cc0958fdd1ca600ec2df808095cf166c554c1030c3924de1fa95ae8c070a440bd94ae8b7f20ac411881b21ba24920f1d2a905f104867658603202501860308473007e0d949bb807503c60482291cfb71e0a3e8426b8fac894f111c81d41e3a6aa01640f190f7100d078e373866127ca16fc34987a703c6148c2538b98914b403480b8f1109ae3f3a090c06108e649c4092803f128a44dc1b28093114a3f0481a90871e563fac17f80a9007a12dc09048a580c211cc01f8945226e0d9404986eba0663f7482f84d71e39180e8198fdd07224182030c8a526aa01643018b0900c1140611c893680c3180c57386eb114a180c15d83770a02018472a8b691e3d180e37586031d9924de5548fde8c071bac72a8fb5007641a4301843518a641aa301c6eb1d9a1bac81a8e551f6a41a499e814d10463a4c8358807051e180c7ef46eb914a24dc9aa80590dd62c263e081592aee207c37385b1082e1d6440888150bc6449c3eb93bd29fe073a375c93715ce22943368279126e01842809355088e4eac289907a80c31bac02c86610c7e577401480191612042c0c2806096134e9c7c745018cc21bac9d38059008204340a98f9b1786092492e8029005e02bc2804ae5a6aa294256bcb9906852b267dc89271e0924de452893726aa016451b84470a1a16649cc88cd1e4929462238ed2946f111c83a4953a3f63c1249bc8a511d74d54458c4471cb52296049905d103222c404988a51ca63b2c7d9901300764cf4411893711d6418249bcfdd05225a6cabb903291d736043368279159e049474948b1812622c482e48e985061a52458c0931ca63b2c7d9905f267a208c4149113026e16642868bf11d264e1c78e906109f204342d58a50914b206415d83770dd6058a40cc093102f41743e1c44720c5) (ReplayFast.packedGroup 6 0xbe03085dd00b20c2c021801f0cc2116c22b86850d16281401781f9040a20743ea8b7b01661ddc27d8bc7176a08fa102c0590616010c13e8661040a2f1c16e806a840b01640219475040a443c1e141f9805e1a2c34280610bba02cc3bb89b883bf258403040b380c2007c017843500860164502868b08e60c2c13e832b06520954a3083071b9a0eecb9f9649055500be00f802f0166105c2da40b380c217740fc87770cc21a140178bc700860164502868b08b60c2c40580b30fa2077ca138343099e4e1216ec10b003a50cc86f41f9805e0d8c030402f80c2010c02c8a050d161a1422b845b0bba0c2c00f81f90eee0b742da880d164a02cc3e887d7098200bc0ef9427251e0d0a16ec0610bba07e43bb86850d1620520fcc05900c207e4b1b85b483f30184345825506560cb40218059140a1a14185852b00dd043e39984cd087503ee28f8be281671f443eb942724fa00d405984a915ad007e0309131003d00ae2238fe4803f1b9c01580610bba010c18c810f00b20c2c1ba8661003e2f1c0fe80fb021651d444595e881f7018402c8043061601a40fc888b2bd205ac16e8789098203ec9ef401f8056043c1ba801f071d0c66893805911fe01a200fc16b0842042c03080590632080c0fc83a10876007c25480b4863301842ee80592c6e0c64330838705ba0e2c4028b6f20190e1e330868d070d1086030805900860c2c3308069040607e4445816b0086072c1d0862f0d9657a21c7c10f00c2010c01583750d4605b4217838f04aa080c0fc83a10d490e3e2608805071d0e8616e899e847f0164185804300de10ec0fc80fb2bd1043e087806106ea1b9c02c8661178e23740fec0430842480c818410f80b20184021802b0bba08fc10281fd00d23e6c1d080eb021d16e6bc49034847f016411f86e700c2010c01585dd17d6449c08684fb0d1a315a27dc8150c1a203200dc01b2ba50d9e5248abb09f62aba015c02b00c2198437393a7085e010c02c85b906ce091421d80f12a12171c503878922ad171e217802b00c216e41b38059087654242e387b1224e05ac26082dd2f5d171e37386610d261a546df845b0f4a08022dcd47500c10e1e16e838b100a0e1c8064573833e5c9a1c7d28714cd07fe0ff8c7d18e20e3c64642a991920aa2295c811102a1f5c7bf445d952e00d21c5c37f29ca27621c3cb97171e2e541c58b9080571b9c0154349894e40d2189c5210fb50c2e3b5959e860b25bc91e880c847f23340b4402b91ba00aa11ec10d2d95086e10d8c771909086e10d8395071e31ea10dcc6b071631ba10acb7b055e1b1a0ffc93f18f20e1c64341f795b616e41c5839515b103f640a87d1247900ae0b48661274e01842e080fd05ea0c4c01581f701621ccc3ee86c707b653344b741f780c203f433080590092413c0fb81ff006a116c34b402b81fa0bd403080490cc24e9c18582150056043489742199ba240d210ac30b05ea49f4189804903ee57a40ff81092bda1a5c22d80af0d9618b2015c06101fa0c2c17a8661274e0794336869f005602bc06883431c1a299c10c85fd14da29bc3a297210b9d00ae18582f524fa0124087802b0a55043e01a8e0d127103f6030804901fa085408790351a3a29c4536862120d903f60308661274e037c12282552e2e524c02c804901f9037e0249601042600bc0ef80df2bc249fa087c061009211740878215821a4e8c017810d01c62e1c02c866122fa10ec30f86410d26115ca63410f80c201240878695042a5b1430f9384821f0184336845d00b2198410d804903ca07d4706843b047e1e9411e87df16861b1c3a583db07c229845318a7514ca2e5c3be810e847f24e401a423d8cc200a43d287df0d8e0f6c9a88573101a1a44945421b80c2012405b81e5042601a4b6294cb1c1a171c52d8a6114da0d243a38305047e221c10d886714be08f41ed88048c5f0fac1f386c688bb018433682790cc24e9c024845d00b257a407ec0af28ca0424ac380fc88bb19b413c8661274e01840248213005e077c02495e108b910be217806086c701641b192808c5b56ac07e46238faa16ac409437580c227cc1ba461f8eaa56aa2e3c61f0b8e18b45dd45c79782188c5de437582d238341ba452b809242e422ec34324fa519421d442f80b24a021bac06104e62972155cc512862391a154d57b24fa10ea105c20b13a21a52152c18b0fbe161a132c8c9147d048e1b8828313b22f7204cc12300120262112c03b0c5d01860498061013a099415280790c920892152c42f05560aa403080770c7e0a949aa8265013a41ac80a8fb520da04a40bb803b04720204415882310be437494d800f22aa207a178c053013a0284178852e855709947da842f054a0aac0ce82a926aa0994030803b08ba41a48368d831b0e24840a1852b0a1a08e44158823105241ac4dd885f10ae166c52084b5100e47dc47384b1051e3a447ef930d04d20dd42e395212a0914ae020803b02862a6c28685911056208c414938710be437442b84af20da4a746258239001e4aea22ec42f00760a940ce8265048e02044138dbd1e3e02a46189068855709941558060885f099472a42a5885e0aa403082651ee23614152442f84ca3ed40308265055239547b8803b1dfe014c516935923520284892906b1fbe05bc6c29069051e04dcb4d869d010240d441481512226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x421c2708fea875350b405143578b621eec1ab422d845a0ea23bec17b2b611d2e328963c8a6714242c6879d0a651d1e32b96408e8b142452047438da619444b9950c83330664ab647418cae0764148912a8e4b52f4aaa46e780ae015450346e5956213ac55d46c1801e434a358c459147d1aae83d85cb1f7103beb1c80ef15710856835821517711a6e5ad8fe28d2f4af4320469582e65742348c95f1da119161fa86570522256c738800b0c3f5afc43c42ab84724cda10ad01920fa085430f836520d60aacbad93551cb23b44298907e855741ac2208aef20c1085683e82150c3e41ac36f975b00b24d54466907f09820aac2e3c4f116050856835864520fa41ac2e38aef042a3b42298cbcf046a14c210ad355042a096483f8e590a630a5c49485c30c8e17a4b2688fb120637c441b8ec8842b11f436f82151c563f247e682bd8b320af210ac6df0d220a5c10a89cb267a24a45e7882b0b8608d442285310c8d085623e86df042a124c66a838991860e2445e46919d0242c4316c5990429171e83586df088239942e382bf0c5a3b7230fd0190c3e41f2345ce7110f61ffa30fcf7520d61a2c30f86908cdf19bc61b4691a6aa41fc2cf82aa8d175d6c835465f852e593232ed0b10b3a1972155d415117e230c45e8749137621147688d9305565aba32ed52d20111926a968fee8c3f187c8358645888218d68308625807e247230fd01920fa41ac30f86250c8a18d21c4c389137621141554645a6aa5da436f8fb915720a343dd8b231cb24cf431fc82b108a26ec4118d931da20aac83f46358c4a110476e82bf1cca18b65ad8fee8c4b11048308e590dbe4d541cb461fa0d6087636f821c8c2b00ec306c59f160d0c962cf8ae8843b16d44e78b12809b1b4c3288297091224a45e791051c623b0496b94770d5e0874a0b804d07ae0c922ecc9e309e214e22e7c0c5108614e22e3d67f0b830a1c55c455fa34e486496f80ef032914ae40d89bb0cae10dc14896651d85147e01c93ea89f74b5c267c8370bb112a61fa889711ee21fca7144378cae0ad4148960f168110d60868a20885f0a4c50d91f088433bfc6e043d1af1e000458343c5a4ce3ca21d0c13506e25a6c040828f1056208c76f881b21ba05bc08f43978882506c83f8fe320c2286c02f88fb2c450e5650d88be871f286c47d438b94363f72102c65b040a52aa1c3c01f20e10dd61598ad0857b124c45e882f117e37c414b8ec8842b00ec5834205a8ba1ac2101c48903b2196c14e912a83fb0a7471741df966208120e9ca3d202504864398121179207f2090caf9057a2b4207ec46f08c2147428d94270d25024e57c839515c501860a8810d2d85007e07e8121003e19b404981df0dca19849d380610086523a090c0fd0dca01842ed8661247603f437286610242080c10a87d5005d04860908797012603f4030940d003e176c4cc81d286c71e441c5435f82525b72129d58b04a50c862ed8a2a8633014c8ed43138c4a59e2183c66906250b7637a969e857f11dc35542af88e2229a155c6d3072d09965b3909a84af01243924241857a0902129c15f086d06f602181bc847f195c5db423b883e2bd210bc4892589048610a806101fa1b94049801f0bbe048210ac20301fa01842ed86e504a64a943fd864c8407080c03080fd0bb6207a101c0fd00c2176c37282590baa50343368093003e077c33082031332085c3ea880716f60854a7b823b0c4620344b787b10abe05a4706869112721d0a11dc3c5100e018407e85db0dca4c742ea866d0126007c0ef877104761fe43d3910b26f508ee03080fd0bb62664a0686e51b7e38340b48a5b14da2994531880514e208ec53a41d3a0ba417c729903320c2074c1af807e842f03f410180610bb62664049801f0241080e03080fd0cda024c00f81df0bb61b9412c931d254a09cc3dc887500860b8c57d864d0eea1d444c696f083fb0afc56241df84f236aa077c053013e348403b8043065a0d0407786cb03ea44ba0e9ce53029a417a087c90d274503f640c801f80c2198400f92510dca17d48be810f01fa0bd41998afb16720aba07ec6e50cc217d48be8b6d274e176c92885c10fce1f8c3f486c101fa095c10b84cf1711043e336864b003e17d45b687d5003e1b9433080610bb61a4c22d93f70bea2db4952917d274e17043e88265016717d402f8c6d087e1e9410086450eea1dc41a184cf0e65007e336864b01660164185801f03a61eb43de80610b82043a0e9c01f016618fc03b81d3237610cc67a880683a7007c237806127ae02cc31f8077132e074c0db91ba81670184021866d03be02cc19a8331066609e41bb862522ae371c679861503360abc46840b38166077c02c801f00c2198410186e719f62f1c13e81fc840702cc02c830b00c2010c00f85c1103e33ec2ee820311ea0c844bd40b3803e1edc155823f00c2010c00f86610dce207c67d838b0bba080c10480b31c2e24f418c897112b207dc4bb894312a225541e894f88167007c3738061103e33ec10180430b6220443eb80b2855701641858061003e11bc33093e50a3a146ca13881e847f01641858061003e1704330827d0d36177447a89472ee900be5e38214803f018400f802f133108166228b3283f307e476881731ee907e60c081771d2900be030801f04fa00bc6b640b380b20c2c46490df00dd) (q (ReplayFast.packedGroup 6 0x23a0f6c19303f22a320cfc15908f216c49e587bb082e20441f283bd0636073c1f594ff270a394c3ff8fb2811f004c10a8d850c8a3b34047819f03da11c42af41ed833e085400986451d9a023c7b88e5503da091483884850ca204a49bf882321ba5674aca431383ba5492122ce551ee23f7c32b82450dba41b49aa905d084a11fc289925726fd09163dd8f710a2605dc094937f123220ac4118f1f103643740af830d023e2d541b79587173a0ef20f6ce551ee240d40a0807f10464374b148fde833f004cafa8fb5042a004c3228ecd011e360c6c385251caa4cf44158823110a2114189819f070a09149aa907116425294242865121e64e442f485cd0b921ab43e39525084e59d20cfcfb51caa4cf4415885f1376221481a828d03da235c0cf43139f6a395410a80130c8a3b34047933d10463dc44fe905c848b3ed483685e10dba49020cfce551ee240d41fa933d105626ec7388c43051e3b7c0cf8b9c811f36241b285b11caa1d1c1d082df06264174047907116421094328824504b2569461e8f1e848b0b7c82e84251b120c4c83880532c6e010c6c2906d00da17ac1228b45122e329c76f8bd7051e156c82843a187421d1e1b28e550b62056420b8b3503a25d3478f43a186ca39547da803b206a0e847ef46458026085446887471102417443986450dba235e47197b691033dc40bd92e71066236c46b4645a96a40d47b884870c8a3f7a3a3cf7102f63ed43a388e726aa220483848e79f6a3dc40bd848720da1b7411c930505223f7a471d35520d91d1e7da874720b9235e3078f7091a30854243801306ca219c72a48afa7ce208c8ec48a785224272155c5970555222e14390cd077d221e5a3883290fb1654aed444f890e144c095844e8dcf0964b65444f973657420f6c6dd03d9108e21188ed001658321d2c5b1166a1b9c7cd4013842a004c83b906f08f2110483283a51daa113c7bc887d210218949aa8e5d210a1b64a9b487d888e41ba227d06f088241946e783a51daa01646d19077235234840c184472102189497d8e5d07bf47ec79343a58882419483b858f088e42049aa90851a9a22f44179105001a22ba155c3a51a9908760009104804f0f7c0134013842a0aac009821d1fc2110482f85932a5a1894767421d8026113c10e47418882205a227c44f042a1424009858f0dbe11e4155941f117e478c3a047dd9d9654b47ee474192e650ec97189e31fad113e10a80130dbe0aac227941f117e1104284858f08f225cc97193970e823f743a1c62526aa3b5a3a0c50912e6507c45f847925c6178458e8fa10b963f92227c013042a1b7ca0f88bd0a1211e4561858f2a5a11047d08fdd1fd24d542f092411fc90d3e0c98a7a80270aac10a90690a120d3c0098f71089e3b343a190352806232c3a088b70dba5edc8369355234e27e482e474380a600fc03a95fd1e3e469c8f9852f02de0a3c36591c903ae2134b258fde8e831d0c50c444fa0d23dc4284848702f61f6c7ef40138a123624a1d903500263b3416f831320ba023c83884252c59004ea1d90350f3a142424380130dba5edc836935520ba2174212858d1e3e12dc3a1931e802750ec81a87410026113c78188ed1fbe445c96a4741a87640d43ee8fde869f3ed41a78f710e8221f482e93550c4a41c4766817b11034a447ef487da0d23dc4212847f0e8e3b342658fdf0cae491c929474784423f7a3a0d0691ee216447da906d0bc21b742e585b519490d3e834874100b20d3c9aa8625119a41c45908ecd1e3e130414b84b70566319a1a7cfb50a1241b42f086dd0b9628ec1a7844b090e19cc76688ed23e6445cb9447419f6a41a4284905d084a11fc3a38ecd0e823f7a42ec10d029e21f4119474788fe109428491f31fbe0a3c3a3434f9f6a41b436e85cb069d1a869c28eaf257a1a823edd13f052220c404b43df902a0f7c40542ab8fb60aac10a97590dbe1104440905e903312bc50844cf899e3b023edc2ab042a41a472a905d08fe1f6c4338ecc8fb720643ed8920903311fc28488191f6a1f6c99e4819884a362418990710ca258bc4488823103621747ef47db9046546c3a1c6571fbd0b7eb9e892285570aac10a82df0e86170636f85c08e871b7c72b941f117a1d0c6fa87db1c5d1d0e36f8e57283e22f445f858f08f21d0c717850910311d0e665967b0e86397a16fc2ab0dbe085423c888b110e3edc57482df114e43048d4974d1e41222e36f8479110e363444580ef114f3b3c44fcb5b1fc1222e36f84791ee60b7ca0e8987117e000c4239668910f1b7c440d41f117e37c443dc13700fd0aae10a887b20d239547da933d10460aac9aa874320e10aae7da8e5520da0aac0ec8fde90f70164873887a903b2074561487b842a010c72a906920da1b7443d8f71124216443a28823105212bc86e88572226500c81a888711023c7a443c30d189522068fd8e5490f739546c280ef10f521ce4398e5490f73b34439c48710cf2d6c7ef481f8b622c4a0d9c3f503652076718856525ad206697185b51461203611c85cb03dd201e0818a548fff164c57447fba7221e5c132405ba56a016a283c7970a0d1fa62d88159082e0d5c57893ca8fcf05249b647dfa45e3ff23eec65725d2225a3edc5090cae2f4c00696da8f870f941de47ad902a2044a6687d113151e463d2959101cd0ea60a683a88f13) (ReplayFast.packedGroup 6 0x1f542d584830ade01fc0b788230dc63ada440c2970ca21b4c0288ec128c620c43e28749153e20423edcee7043a3ff2218c4310a7f42b48478ee918063ffa26bc82b108a221441193910f2e20443e28e3113ba3b62267c425099d10c6411882f105622146eb8ee71d82423207ec0ef003e03f42399271226e00fc1b28155086214fc3d684d7114a41e436c96091fc1135e26084d711491eb602c82b312464e0c0db822300d1135e37584d70db2326226bcfe909ae40fa375d5891e523c2c2968f168a7f03bc21880fd08e649c40aa836509eb44dc26dc4410dd510c607780fd08e649c40aa8125226e44c400f9035086240948118fab1fa23c4c29f8513288910c6077801f01fa11cc9388155206a0d9489b82a0872f0bfc7d24319a14a3cd47ff8fc71282136a150d07120d23c7c0cfcfdf015252e207ec0fd1c760c6407e80ef003e19b40cf8279054211bc6658e5f1cb22b3c2d887b70db2164c09281531c0a02a41cb81871ca6132c4b68ca0872f2cfc6fa42a181fa03bc00f819f1cbe396472b86d9072e1304a408a1d1cae0a842ab43979cb2430436c8df5052e2d2a18cc0fd1162067e72a80fd81de19b418c827901fa067c0c38c0b01de007c336831904f203f40cf81870882419c83086d917160e2e1c588be830f014c77f8186833f0c642df80ef033e03f418c801f070e25f41cb419f81fa0c6407785bf003e4304260941b070e1eb4581892305be5d3c16b8a712afe06dc27a8a5481fb03bc336831904f210c407e85b10b7e246c0a9901924f23e1478840fd88620c64077866d04f2007c0cf87db01fa192c76840fd863203bc00f866d04f210c40cf87db0db203f23edcda7159e054c1e2419f863203bc218801f070e1f6c07ec01f2836164c5c58ae9117e22f46f8946b088219b413c85b10f6e25ec5b380fd033e3a849f38fac90d711f4778477f8f6e03f44bd4431863210c44359019202e3ac422091fb20263c44020810d0dce1dfc7d3486b886216fc18c443181de007c21887db9da241fc325c21d1fc510c618c80ef003e192c218859310d61f6c6a6486b9e5247ec83c443188f21104020810d0b2621ac36c8d4d15d222fc50d84310dce3f72435c10d0082110476b906720f21b9c7df877f989a4cf2325c01f070e192c3bf8b8b0fb722fc50d8fe123f63c2a325c01f070e11e42c98b8b15d222fc6f88431164a301403f44319d423efc10e8fa0870f1b64370908286334054077886b070e1f6c860866d0c96362456785b10f6e04940ac83191e3e02a481a80391b1219b4325846f1f6a23a417f93c10a9a12bc062883f105210c218cc9e106311f6e835886b20d21f4686087da870f41ac077886b003e0e1c3db87e920da111482e934d05be1f421c3c0ef10d60e1c83690690dae43042c68f1f0982052425b8ba7088a325ca11905c90d703bc80a83871d9a1fd67ef821d852e122432d8a1b123e20c410e47dba3f63c7a1e2ced7078a41fa1d5c7db075640da3edc14d18b11dfea0d908320fe3ca43bf90788faf02a40988b3e8fa352946d788e88f5b1104830906320be3c743bfc6e1124d1d1e80a8ec11d9915be97b807e855f132c46f4215ab82520c46c40ef81de004c80e40ef802603bc0e986250026085415790151ea2164c0e98eb102f6064c28985bf26aa5edc80f89c9272d06269488fce809f121c2c885092806013c46586512f01013e0bd85092806051446588d5105e22dcbc0885924ee05e404b856f0caa06c4027935b07aa0622157c215002603bc80a82af28761a8460542af98160d9442e92870b7e4d5480b900d0f3a279446988850efe407a077c0131c76085400982af0b2611e4220901301de124c360c8bf19ba3f3a1acd01b26aa407a077c6db01de0d62344c6c1234517560a881d4855f004c80a40efa6aa406a059c5090b1a0ea2047c6cf2831004e10a80130a4a023c05982af12ae0854009808f016641bc81e80ef1ef21fd47f340ef8a4a0abc43540b3a0de11e472e844120ca02cc7bc85970252156ca4240b38baa1eec8378e5d088241946d18dcf0b62056420b88111fce222c07786d9210a02cc0cd40efa0de11048328dcf0d1203bc76a468985221a245c545d5a0de39742209065207a17547bc859707ea050403f88291be2215c45f95af283a35340bd86e1210a528c76a45d5a07a41bc72e8513026a175484283631fce0a241b88c4116e2054c79345d5a07a397409a807f1be222fc36c8b8a8ab71b64370908526aa42021decb5b1e890e76ba9814120650e0eaf29066833705642d887bb082e0744b5b881107d6066a122c9bb108a20bc02640b38f7616c420b881102b201dc3eb87d107061eb49ea83bd0baa0824059408f811e004c1ce836503520914238855f048a004c1ce94b506ca023c36f821508f207e43a38597283a231442c87db0ab654b4aed8fd68fb7231442c859717be466c75e47479d2a144c3ed8f448b833af4a968fd6873b0914047821508f211042e087470b264e5445e88b71102394c70a839d2b81220623c9395117e37c4021807f024a2e141868791270a2202468d37f1e8922069bf975290e711044758e528f8f3bfc6c04747811e1b7c009897d042919167658b5b1fb917062e0808e8b9b3b2c45790328b831b7c8254245802657d4122455b9d2a04ac75e43a1aea604ac81942458b82))) (q (ReplayFast.packedGroup 6 0x10742df426581fa013418c866d04f2099420e88b104ca013400f8319081e03f220ec059061616ac2ec440f80b20c2c2d5866d04f228b4757843b09a213342158a51075f0e7c10e802a873f111c841426586321104729831901fa01345168441003e419c7658441030b08747ee404d809a40740268185063203f471d8a2d1d6209946058059061616ac6ac839f0b7e4e1475784d10bf2281c6248797087a20acb6a901e873f3c5449a8f0884cb302c0e7d3550b7d031e25b8599018d013618c80fd039e01346e7844120ee419402c8519298e16946d184470876131c84084d1099a0992026c0fd0b560c6436f81cf145a11040268e571ca633246658df50a320164a6384471cb64d542638e5f299217e414b8c6921be13fc59b404d8632110407e85ab039e0614516840f0a320e7c02c94c7009a3a24674843d105622142238ed3270a4d5426384d1075e3b5a026c519298e016418585ab009a4e149aa8531098e13442668da504cb17e42f98264809b1074218843d1056208c22389bb108a20bc8418d991b3a0132218c4471e49107623e8b5b0dbe46ec0b78f0b007210f40978b070f1e209c27f84f1001220f21cfca2d073d103e2208f2120be363c6c58ecf087a20ac4118447137621144179075009a4d5483c43af8bf21fea132ca0704ca3394a45439f9d9611f432241cf830a0c6407e839f0a4a519c26084410b5641942ad81ce873f061407e85ab0a4a130418c86df145a166464b84b718210b1eb5c9688839f166464b418581fa0b1c18c839f021a16ac0a88417039e062c0c296b91ab2302c97d85be873f0ebc07e82c70632302c02c830b1ab2405c28c94c7088e0e7c80d43af858e40741638319187e38ec806807f1052444c2cc89e2872f103c201834286af16ac21842c786320e5c07e83af083a16ac20b96b928e604340a881cf03160b1c0c292fb00b201041ab9076883b10742d584172d7204340a881cf2eb2062c163818525f6016402083571cad107620e85ab082e5ae40868151039e062c163818525f6016402084e906af4f2c1ab89d500dd13a62d596b9021a073c0c582c7030a4bec51b441d888228b4765810d0b56054420b81cf02de110423e9363108a417c3c487bb10221f147189066875f03f41cb8319075e149408685ab02a2105c0e7818b2d720b1c20e9472875f149407e810d0b560e5c0a88417039e062cb5c82c706320ebcbac841d80b21d3c2bf8812875f0c6436f80fd0b560e5c0a881370b322eca1cbc0fd0b560c641cb853920790e5e20e80fd0b560c642ea8dcf088213a41cb83af1ccd0e5e2d584e90dc21104086804120ca0e5c02c86e71f360c2c85d90b32ef246ea2eac0fd0b560c6429cc6df09d3043452a84ff1625107607e85ab063213a422090650ab61072274c0fd0b560c6436f841d8b322c4a1d7c6d90dc23a149aa8e82872f1104832828d20ee156c09a815316f10d8e23e8b5a86330c6480a41cd8b5604340a781d5082e073218cc36301fa0ebc2399131007e251489b801f06ca28b483484c1206a0acc29f841d0152158c18c84e929720e5c62f419f833e41c222ec43b0bce117220ece8d1e6a3c3c244852c875f03f42d5836306ca0ebc0aa84170baa41a41b284c10a7e299c0998f1e875f03f41b1836520d2073451683ae8817413c1268eaf0fb2102c31d8812875f317429f903520de3b343ce850d0a72222c46941cd8b5600fc89b810d029e0ebc22b917103aa073404194c7083a44bcbbc828486c70d8c80a45d9a70a1764757436386c639520ffc811102a0dfca6681fe8e9f010408681cf030a4beca6680e30e9e2faa2ecc4d1099a10ae2f9842a8b07007c283442b8bf2281c2158c488a7f12dc78f436381fa0d8c00f8a2d1d9a141e3fa907086c70d8c80a44d78f3a1094286888f119617621b1c3631ca910c620b85d486c703f41b18431215a28b43ed443181fa213c07e83630862141c26b9071043a2f3c11a812f1e1e08f6020823c89af105c2d5807f1056221442284d720e1141e81a81350b5601fc41588851376211483886d3052e4e44718850705950e7e1cf938489af4e44b598e30886328b421888d7206a3b3420b85ab145a135c092812f0b061eec40887c51e3e0434a17816f0a7e1224718884526c5160e8528881210d135e20b85ab00fe135c440856f214a05bc28c93cb02b250bcab3858291af04d4516807f104620bc3a344d7904620bc41588451376235a218c431026e16ac516807f082e135c29f4747a0e21d1c82e48d7a11e36a46d6804c886328b481a814d086201fa1b1d06f06c603f446b84171b7e1eec83448d781fa28b476690351116229641591d89117206c3ef4789808225d21b1c0fd145a1e249aa8363082e36fc3cb906f1d9a41b436e8437886e3f7a1b1c0fd0f124d5402c87d50b561de481a888b1b9e10ec26888c9140e0a241b18ffd26a20dc45ed488ba06a1e74292821900fe20a4889850d0bb11f7e7ef82431d8d1e2651687891dce423409b87de8f131e2420b8dbf0f2e213c371850d026e01fc414911313ea14e425784b71e5604340a89625164d213e5168ecc8bab04342ea46e3826e1b8a3c4c525145a40d410c884f1db201fc415881b0f123fac1489042909f40d43ce8525043228b4371850d05120d8c754865706e231044278e8d11aa04344fa8b2e8dc7) (q (ReplayFast.packedGroup 6 0x58647f24201809a0e5c041836502fe0c743868a4b050e128c100431d8d9a007c9aa8a4b0056195c1b18ed326163a820bfc397009a1b347da8d831b0e0c74766935520e21be40bf44a38b6205649e584170f764e1475784a327aa0f0c31b85f30eba45344074475a956206c596439781060d94a59804d0d9a0e5c516847508823ecc83084790ffd11d6026839721823c7c5168cd920d50e5e1cb8441086f3f74765847d16b6087452583a7803e419a1cbcecd20ba3f7c7da803b0f410d5e02687bb082e4f2c0ac85b1011628b459a81d5268e044ca65831b24c21f0c407431d9d9a140483642bd85fe051c05e420180b20d9404586cd072e5d4403e8b0704021464a63830b270a3abc26886370c7217e41a18a0721be0db418e875d16610806411882f10562114442847d03862b0cb578e3125ae159431f41c38b2641fa0bfca4b048a4cf2085c05908763abc1a394cb13aa333c1d340eb81d62432041c2bd010600fc085817f003e11ccaa48ad524e20d5c26d417f857a020c01f810b009a022c0e1870d02fe25a20e1c03f009a022c4e6817f88821f1a041c2bd007e042c02686cd0106007c2399549226e05fc7678ed71d7a3a9423d852c82ff1304159847d16a22b1c4a681c31b1e362c83c903702fe3f820e1c4b70dd5020e15e8475007e01342c1810b146e11d4026870d1496042c15e843711ba50ec02c830b007e01d404584a7010610ec464806d27163abc3ce81b703862a5c86f86b90d7608041f69141157913d62e58b00886f013415e84750e1a00fc21b4475857a00fc085847508e6552427a4475809a042c525844120be16643ee43238882417a15ec10b009a022c15e83231cae110482f82df269a061c7db828f142a41d2191c2bd145a042c026808b0d9a14fc16f934d030e248c1478475003e506c19188b10dc22854564447580a601dc23a870d0d761adc21f857d27c914fe15e8a2d0216013436690c12eb211048308f1d08f2249a191c0531a424d346dd95a4857b0af472b8ecf064641e410e8fe08647042c15e8ecf08fa395c026801f113e292a15ec10b009a0af46fa853f06461be431646e38bd21916adb8e2e8c5b042c15e88b08647397c14b847d0882394c3668e5d1d5e16642f48323092514fe0858873057b042c31682bd0a7e013437c8a508a7f042c02686cd0e1a191422083971d950af6316810b009a0af4366853f043a031c785453f818e3ca215ec2bd0c5a013437c810d0082042c02686cd0dc6016429f8b25180a0e7c4c794488a7f111c29f46e3888206160c29066857b042c23e862d009a1b34525870d0dc62c2c01c82bd1e511b8e1cb844120ce35ec6bf824510f518b608584410c5a2b947654645818e3a22316c04d003e292c085844108fa18b49aa86448dc3031c792462d809a007c52582a50215161e1b783ec8a7f18b47dd4529848a01f21cbc23d0c723aba150c097033f0a4414b8e368217042c01f82a12182067c81a943b128a41bc7ef91f320d23c7c7da81d9051e4b4c8d4886f02de30b20cfc10b05424304029803f009a022c03581131b1241a478f9261033d0d5e3d6934c8543042c01f8357003e11ccaa49137054240d21abc10b009a1b348348ecd20de0d5c1cb8f1f098214fc2c3943b02aa3ed47ef865703b20a448c2911711da19d43769071056612244f48b810a5244aa2c3d06920de1b3481a85871f6a5da482e81a31fbe1094aeb4587829600f417f85871bae1bb4838458791e236f4a684397a0de362401f808b021a01ac025805900ae015482e848310ba50ec1cb8fb51fbe545c32b81d9052205bc8d24357a0de3b34085804d0d9a41b42c3943b1f6a3f7c1ab82390b963c7c01e88608b0f0134834906f0d9a40d47ef889711da445c3ef45858ffa521a2c1c059186a413a041c059061600fc464843b00d601b486f803f00ea49c404184570402531c3d2443780b22eb21abc03f021a053c0418285082e0d5ca8b89c100d601c402b82628217013436690691caa10dc30486f90dda41bc83885830ca239546c38d831d9a28cc10e8929206a170c122933d212a3ed40858f1e848b20ac1228822886f395483484370b0728b43e8906a886f395476685831d9a41b472a9069009a1b34386906f0dc2010c21b90350e9e3c7c84a91fb105641ac40d85ab0faa1b8c82e850d123201640b785850b0e118c54b80351fbe075c96a474f882e41a4086843502a23f7c0538137169e468c835816f293110de83486cd0f3a10da370cecd1caa14062808fb48bb3387403f45d58072051c58a45c78882419a2bfc2931d4d14e614b82911fe914c601d933d231a4d9a274c5e91d5d10ae605841daed216fa207c4411d950dd65a88374881724d47e74319830e302a152c47d16b600aa126cae91f41073608684350046476a087c30d021d042e21a830d121a09647fd40fda0ba300c7ef404d809a073407e83190cda09e4126841d02150996148829720090936026803f039a11cc89b80fd0b560d941268318839b03f42d5804d007e073446080590616102c07e804d039a042e02c830b118216ac01f8eaf271601b4089810b044e098caf48a070fb24d420e6c319009a0d9407e81cd0b5600fc126c7410982302cbbf8441049a419c36c85c7162509363bc824d0672062c91091cf054901361328319009a19b413c80fd1816) (ReplayFast.packedGroup 6 0x11ec75785e91c4e222471d40d381a64dd416c406984a2010c034811504de094404e832b0652103417045c782be289a069c0d300b20b6403a803f1d1e1cac22e42d99cbe0a9404e8f571bea505445e8e2f053a092a069c0d32eb20b3623888f8849720bc88b82d881a70274069825f2eb200fc747976f0b8e01b4025824b08820b32069c09d081e171c2208fb320c6034c7ee485da0ce014476b424b9d963a84744824b1d49212675093c31d790a96245804d1092016418582bb06ee16941b282a504be5b4475785f9085a101c0c581d1238205641f4972a909f0ce4a6b484986ca5d62311c15927961eeca36831b13150a8e12f8569083e43d42d596b90c460a8c3ba96a49087139c4984475896e040c23a8bf08fff050c1fa919f29611586209951702a204340c5856129c118ae14587fe85d71bd4209862b0c460bac3da9126907b1bd43f4481d82e65a02175c7ff082618ac2d582ea8ac3008c2b04437896e0bfc08184368fff1bd420f87d50b5626a23fdc6f50e391fd63db85b10a991f7e23e87348fb7014c04f818f224a36eca7e82b0826302a40988ac08aff04bcb99453985662b4429c857e8fa302fc07f91288f871f0c87447ad8f5a3f0a3aecd4d1186211436c847b052656dc9ff86110eb91f0ea9588b28f5b114c7f647a58db2404a3c7c2ff0a1a00f405484b70b9d034e14e80d2805b00b4806441b87de102420d89908f0351a43c0891e8f131034b7e44538472114a3c3cb9b2871198e3319551286d1e06002921e8ef316642cf8e1a8ec71d8c5c5476f82ba4c02179c12d05e51d8e46188bd108a109e417881c88470a4421190f085e711ec32882f3084e05d482244ad895a424a3b0cdb1028a242a2f7c2931fb90c7e87882b50e7e174cadb81db063e17ba0e9c66d0576122c0e945658cfe2a9a229c1d908a50e3e1c78564830f061c14b829120151d7636c91911a991d3e76787479fc241cc1c890368acb11ec36c8cbe840b0a4cb2182050aca4a42359c7610ec61aca2abc2770aae1ee43808bab2ca51cd61b8826b82e62194418931100160024ba4826a84db146439a85a3086646ec37a87d509a213340c8949b0e8d046e1b881730cb60a741fb8831108e441c136811a8e8f0f74408468382ba1a0c99347418faa1bb43614157a6a6169428c916702ae30aa16ed1bb0866241c16e898087271d9c1c943af8cae0eba02fc05f124614bc07c8bc50d951baea618be082af11c403a86170cce055c2d28787099a10ca370d00d1e225d5c7e746b982e64a4234ed145087517462e890528c7f05cc69f4527815200f417f8131235e21246de85268c7b34c404a42cd9f660b347ee46399ef63d141668f3c8c6f1bd4b6c462d80ee18f426693e284371edc10d45d1a1d643b22c8d7831f41160e19e95ea8afb1c1c2d1913318910f9636a8fba8437107c2d88811102a0f94a61821a8aaf0f943dc83be875f04b428683ae8a7f14945e58e008a5b122c295c6cd01dd113609b850d089914766f888472bf64c92226c65b06e211346f1451b973606ba283c65b0ba11406328829d03b244ac00691a489b7117c43644ad9fe21384823424b884a092a251c58f1462155a1d7c3af0f0111d6421951e886f04fc2568d468853143432d90ed1036113444844278ca2143423d9415272e22fc45e8429084e478c824853722921e6c3cc8712881713847f243af86e25e4a1cbc4e11ebd0dee2708fe886c73ecc4389062863b1b44a0c431982ca297216cd2fd27a108b602982d9045a01a216fc6d31bae0a5c47b887f1ce1074e37680ee821705142c8810a82ff1b4c3b7410f80a601dc23992dd23e649c449d82b11b763cb411480c8821705ec5f697b081fb05440874083848a10f2026c083202a042c026808b063203f2091c0432bd201a2085c04d01fa1be407e804d0216048c01f85828247020c80e80fd02164d5480f90151d62102c71d410b8106074a07ec0830b7e4052041c123010659fc091808305be1d04091808305be48aa041c12301060d94026810b01fa1104bb484371ca503f604183651caa3b342838ecd01060d9472a810b009a007c9aa80fd1495042e085817f06390d5e33f8466863b020c152c365116105fe0858083009a048c152870d02fe2d441d78ea51d7a04d4b3e90c4830b061476542a58216013400f8a4b054a2942085c08306ca39547668507063a3b3404185b10216013400f8a4b01060d9472a86cd206a3f7c29588a4863b013418e8ecd20ba120c83686cd0e8e41c441a85eb2ce23f7a18ececd20ba120c04183651caa013400f8867149505fe00f817e8133144c0c08098850711e443541879d5a0a4c779417f88de1edc2d8808b04fa55dc20b8af327aa0f9428e851b2b06203c3b2942682174f2c20b87bb0215043e086810e8247020c1b2804d01160e5c02c817f1c5e39547138283269a061c14783571cb63484722823901a6048c525801f1b750a0e1b28e551c5e1b346fa847d0506396c9aa8e5f09d222ea141cdf50522076472a823901a6114c5258201803e397a0bfc39701060d94026808b02fe28b49a6818712460a3c1ab816f06f60a0c1008aab2dc62854bd34201a06a090c34e813502a626c20bfc397009a05fc18e82011d4a3a8423a8ed6840301341cb817f063a2d4436682010df20d8c10e8fbf142a420a1b1cfe91f42)))) (q (q (ReplayFast.packedGroup 6 0x13c077848b009a40647ba844120c24d540d2907e809f03bc152804f007e1cac15fc09d081d013e15280ef0056027401f872b057e0c5c1a6819d02f611046bd8d7f1fba195c1c0905f009e40cc13a834e870311040ce809d007e036c1d082e0869b00fc3959753007e0aec1bb872b088236044ae9066857f027401f872b057e1a7c3688317069a5d4cbc78597001a0144249838311790d36368803f0e560d94a20844120be40cc2c9834c862f00fc395975a85e31e2417442d182a65782152c0ef0056396423c82a51c2a0b442968e3b283a110446188bd1ca621149aa8e5f084e37d416cc6e329490b461528e150b2e02746fa975902f64d5472f9415117a20bc1fb8e2e854b122c02684411ca65b44713848b009a02746fa847926aa397c28981810a0238ba0f6c4c11929034e24582bb009a1b7cba9844120c2507445f884703da0c8c06990332bfa4b2c78e41ed8dbe122c15d804d2ea6507446288590b2e1104a5a95db206503be015848b03da0aec02681a91162110407782d109160aec02682a485a30b4424582bb009a06a4238855f05a252d416c82710b2e170436f941d118a21642cb95da85b3122c15d804d1eea167c34840ef8f8e03bc39c870c854b273c15242d1888200fc24582bb009a06a416887c705e21c3407742d390b62032168cbb90b260a92138c48b05760b4a0f6c02b116216fc0f6827103fa122c2da89cf013a17845878c8b15661aac0bd8193151109c60f6803f2882027413884472076102c83a427188f211f4768426b8b32164c83941ed8b7e11c41b2803f013a49c447c80870bc2064c0fc8a8b1916167c5448545152219c40f682d105b61bd44018a7d14f2301c3138a8e837b477c13881bc81a7167436f8760805709ac069802b091601340d483810b320b6418b84410f8e56cc22086df1ca64d5472f94a508f650542f488c3108a19121a5ce150c4a5d4a18bc38105b238ec179c62518150b66245804d0b320c5c36f838906960b6402c9355098e17a4206874308f650546d888c3108a56dca0a88bf108e22f467582f2881b11f4a9693951186211432f8fe886975d4c74a805926aa11f42638f7b272a17a41a54389998e37d4bac847d26aa4e541c48e5e862f1664220901300b24d54263901f0bd250544618845062d0e06245804d1cae405c75c844120be01649aa8625098e41e476785e9282a0d2eaba865e85b311043ee426b84d6010c245844105b2247440b42d98056034c2df8a370b320a92169c04d16d109ae069826b11610a9622382d284d700fc2458441102e016403684c7044e43e20fec27123be094401f8075177e06f40388c9b2a4e1a920e7c1030cdd034e0e7802b01a607f4bb4826b28025dba0fec1fd04d6166404e84a72a4e0b641528a5085b30944366871c854b10c423e8493117e478c5f8426ba3be09c41c281bc83fb28dcbb4832281a7073c01582d9069600fc39584411f66034cba981fd2066549c1358f1c83fb110404e81fd09c23f72069c03f0e565104bb7803f04be0e0436686d101a611dc152840c88ef04340a78c830b560752206c2bb06ee0a8c79442a58b32052c25b82a5119e36f405b803f2882148c17f803d29a10e062cc834d93c600fc39588d3110a225c2208fdc8697073c01f82d90e5600ac19142d9839e00ac51b834b05b2111c81d8f771f76549c1358f24869700fca208a370bc20b6481d8fad0b32172c2d58b0e85b302742238ed308fa102a152c4b71f2109ae01e847483fb11dc8d941cf888202740158e571bea394c23e859911624d5472f8eaf0ca21b44a0a85e9118621140fe86ae81a71c5439085e5263902fe15d837700821582015c2a5017e09ac069847112ae01d42388617007e06a416c805926aa0c2c0158a51055a486493891a723e602840c6822d050a4a9c35b812306d65812015c47100ea185c16c9355039e2da4015848b05960d220e7c47100ea185c0e782d9888200fcba990331fba404c1fa86df05963b2c90c927123e608b435b8af885971b7c14882ca84d702fc15280d3007e11c403a86170c9e036c470838124e2049447c809d05b20b849aa847111f200fc06d809d0bc209ac75e8ea515660dc4576426b807e11c4938812501b600ac253847d088e5e9413542e1888240cc76587df1fb90b667af97531eba4d542f08c8b15d9034e43980bf854a034c05f82d8859739c41258876817f02fc7bd901f0fde3b5c2cf834c83d33fc4823962125fe21da05fc0bf296a1b443f781e905963a5475e859f1a9a230c4dd8b511ce10b2e17087ef03d2069417080590fde07a423880750a32119c68888a92d5e1e5c2d19301088e15340ae8f770d3a3abc2f9866a83d33d44758859f282a22f45a8824b1f9d02fe2388957017d069627481a4817f11c417086251d5e17a420680bf034a3af41fa859f1a9a22fc462874910b25abcae287970ede3a220d2c6d108f60a5c32f8903108a21fc41b88c305964b5c0d29394817f1b4423d84711e7a344474a8297069622a432f96af11f6240c1c48797107621fc41b9301272a0b24882812502ba13c427f81e9001202fc77c440d9f4e3d44758859f282a0e8e45f910721d23f3a170c4411af6404cba987ef0b3e3b2c1c48d4c85b30b64bac9769073e034c17042d981a60e8cbac82d91cbd0b861528f571c76396c3ae8e2e85b3) (q (ReplayFast.packedGroup 6 0x111c1ac417994a2167c9aa94151dad034e1a88eca809f00ac01687cb00760ddc245804f01de0134069809d0c12097c9aa823d19d6339c6768ed71d1211ec32886d102f2104c75281a51da247ec7678159025e10f461e8f851056268c4ce817d1036090494c41a588260164263843d0bd217e4415947b085a211440d828f03161ab4ab287c50b0d05e6245804d013a4d5476b86d104be08f47448ebd0ac6212418e8b6b1d9e209c2d887071b7a04c463a40ef9ea2027474a40d3805a122c026809d14a1013e2459753009a0afc016c02b005a013c2cf848b0576013423e8b5b272a024e45f8df111a1013e15d848b009a11f41de402d809e00b420e804f12c200b2027c48b009e0134016802b1ea23e9c01d85bf26aa5edc306404f805a00ac02780d3012603bc01d933d1be222fc411882f26aa167ca0a907f24ee00249dc40ef88823ee410285970da20f42049c0ef267a37c445f882b110a4d5423e808d012605e4a0a81a51ef505e62c9826b1eea1c1c0cd4093a6aa097c0468093282a3dec11e83c481274d5412f848b0b16164c13585b903863dd436896af0e0e107c672823d00e64ac404940ef84be11047dc8f3d040a08f4368974f0f51034e027802d0056034c0778fb91f76165c36d83d081df4cf441188b700b2111c5e1907a81a700ac016804f00b22da407786c50076111c83d859301a620f446694fb20e903be223907b115e40ea027c02d06ee00ac02780ef00b2131c2f985f9270a13442669355061611042cf81b3039e01f4583882b0d9a1b4440d82051fd205e40ec8415058e1eac14792c70aea2ebc44a836f07da37120e7c44108fa000401d8205237e50520d9c59f088206cc01d8fad040a5b1c8d041b38b3e016426385f9270a13449aa825f0616110403e8b071056209c41486cd0da2217c6de8857040a40fc0a081b31e520104b6580ff2eed06ce0a0859f04be1d5c0e78103211641e42e1816f0afa19343f191bc81df00ac016804f06ee167c07781b300761b120d9c1b300b20c2c23e807d160e20ac22386cd103610543ea843b098e23247dd8fe5099a13442fd865703b20f4c96387ab051e0dbc44a8811060e2ebc39983ed0ee60d0a0d9c0d300763e8449a8fbe81df013c015848b0d8a4cf44158823088e0d2440d90dd124a3f92069cb070da20e7a027c02d00b200ac027825f26aa131c2f480d3047a5d3c03e882b108a110423e80ef040a06967f486572eda0f4a077d76d2c99034e7a289351ef5013e0158b69009e111c7f282eb126a420a027c8cd005601e4ba7807d104e37c46de88bf088e3eec81d8f250c56420ca0a84f109fe2622016cc0b005a0ddc069802b08825d140278fdd126a419c378847d08824184ba9817b26c6206c7ee8179051e094438880ee82f308fc125882281df5d4c2cb817b08825dbc1ce91a1104620a4417885724ee06bc02580ff2501013e027974481a700b41bb802b08825d147ee804f2ea6167c49a90670de2195c6bf8d7b1b0218242ac8251008611f43ea80d320be51a40a1882b104620a4442882f0496215c8898179051e0a6414d841b12221c44512976f0f3a351c33b84f90b8606d432683f304821fe44498c2912661f3a069d75308823f7449a90670cae360404680d30f760e7417040d3a37610cc07c85a30faa1bc4405857d0bee0b72027c4411fba24d48338d8100862572016c44120265d14016802b088211f47d990611fba00ec99e8657123e208c14790f52ea6144cbc0402dae8a00ac220802d2ea6097c23e80791f663f7401d933d126a195c48f882320ce0a3c41790dd0de23f4c22c86670b3e013c730905e809f168c4ef87bb0f665a8414585e50dd500b62208fb3267a20ac40d90f5051e4c82015c48b005603bc152804f009a14b401681a501a64d5431282831da23a9432b8e95283a47e445f8749056a1cfc3a18657117e441c1778749056a230c42289bb2f66174cb1096950a121444287831281a7034c0d2c02d05e5034e15281a50056034a016c0ef0916013c026802b0a5a02341a68441005a0aac165834f059606cc9aa865c85975d4c9aa8f971f3a335c7a642ab891601341c082ab03660b2caea952c85970164155847d200252544618845137a197a0d9c44121222524324402d869a0694015804f0a5a0a9401f80ef296a0e0c1c482cb0b2e05eca0e952d118a216401693550dce3f6c07f81b2805b165c0bd8441089e00b2165c389296a110481c82cb1fde4d548044389a96a122c026975326aa3db47ce83911e990e0e15281a5296a0d3423e802b009e14b414b8383055640e41fa8d6a87070d34015804f0a5a0e06245804d1eea11f43b1434d869a1104077802b009e14b480c901302f650749aa88bd203e20bc1fb8fce834b00ac027852d054a03bc0d28389091601341d0844107020e0ca0e88bf220e102c3a18ecb1fba47cc206c6572e21102e2208381283a22fc88394ab1d4a18947ee43a1aea6189474a4389834a0bce02782a505e63ac21c1cea10c4a3eca1c0c6351da108167d993551f7d06960d2808d0056013c29680ef088208141a7c59702f6507445e882f27622d449aa87dd20250816027848b009a03bcba993551ef603bc245804f009a5d4c9aa81a5005614b423e848b009a3d147a88f3d0c720034102434d809e122c0268f50862f2d449d841a58056) (ReplayFast.packedGroup 6 0x1c0440f4093809e024c245804d0056274c23e81310a0e16647f041318b323eda049c5a5005655dc245804d0e02107c3db81ff0691013e02780930056122c00f8f7b009e024c0158e1526ee1b647a840938056122c0269377003e024c0bc81311cbe122c026825f00565c549bb8e271cae3964bac8e2f1c8a142411e94810406158c70284c105fe27da0bcc48b00561b34049804d02625c540bc418b805611bc245804d003e107c87a85b10f6e2cd4672881107d21f84394878d09861fd20bcc48b005601349bb801f1cb239142c9821a826300ac245804d26ee034e245802b003e397c36a8e5a8127122c015804d26ee024c23e801f1c4e395c72f86d51cb65c5472284291c5d024e0159577091601349bb801f1c4e332c72f8e4513265d4470282ff113a38bc25790e910822652027c47d009e016404984c70bd2034c245802b003e3dec79e8e151e8a4ddc45d8f5081a7016426385f90bd20c2c015866d04f2122c026937704be1bf4216840705ce0a3c05fc48b0056007c7138e2f28f6397a049c093091600ac00f8f7b1e7a38547bb8f4526ee114c7a840938056122c02693771161013eba9848b009a00ac9bb9758805b00fca20402b805600b40278e5d088241940498ed5088e42049aa9085071e3f9a049c02b091600b415d804d1ef2167c0278e5d088241942ad847d092622fc45e8df1220e20bc4bf8fe6805b00ac0278e5d01263de405f907702861e2c220906508fa00b49aa90851fce0a7432d9392817f00ac80e80bf0086024c7bc859f009e39743c5844120ca01646d18279088e42049aa86e7015a42147f380ff20fa0a740bd93b11066215cb4040bf80563ef4015804f1cba1e2c220906508fa02fc9aa90850a0e3f9a05fc02b0f16024c7bc859f009e397484082251fcd02b626395a90875024e015901d0882419402c89010056013c72e844120ca01640499077015a41f48fd88cd1e4d02b6015809320ee166480e8da3015a02fc26094670b562bfa056c02b1f7a11048328059207a23342b185ab295a3c9a049c02b1f7a1e2c0468a4b012641f4056819b207902b6015804f1cba1e2c99e93e71045024e015901d1b46264c2d280930826056481081d10316188a049c02b203a368c4c98f270b4a013c72e8fbd007640f45f982ff104e36f4049856315bd024e0158da3132604c4793404f80561104832804f0c4a3b52027c02b0916013c15d804d1ef2167c22090650ab611f4249802b0916013c15d804d1ef21104832855b118a21645ba802b0916013c15d804d1ef2167c0499077296a1a5481e409380561104832803f0126247476a409388fa00ac0278fbd088241942ad8059088e42049aa9085098e17a445d8fe6809f00ac01f901d005a1caca39402da8a200ae245804f057601340d4802b08821b7c01680d30f8e02b402181b3034a0964049817926aa1b9c9c294a501fe03c42cf85f903863ca497d937f105620a46f888851036215c45f941d092641fc225818f0ce63fa479785c3051e1d7c969903f03ae452a0e1c59f01fe122c15d804d016e422c08a816f06520ac47974179812609640d9804308821f1c029848b057601340d486df20ce31b40bc8f1d26fe37c445f941d20c20ab4037892d24fd05e636f817903a5024e0d981c30b3e0e3c24582bb009a024a0e1c4410b3e0e2ca0a41a58056013c01680d3015a070c02984410f8e06ccba281a509160aec02681a90dbe073c6f888bf283a111c1cf8f2520f64f8c464892d055a5aa20e7c02b009e00b4069937f036506960d281b2838700ac027802d01a606cc24582bb009a070c1c781cf0127024ca0a41cf8b3e06ca0e1c44120c6167c3ae8fdc8367122c15d804d2ea609c49aa817d1ef5068ea4d88f30a9905f61c78f44815b00ac0278441005a034c3e3805309160aec02681a90dbe02b40be81b326aa52942fc81a3040a4cf42cf882b10522ba4298881b10ae506c3cb81c31e52123c9538f2f081a3fa20e1d38509a2167ca5285f926aa122c15d804d035204ec08180c72a6206d483c816f07de3cbc8de85a30d7a31220d9c17d0056013c01680d3015a068c0d9802b009e11043e3805309160aec02681a90dbe167c2238fbb1e4a420c5748531008211e43cb907b055a4f8ca5288c909a20d0c088806f046a0da41b09121051e3cbc2bb83468367068c015802d009e034c05681a58dbe01ec6f888bf283a01ec41488570276031ca98844702de0e7c83a91bb20f5068e0be802b009e00b406980ad071e11ec02786df0056167c126417d8056013c01680d3015a110436f82bb00f2122c7d997451af635fc99e859f105620a45748531110a206c889844908f611e40d193fd0e7e419c83083850b9204a437687d5050e3f7462d81d925a60f549a593b50ef624bc4eb954c82f3167c08180c72116404419140ad80a6122c15d804d0dbe3cf4ba98b691a2a344499e9355105637c475f84c708763dec4428845117e17a4264847b0ca24e44b80964d0d5a35345c5873f0ef6172414a94e709e224bc1a98515015a1282069c4411d96034cbb48a5081a7122c15d804d1d2a11047658ea12cc605e2027c0d30056122c027809d009a3d442cf864326aa407c23d86c12829013e01680d3009e258475840d3805a1104069404f805a1f2c015804f08824cf46f888bf01a605e404e859f282a))) (q (ReplayFast.packedGroup 6 0x56ec81940e9888e024c074901b026308747f240e9812606240748447203641d436c8b74823706742ce8eb881d3024c0c480370056111c80d8e5b052e1b6413f8207207656ec7f24093806e062401593770262046cab0818f04e6176c37e932d04a24c740fd8afb254a0674021808d0cda09e4074824f032e1b9c049864d076a0ffc3fc82e30fe64dec2cf81f916a5065e01b802b023609cc2ed94eb03c207ec37e82510916007ca9c40e9806e00ac08d825104e6176c07494ed10ea1bf457d92a5011a122c00f917905c65c64b29820a82371104223906300b2046a0c7c19d0286065a0c4c1892ea600dcbb48b688313122c015804d006e007c2b389612e8904c6015848b003e00dc2b391311161046e01b8f9f005609cc128808d0916007c38082e505d210242f840d38e024c5201bc189026200dc0698189011a046c245818f0056007c7df88a3267a167c411882f033641fc0bd83168337122c015801f0b460acc5a88aca8313034c245802b003e397c01b848b0056007c069808d031e1b3408d8fbf203e0e1c0c484410d42419a0c4c48b0056007c220906700b211cc03a8da7203e19b413c9385098e19947f48b51099a17cc8c081d903e61ccc14087710f6240fc3268e0f07ea08d4327861f058904c601b80d308fa00ac245801f16923efa08dc11b091600ac00f80d31f7e00ec01b859f0882419c7f4822500fa420c414825f10ae04c479480412d9603fc40e4131891600ac00f80d3006e3efc08d803b00fa20a442b863e823700ac9bb80d309160802069c18f0db2034c01b8fa70d723f3a069c0370236034c098847d0a0e00ec5888fe08263034c08d80371f6e3e8432d977081a700ac9bb8037033a046c3bc848b031e1b3423e808d1cae389c0699759026216d472c817b059e064c4e1413180b200ac9bb8ccb0cda09e47179385098e134426685f30bf244cc02787d9060a18ccb2984291c89046e0c786d90236066c098411b8262046c01b847d0b3e0624283803b19823f8a0c4c1310236063c36a803708823ee47dd8fb31f4205ec12f805907ee20c46f8807b1e0a010403780ff06bd04c6098811b031e1b6401b8fa702f340640bd8188826300ac9bb8178823704c408d818f0db2066e23e8fa70a0e3f3a098c11b031e1b54015866d04f2066c02c830b034a02b409841a580b20c2c015866d04f202b47dd419b8236110423e8fb30a0e3f7208dc19b005611bc0c786d926ee168c3db8b8d024a00fc73b900d006e046c7e7419b831e1b6471d81798336063c36a803702f2396a0cdc18f0db200ac7d393771c4d063e0c7819b006e122c015801f16ea41e20c7c1b308fa00dc0c7819b03520694046848b0056007c72f907f007e39dc0bd903f07ea2d44a5741a9835206ce0cd8037091600ac00f86151f7d06a601b818f0336069428c808d03520164185802b08de19b413c848b003e397c5a8859f00ea00fc73b8467207e1a0c3458f288353110424583a700550696015848b003e407a0cdc19b034a063c01b81a9006e06cc02c847d098e17a445d8b751fc106ce220847d20be3f742a59494835311f480b83a3292906960d28036833700dc0d48615033506a60c78037011a06a4245802b003e1be41ba41a9805606a42238e5b203641ec01f8e77052e5ec4680903a835306a4458802b0cda09e402c830b08de146403a84670d0600fc245801f08b906a6220802b1ca6404c01f8e770b3e0a5c819868b1d1e3c720c7c02b006e122c00f818f1f7e122c015801f26ee185472f418f831e066c30a8036833700dc23e859f0336124a0d2cb751f6d066e45e882f006e3e840b983f6831f00ac9bb975900b211f42638e2f0bd20a7405f417980564ddcbac8059199619b413c80ad1cb238bc063c17b2521024e02c802b0cda09e4020848f24fe5b2a027c25f00b200ac3368279270a131c26884cd0be644cc1a187750c9a07241824037806e013c23e848b0056007c7bd8f3d00e7141c7a24037891601340278093018e097c01597150882007c01b8179031e419c83c903f047a4cf40a680731e52209c07f84b705fe117a0c7c17908fa141c01d848b009a097c0159715088211f487a828f00fa3f847ee8fd71046209c11e814d105e36f40398f0b012a03fcab741798076122c026825f00565c542208079003e05e4833903f047a4cf460a80731e52209c05480ff05fe57e20bcc6cd08fa141c015848b009a097cb8a866d04f2107c3db85b104765ae41d2881102f23f5a01bc48b009a031c01b802a818f031c0c7848b0056007c0cd908320f216641128fe8833704c4063418f80561b34245804d003e031c098841f0f6e16c440a87e910222cd481f817986fe1d440fb413188fa1b542838fe4818f122c015801f07ca3efa049c04f012604c4245804d00561bf4b8a847d018e00ec89184c107562c0c278957e818f122c026825f08823edc7d980c7047a3c12098c02b08de122c02686fd04be2a8cb8a8079011a19b413c801f026200ec03991230ac65bec07f8ae303ce01f45838ab9163a20ac413858b0d1a4f0440d8dbd0a9a0f3c60a927a826300ac245804d006f110423e801f1f7e3ecc39580370b21024e245802b003e0e7c0278093026209ac245804d00561c04583803b12e63edc7dc860b0cb63e82098c6c508fa141c015848b009a04c42c98fe28263) (q (ReplayFast.packedGroup 6 0x27480f407d8bb60362027c5210f29009e02780bf004e024c23d80ad023601f436c838f1a9a2ba445f80931be201ec02f802b1f423c2c2ed8259120a074a03ec093009e017c05f94a50be6009c04e847b0056405c7e7807d203247ec788804128fe176c12c8905089a403203ec04f013a3f3c32d80ad00be02fca5285f90be64f8c029830b006e00ac336827901de134426686cd01ba1f2c12c8b4d00fa1dd4399925f254e0d0c3d387d30a421e541f08f2e81bb013c04e8fcf0cb6009c80b80ad00be02fca5285f900a60c2c049802b0cda09e401d80dd264a123c41592a710365c4479740dd804e013c04e9017015a024c01d93251052444c41388c70286046c02f80bf27c61324304802b0cda3c449438bef20aa040c29d85050a16037205fc0bf0db2024c245804f013a0134ba9802708f654dc19140bf809e0274605407d80be096401586f90ee22d32013c04f012611ec01b80ad017e196c013859701d24f8c1c784c902fa1f2c01d807d1056208c6f8881b116e22fc8c2941d051e1aa42b88f2e82fb00ac04980bf009e02b401380e9071e02743db805f0df24f8c264859708f6177c8068141042903a60498441009e027480987a5072a5072013c0bf0cb6013c04980ad08821f1c04e807700be00ac336827901d252949f1838f0be6406431684d1099a186c3de80ef0d9a1dc42d1802681df013c04e805f0b3e52942fc85e9012611043e3805308f600ac3368279092622fc4618df1108a01ec3578f11051e123cb7740e9817e024c0568441009e02748098a1b117e069205fc093015a013c04e847b00be00ac05f85971f9e1b64a0e8ae9117e3e840e987b7142d02fe056804f013a024c23d80bf1f9e167c0c440bf809e017c04980ad08823f749f187c7005611bc04e80770cda09e47e78fe31f42167c3168665099a010c12c8d4d117e063c0e940ad8916013c04e804d012600dc077817d2ea5013e04980bf00be03a40569769009e165c23d80371d623a840c4c6d915d103a624580bf009a00dc74a40bf80be00dc049848b009e156401586fd017e3b3c752865b01d23a542208ecb0286163c12f85b523f6128c74480412d96062475092a515f61e5c1da89ab1a5d062604985090b1e196c23d803b264a1d14415882309be206c45b856b0d524612074c0371d4a017c245802b003e5c5487a85671d7a0a3c750814d244902fe02f802b2ac2013c2ac8093006e3a8401d80bf19823a5205fc05f00561bf40c540ad8882017c01b848b0056007c75986d90df214e2027c0371da211047658059098e17a405f80ad1d9e017c01586fd00b2131c2fc85f30876133426880371d4a33b4049847b0cda09e402791330fb20c143199653089a3af205fc03708823b2c752847b00be3ac4bb486d911763a82056c05f006e1104765805919da00ac33682790159024e05f848b01260274026802b003e0d2c08d80e9007e11cc90c92710c4a043caa4822d0b6a302c2208af707ea40ca074c0bf0126122c04e804d069611ec71d8e570db2525422081d0817f03a4049809d005602fc01f81a90c4a39dc0c486d9088207220c4c48b009a00dc0c487ca817f03a405f859f0126027423d8e591c761b642208e53270a529426485e91c5e56dc47e88db2b8102fe074802b08de122c049809d009a01dc23d805f0cda09e400f87ef0cca332c71d8e2f0db20a4c2208e53270a18b4a5284cd0bd202fcadb804304b2240c43f81cf031f09f418740e98916024c04e804d0695024e01b8df5012603a4767847b006e122c0159377009a3a5436c9495118621142208ecb00b2131c2f495b71d4903a601b802b09164ddc0268e950db200fc73b8ebd2c3e3a9202fc05f01d105d67d7961f1f4503567d984531fb9024e01b802b1d624ddc6fa405f81aa1b6423d805f00f206cc049811b092622fc6f891e3108e286c0c781d301020e1400180071fc235046a2851d2b9656b4905930902ea12d425891490f061964389409381aa017c22080930f8e01dc0d9802b0cda09e40e181e7117e37c450d81d300f609f43e08f0b02be0c3448a825307820f0c1ec88090e4e1e4c30941e78366069406a41d39be2286c8d08fd68387070c06a805f0882024c7d9838f1f41070e0d980d500be1b6423d83248367017c24580d50576013401b975302fa3a5202fc1d30366035415d805f0236122c026802b003e070c01f84730126043c90c92710b6a55241168af707ea3eb481d84531fad017e245804d006e00ac00f97531d2a385403b810f007e06a402f41b38366074e0d488b083a3394c461884505b1073e36c88ab1c8906ce06a82bb03661104245804d0db200ac00f81c300ea00fc73b80930fde017c0e4c5ef032d070e06a8e271cb6114c71741b38916013401b802b003e3a5470a87ef0fd906a6898802a831300dc758848b0056007c01f87ef1d1e39dc370901881ab16fc04e809394a200de015803701aa1104049848b003e5da483340e9891600ac00f839e81ab122c015801f073e024e01b80e9011a122c06a97690056110400f8185006e024c21540d5806e03a412c802b0bb606240ce8043035249bc13f820f01aa00dc01580e90bb6096402181a904fe08440f081fb0916007c30386f90c8d0356373835d01aa04540789384835300dc07497692eb106962cf8d4c8337192c80c41979fba) (ReplayFast.packedGroup 6 0xa94b05852504323cf47a8803b063a1beca898349106207e496b43498bda3cf2192ca4b092d044e18b8113064a3ddc34f834784f25d8a192d21d062d0bbe46e82ee859f0b3c80d432388d2544c2c28996862f0c8c18b818e86470134191912302250c8e08d8113062b233402c8313955a205a089c1130626283c18a431d9ea23de468a8d110a510c6e6968d291f4e14a47de4315809a046a189c113054a074c1898525062a086218bc525043201ce2448072862b00ec0979457009d0c4e08982a503490c164388202857b00ec15e411382260c141798f771ea2114c7a2430f9b3214a484043059e7a0bce90e804c84ef0bbc7dd4159809e23b488b90e882270bcc182830f022611bcaa0811a822709dc3e0846f082605647b283bf1502563c0e581130636454c33e430f8a4a08641878313243a07ca189d21d03a615fc101430585e6149410c830502360c3c8868f5f1df2149c7ba430f9eee3be45c297331ef10c1690e823b0ba2013a179cf3d243a0692177c4451f650b8e235801e858f00ac163829885c3165415741198232013a163c093058e4fb4bce8e8f232e0584aad82dd05b507a61fa829703d213fca1f42dd852e06740c981f919461b4c3828a8c85b740347d38f110a4e4062163c093007e036c16342d9870a06740b98a7d16fe2b12163c489040608860278e770cb6046411d40db81b6065e244869f034a013cbdb821b117608842f48eaf0401036e39781a50402260c02740938126065c769819703ce011c03a869f01b507a61fa817302560b6a0cbd4b5008e11c403a869f11f20b1c898826b032e406c84086d303d205fc81d4197859e1b5c14b8445032d0b1e0f982c705b249bc0ae8059008e01d434f845c85b73bf496b42d988e223e410d94b504761b5c14b820305a739c443b92ff009d0b1e222881682eb1654b6e409381263b4c01f80750d3e079c06dc26b088a3b2a049c09300ea1a7c01f80db1cee0b1c13581751f76406c169883102e64b5a169d10729563f920bac17509120b3c14b86d7047205cc98242cf888a404a0bac2cf0dae11140ba42cf888a3ea2163c1f304360694229804e81b7024c06d93ed2be6512a06dc1f3034a086c0058202817f05ec44397b081274ddc0498471007e49c406d8e8f1566178442480bf062a2b8205fce890206294a049c03f1d1e036c16380bf01263eec7f2898320c5024e24482cb0cb6024c08c903c812711147d98f1d012640ca165c4451fb90b1e11d804f03e6074c0d2809304050afe38496fe85330a6472b42b58dfe02aa155c2ab13d5030e08180c2855713c427f84fd13ce2614a6589f0854b1c24055429b92c25d8214ccd7501d104660958734801708e436b800b0002046214ace5d0ca24afa005c239052e1b5c00542838b422e3213cc041270a3abc02c904f111a465c138d3cf1add09ae9c28eaf0bce465c32042179c5e085c72c424f89121b3c1fc424d8912394c7138e2f1cb63974757829d0d9e0e3210bc1d902f6085a125c13d05fe136c874402b84323dcc01582192c1602b210cc02b0432283c08d424380ae01543e6421986ca48740744027804e0862019c027006509060138242847f009c62e423d804e4eb211dc027206908960138e188437009c80a4215804e39aa108c0272145082e013909e840f009c6c14205804e361a101c02720dd0806013905c83ff009c83541f3804e41b20f3c0271d99074e0138f1e83a3009c6c241cf804e36220e4c0271e69070e0138e068367009c83841a9804e42920d2c0271f69063e0138f3e8317009c69a417d804e3ba202fc0271dc500ae02f802b1ee503be03585e7019100ae02f80ef0d3e395ca4b93ed2a2a03740aa802b02fa3bac79b90af0fae41620bec69f292e0374222905e8057017c01580ee80bf03bc0be8e1527da3a3c8cb812527ea017c7c18e9d1e0225e47cc405f9d1e4fd49f68161232e017c0c5818f088a3a5a0c7c297088a3bec7c0939d1ec1062e2228f5280bf3a3c9f68161280e4ddc645805e83131bfc3bf417da43a03be05680ef0237009c7b840ef86ca03a2005c1190592002c169887881d3009c72a40dd80ea00fc02c845c817f11b401f944b09360b6c82740ad804e41a2049c5cb0f85017e77c8e951e7a3d7c3e18f44809f009c7ef40378dfe4d3a015d05f006e00ac7b94037888a40a2015d3ed02aa1094a038f211d9e40dc7db8fe100a21faa013c037017e110404980270b3e02b404e805f091600ac00f901f20ce41e4a5285f301ba3ca4020804f28fe176c12c86e7120a03fc3ff903e809f017c0568053091600ac00f8027006e02fc220906701ba3ca424794a50bf217cc9f1809320f210842cf866d04f2134426692a725f63cbca3494f307c20f6c41491130df20c14ad687710f2e1ccc92f804e81bb122c015801f004e00dc05f809320f200e423a4093815a122c015801f004e00dc220906727c6132405f859f0126506c83f81290429024e245802b003e009c22080ad084201dc237866d04f2146423380931e5227fc44e40938a3200ac05680bf0b3e017c245801f004e024c01b844120ce52942fc82bb0206422c0b78f2f0562168c9bd40bf8126122c15d804d004e00ac00f8f7a806f1104013805f006e122c015801f1cbe1d0c83340ad804e122c015801f006e3b5a049c027006e122c015801f1dae))))) (q (q (q (ReplayFast.packedGroup 6 0x234013800d033a00ac03c8007011e028c07e829700f2305492140fd80220b3a06ec25104e6010c1a6925881a70674046802b00f2001c006804d014709cc12880d2811f0674046802b00f2001c00680270d3e07fc83980110b5e4184222934320f5018699d80dc8023010cbb48060801b0044013819d011a003403c94970056023c07e933b014503f6047800d002202340ce80790056525c013869f01ba028e83e8f2721b64192047c0112c1602340ce800d00f200ac008803f14460d94a4b80270d3e037432893ed024a122404785090b1a5d743ce853711a6232c442951b0cea1b3c256408fa0c240e422a8fe2801b009c0ce808d000e03f40068e5d20fa47ec793810d11ba555ca62400d8022582c0ce808d000e010c013869f001a018602c93851d5e413c138806a801b03f4006819d011a001cbb082cf061e023a006c19d011a001c00889612c165314008814f0ca20674046800704a225840138489014628a4137828f00c25d7c006814a8147004407e814f0ca20674046800712c214940138489029614242c6975d0146234c46588852a36063c256414b829641820a7c19d011a001c4b08e53088a582c72d40fd80220604008960b033a0234003802b029e00440e582f3059e24a45e7808f0b8608d407e41cb833a0234003802b05e6009c0e5960b04790bce02183170602413a11ec513011a0b3c26785cc83970bcc839414f8022053c0c0d07714964d3a0a7c19d011a001c128801112c200ac2448651029e0604514826f051e53a4030800d2ebd0606046819d0022001c4b08181206e40cc1528304830300440ce808d005622bc0a7c19d011a001c4b0802720e64184152814b888a41ea008c08d033a060403c802b004e122402681ff0406194400881a523be5d0c09281d326da08f4baa4011809a00b411d808d033a01e4015879d0ca2009c0ff8509039e00440e9810d029e320c02781cb02de0c8a008c58d0a1212dc0a5803d05fe269400885ce830306040e0c2bb0099060610d819d011a001c074802703fe3fcc1a7400d8302070492d800d22b10d3e93381d2869b08a415c434b8ca255620acc21d009d009e046819d004e0564a8a81bda87606f40264159833a02340139515011a06740138079005600fc244804d28824ddc11d82030ca2056439582010272135a0acc19d011a009c02693770406069432881f30b961b3c0ac8672863f1b4c18f422d875a08b2191c4890a01043e9bb810e864312242834099890e026218ec47f25dd04d609a8c0080270aec00942e385c60c82177c2e325150866872801e83731ba400f4025802e0092097c29d009d009e0dc8073004e0aec026960b025d052602685a90086016482793851d5e58dca5f84d1298e2afc867412f825e010c10c82bb009a0bbc0a4830f8ca224a45e786d31466170c11a80fd2eb90c16222903a85df0524047c66d011e11146ce8f2500720c3a097c04304320aec026812f0646323a10cc2bb009a16a48278235093237845e7846b149504be15d804d025e052618d94c4825f023c222919720e9023e6bf8d7b01063c72013c1b900e60ddc047812f2c16149402184890d3e01340e796d10ace080410186510292158411d802709ad0526026869f0ace080cb68820103a600e425b8149009e0a74040882b1046209c40d882f1b7a4b4c9d7800f02de16ac3e8412f825e0afc90e9016825f096434f804d039e02b42b389930406074c3288039009e0a74097969b0d9a5a8c11d408f86ee01cc0dc82ef011e23747f982ce811f0c142d48043011e0b3c02c8218811f0c144b0831d011e418c7928039029202044ee8822863b557412885250982519c7938a4b1fce05242db96a3053a4f640b58b80811f258412884451e3a00e4047870b2d4640ca182c04d03e60c7412881d3096e013c18281490072023c3678081047620b4413826f0f450bbe0dc82ef00e50c8e086815306450c767f9804c85df0bbc18b82cf2636323a18bd21d12c2405a177c04d03e602b41288ff303a6013c14e82ef060b080c13980d285df196c367812f807204bc21e969b13f6208c11d879704d209bc20996c0837301cc0dc82bb009a582c34f976105de2afc75741b986ee01cc0dc82ef80b2010c07485a904334e14757904f2c6e52fc26894c7219d06e6bb080e9057e38ea0c7c6510d9e3c0a039c007022601cc79e4117843a3d2a089ce15000f044c0c78219022e582c0dc800704ee0bbcb1a933d104620bc760907b20c647ec46e8f2485df09dc7dd8fb905de254a13bd0752c6a3eda003c2991c4e396c72c8509000e2fa472e41b99c76406c7d39017088a404c46e8f1128aa3f3a08bc1172c16063a08bc219031e044c18b8305022e23740dc8276863711ac47741b9a67a58d441181b920c5045e2d48117043a58d47f24117ae9e045c18d4305860a16a408b84c129020a5c71385e11cba4f1463293d911dd0c5e10c818f022616a471d81171f4e405c16788dd1bc2292c29f901b2e663c42003c6d7047212242e59737000e1572182c8dd2ec10866b5a818f84320894039818e843301340d280e904320aec1bb8317060a0c740f9834980821caa18ec30522461812182c305063a073c34f8151082601042b08556863b08ec6e4882b103643a40274317822602b210cc11301d206940e980ad28aa013a089c3170226) (q (ReplayFast.packedGroup 6 0x12240a58e5d16923ef20a5c29709121b4c0978e27029623b443b90f30592170c11a87051132191a0a5c4892f0904be3698297091251a44158823108a20bc359834b1d8209142f48eaf1af50036051829700321a7c046800d00f2080cbdb812f015a0b1ca5a82d3047504be051801905be08ecafe8196801b006400680e8814700640a580a3232a4034097944b27da09fc0ae8fa71f9e405c874837110de212ca2740a38296006409780a3202e05749f640a3825e052c00c84890b3640749f68651024a056c051900c829700640d0869f011a01a40638299025e405c020814b16a2054c37d85db2a26242480c900d0282490a0a5c01900d2031c0978041202e068434f814b02a7406c222826b2025052e7d386fb2a2605e2063c0191c760064244869f011a2d440638fce825f006410d4069803238ec00c806881a7023429282c68133292c24d408f9eb602547a04069a03a025400c8fce80c31c14b7f4025827601ec0bd8b47105100660128018804f435c9264025804e0094003808d0d3e010c04c8961025e01a40a1806128a6420415f90fb2aae012c07f928920f901a6097809912c2001c046869f00c2514c84082a520ed018615d837704a209cc38180d305ca0ba4030884f0802023c034412f8132010c0138025012a052c0a1812f057e43ecaab804b01fe4a247f1414b804e025404c812f054a3f82097c027012a25841658fe48133026401380250912013c09780c78cb61e0204cc0ad018e558404c8202812b122404a40c783e602b417b808d0132080c34f81cf018e08ec3e0805904e60aec1bb825100861c04a3e96532dd2094c2ee85d72e32213c9af8777087e225454b8392818f013c32d80250912046204cc0270912013c04ac29d195e0014000863c803300640638099004e00940038489011a1a7c0a581430b36054c384825f00e203fc0c0803b264a208c414882f10ae06d41f782e7051e5c644278095022a012cac641818296569c01380250ca25dc20a9c0271f760c847f2414b9f6e052caa190768297009c01d8caf1fc1031e04c82a5013200647dd8025029642048868fe5018e41ea0a5c0271f7600ec6578fe481e35c7c03840198032550c04cc027034a0c840274037834a1ae402740198c12009c012800709121a7c00c8037029609e402c888d01fe026483b82310b3605cc286851a8133194443897711f6d00de1018871034900660138609004a001c2f08037029601649c2801901e224ac08a806706d61c2c9cd40198c121a7c0138025011a00dc0a58eaf270a0164ba78079000e01c403582491ade00642dd872d0e32130c0a9818103123c9c04c9076831321c436788071e0906065258871195e3e820a9c469232e12649f28baf0a7a2e140fc8a588297514c3048027088a0d8a01bc1d30406313c0d24025806e009c03c808d00e60aec1bb869f01ba0094139870301a5009606e814b006e009c03c808d00e6001c4b080790912023434f8f791eee054c7b78f450ca20afc3848f73084a0a747ba80250a124acc137912b10463834002808081a7012412880d2804b0aec1bb8d1704a20b94174884f07b6009415c812307fe50ca01bc02700f2023403980070d3e052c06e80371eed054e1528f768297009c03c808d00e6001c4b0976281fb12dc0e940dd800e046a069c2e905ca0f6cb8c82b9067e16f4a19406187b65c6406e403792c2094402180fc804f001c244869f004e00dca03829900c238544b082bf0ace394c72c8e5d084a05ec265865124a5018601380d3006f0184013c037011a009cbce807302961c2402090fb093e012c71385a7042d053e21287848297009cbce95431c5e396c7138e5d049e0932089c12d02e65d54ae54027804e00dc003848901d2046c9bb859b0406549c328823b028a044c39784d70401044e9bb82032a4e08ec0d281f30b961b3c1e440a393c605ccbaa4037806e028c003869f008609444b080d301fb1c2487d82432aad034ea03829a814700dc030c00703fa03a201bc02700c200da04cc4b727b50186bce9543011a01cc702859b1c4e1494a4084c1000e1a7c72e84371c8a1c2c20a806104be01c41739719109e0452030ce5d1c4e178472d93c50d9e327201bc027000e122407481d3023606949bb84b7027e080c32881730ea6411441c4027811a0a64163979d015900360ac821a800f0674046803700f201840268007001a009c34f80112826026410e8185088a3f9204cc061059d0226788821d1e150186006819d011a00dc03c80a3000d00de0068037226200dc006814b004e1a7c00894132ec100de0a7869f01a60234006814b033a044c044949700c2054c01b80fd0302026481990db1e2d0266a55881b106a21bc425829706e202620c0cfb321b63c120a9c02705b5053e34f80d3011a0674089814b004e525c01b852509820acc7918b5128dd052e069804c81fb3f7486d8f0a81a70034051800d033a02349bb8112816309cc38182512ac650a41728419080e0374a9f808f80ae0ae201bc19d011a00ac03c8007001a009c06980a3011e043401b827d086a0c3408389db17ce054417d80b12866038c2eb85dd04aa12fc1bc871f07b100de04680fd006e1d3a07ec3771ab6405c0a98188811f00340ce808d005601e400380d32826009c051869f0022023c13e82cf052e0acc553408f8d3e) (ReplayFast.packedGroup 6 0x46ec3ea845909a226cc3178b7b0685006699e882910ae20ac42f882303e6172c05b859b028634ec3cd814321ba00ec0b9944f173e06c45d181f08017001c0d9935506fa0802003c01900160234034802b00f201cc0418037000e0a5c04784891ee6024c7bb86d7088a3dbc75785e91e8a196cadb88fb1206441c41b854104cd024e77c803900861bec2ed8259169a280c7a287511ebe084c0a381d72465023e003800b00d20234015807900e6006434f811b006e045c04783471eed023e7a286fb0bb6544c4848f7507223d7a00cc00b011a01a40158007003212241de8f788033001c00c800b011a01a4047802a80d301a429284c1000e1a7c00c808d0566002c01b829728de3be2034c00b000e1a7c01b829700d2020c0499195011244c40468f451ebe3dbc7ae8f3d03b25ea40fc86ff2f31024e04180690016001c24493ed02b63d141cb8f7881134fb4022807526760164077408380160372034c00b006e001c70a821d1e8900de003800b00323d42006c6972709002e046803700f201a4005852522620b1a005c0070016003401b806901060224081829700321a7c04693f5282604646474089a7ea512c78e827f1e0a0ee4785408380d200dc03c800d00160064788944b020609fc1408fa701a640347e79287049501a601b8079001a002c04680690106149404982c7296a465c16e408380d20a5c01b800d00160064003869f011a020c081808927ea04640308c8e8113040c14b8037001a002c00c80070d3e02349f68125023202fc8394083806e0034005800709123c9c79093f50ca25d7c78e814f00c23c8a034c037001a002c00c80070d3e023480e8f1127ea4fb4809812500d2465c0548b5129764062034c019001619442449017250e166c0894037801a02f48cb800d006e020c14c8089017a01a409d80bf00721224aad907b0dae11148308eaf0bd23f8c9b995b6817b02240418037001a002c00382471e4202fc9f990728113020c0068019202e02248cb90188113023404182990032002c788813b09121a7c0bd979110a220bc5a880968107002c00c80070d3e0234063829700d2040c08c4069801600640448e04806f0034005801900d200dc29282990112040c09d80bf0106292ca89907c810704ec01c829709121b4c21e8a9d02a6209c00486b31b7a02f41768082806f01a4005803705323c846c78d8b010641da01bc0690016166c5548f27025e3812006c48901b6080c006803f01aa0884056400d81b6080c00581d30206006410d8297000e1a7c04680e9001a04ec08c80ad08de00dc0f986d7017e07fc30b82b30aca0dd201bc13b043600dc100922f009d00debb480368233149425b84c1158e012c52640db840a081c00581d30032086c046808301d20354056809301aa02b400c821b0016074c1038205010603a4328848901b652d408c823a81ab002c57381d28147166c30e4095896e04fc08192370002040caa3404bae3e0adc19c83290229002e003808d0146002c025919502f2025404990371ad207a204ac09501aa028c14b80190d3e02342cd82b30b4e2b2a06ac0a30032001c14b869f011a0acc0fc819314f9012e005809508d6028c14b80190d3e0234025829902f20acc0bf8c8f01aa168409884451fca48bc0928141171a1f0481d41318a3216848b3846b20c635f436b86ff113a27b44ff846681ab028c025817905320354222813081ab028c0258179001605fc64780d5053212248318fdd20c21b5c0ac860304fa0c340af87c1291905fe051804b02f23abc0bf85e920ea3f8436b865b257d0356051804b02f20a6413b817f01aa11147dd83b91fc9035606a906282ff02540bc869f04f105e604a9413001505662ca817b2f6220cc42b8937043a3f5a085cfe320722084830404b812a002c051859b02b2042c0258e5b1c5e5d8436b865b1d5e17a495f404b811a1a7c00580490b36028c10e8fe5088a061475785e700963f5c13e86628217176c0bc8259120a3914085817e82f3176c024821d04b224140258fd682b3028c00580950b360064046815902f2389c987873b220905e600c80a3001602542cd8159028608747ee81791f41012e14b814b28d2012c54c4179a48a1efa0acd385099205640bc817fa7e639620bcc48902f61c94bd84159a70a132496d93f30335052e0a183f50bb251a441588291376215c4b240958016023404a8079029602b445c82c68297028c0058095232a08ec1fa82970b362d9204ac0a302b203a2006c35b1295002e0518489001a025400593ed024a056c0ae903d20ee05cc286859b0f0d002e006809508da028c14b86d30296002c50093ed02ba3f84add90368017052c04a8079001a028c0698fb700164fb483a815b267640dc0bf905e8297028c14b80190d3e0234159894d02e6143427d4095801a028c0a58299012a41dc0b992d71062441c4238a4b052e544c83e8fe70cb6099c0079668812b0a6414b84890da624a45e7809502a6170c11a834b0bd218447f287050c8d054e47d8903108a37c443f9363260e01fa0a5c0a3001a00642cd814b02a6397436981792ec23abc2f4829482f31b4c14b84890d3e023412c82b31c5e108c2e187050c8e27bc63485e92c9e169c2848e5882a7028c10e812f1fcd052e051814b02a639747de96352101054e0978e270016396a0a5c0a3001a))) (q (ReplayFast.packedGroup 6 0x96431d82870dc903de02080f7032104c606e801300b204c2019c03307f5051e15d823b00662dfc1fa8a64826302b42cd812d14d60fec08fc57708750376009808d02e6064c2da811f1511004e0098e8f0129004e046800b012a004c06e82bb0b4630ac8dd93c904762dfc74540dd8026002c04a805906164d5406e843309a222342c5808d086646ec266819106620f9c1ee83e30262479427884fd028e5334a6587f7279207dc11d41478faa203c4bb8b050a8e526a098c51908ca116433481a281bb01644468007021202342d191bb0faa064458c83e707ba0f8c5658af715d60a441fa909c81b706441f383dd0241004e29280130b2a07fa009c00b000e004c046817303262a2440187fd10121fc45478a9115062a4c39b83f507e24ed204ac0dd01b6025444d93f52ebd037606e80db012a002c7938e05038e13041238f210b361bcc2d387d5182e3c7424b9355183e3c940b786dd010613e409840dd812a002c7938e051e46121c50f40db812a074a051c1e328d1025604a80db15ce41da04ac0a3012a33f406d80a3012a002c57380dc82632bfc24a8b0281bb395c01c843d1056208c4dd882f01ba417c6018fe081bb1f542d386f326aa125c83a879f08b21b740b7921723de0a3c3cb918d012d028e06d8103014602b204ac0db01ba41dc04a907c825f48bc803411f8b2a166c10540dd81b6047c08184c101ba226c9fa812f149a12dc647412f82061a3c09780a320e504be08180950262417a06ec08d03fe02b40bd80dc823f036c005811f20e639642cd939908921a6a08fc095004a395a06dc0db023e04bc44d93f5298904be08f846901b604bc2d08324825f036c83e80251cb9047e10180db838e002c06d807508e2047c30b812f0402013c8818443048104be9aa8eaf03e6013c35a86bf27760a44568411f8016036c08f81ff0402165424382ae823f4d5409740db823e036a098c08d02f6132c5438199149d04be0ff81f32776121c0bd804f0522180c98283f5047208eca5a81a4823f0234081800701d204ec21e88231052437442b91bb0faa05bc0d683f5006255cc9048a5716b6427206dc1ff004a03a2055c2ab0c2d01ce75786b5092d002e003800b203e002c03980ab01b64fb40ae93f511360b3a06dc00b043502ae055800b8016036cbce808e8233419c22290828017036c0058117800e397a089c46902be24543d7828281df09bc17840db80e6036c747807301b611c407782cd24e24dd409281d304060694027824103b205cc05484f681df5c4c06dc0730016024c07440bd8dee4e14552849b209e127c268857508b2096cb7886c680e701cc10d8073000e02f4236901f0de6126a05ec0730157002c71d4073801601cc0568007017901ce005807304065e7472e407386ee002c03980ab01b503762da859b03a6130408184b7167606645e840ab8b3602ac0e984c101ba07f40f984b70b3606942f084370b9608ec13a8c4681bb12dc00381b30b364d54100804f0906195c08940db80160ddc03980e881ab4a149734073af3a001c6658e5f0dee547422d80730082006cbb089611d5e4e1402c904f0bf6223412d96ff02125bc44da864117b20f32039c0071cbe166c123948100e60354bb08e59270a05ec24391ff0992232c45b82f880e7520412380071cbe4d54729806123ae396200dc07300350356a4084c1048e035412885a70ff605b45d240d58bc2324c2d38c94817b41e4b898e568157549c02783af0475023e00381b28017023c80e808f0016001c05584692a3a4212055c08f001602ac83b80bd01a70f1c83240bd8dee4e1424f84c925b6169c83e40ab800e4212047c00b011e0ddc05580bd08d20684094837d00fe404c4118eaf1d264064a8986b50c2d02f6005808f06ee02ac0b9812900f2405c2cd83c70a1a01a41e5901301fe3c4402c9355008201bc80d823501b602f47d340ab8dee02ac37b80d304a2258406a837d20bd03560b981290b360f1c286851d0752214c81981b104de4ada069c6f702e604a403c808d01a6178406a80ef078e0f2c78e804101b903be7db8b3d20bd03760b981290b360f1c28680691f66418c1d480ff0b9640cc8d19387156a029c40c40d582e6016424f858b01aa03fc0818071111a3c8478282351e4a036e2e5868881ab05cc094808281a7006c12f807102ca00c452c40bda34602f49c3408f8016001c80f817301a63ca401283cb011e41fa069c007018e41e4152827906fa419a063c0070b360f1c034906701fe016444640bf88923f5479440bd814e12bc12b409388d25472047d19720f1020e8b2807e80e71bdc12890e72aae440402b805502221164b82401b8dee097cb69870f10c50066003901e8017080c0058007003206cc10d81d304a2040c09d807b009e20ac41188290cae206c86e885702e6047c5cf81ad0482099c1f7828f0c6d006600580070366086c0e981a5020604ec03d8827105236f442b979103fe05cc054881d079606b415e858b015a0fbc11d86f50f76416a005c203001601e400c821b04a2013c094807f1056208c40d90dd124a08ec2e3826f061a5aeca1b80ad003607842cd913900d203fc12b406982e61474429881c806f4454a34401980160ddc003808d0366086c0e781a50bc207cc99e85cb12d6208c4178019015a04a46a48e93040207fc37a826d0866) (q (ReplayFast.packedGroup 6 0x2d4453e4025927a119a00cc27d2d85004e020801f08d606e433093851d5e1e442fd8311061a1ee42f186928017002c01280090002001c00981670502512c0324013801600049bb847300ea00240468019011e512c15980130a320d5ca8940138012023c003808d032605cc53e801305221654804400b8002002404793f30012001c7948009000200940b2808f02e602340c981250206002c9c28eaf2a860acc028971f04ba1cb4507860080cb072457381a8804b002401293ed011d01465a88b2a804b0004004808f004a1304123800700d23ca2012c6ff08d61edc2d68553004a4c5a018c9a709d626ba017d3850c823aba012c5530aa21d6425284c28017001c046810320fe2174944400984320006000800900160aec01283f5011a0acc5a882d8804b001c81f40138b5a2a22000c013006200740008031004a0024003804123aa01442cd8007001200940098001006201048ea8051005e031c0038e6902e6087c54485a71d01014673d837d212d00be0008031008247540048025000e00bc005816f00ca031c02091d5000e3a14734850d090601448a88e3680cb39ec2b79096805f04b40948e7a8003000401880130212019406b802f02e62a1427881730b4e2a22017c013006200040848025070a002400582bb000e0234281819107d60f8c017859b20f101960128009000e01940b9849114b204b473d4065804a0e14009800900160aec003808d0a0606441f583e3005e166c73d812914be29dc4538a62805f169c0174001800e0024012806502e603fc0058095024a03540d7885100020a447fa82652a324022000c851105e214c6f880970122121c00090b115363a0204ac009004a05cc04681930016296415d808d056629f40cf814304c901ee03d800720fe087c833407b800e41e2018c009000e3ca40038009004a040c03d8025001202340188007098200cc0b98a84810b1b74914407b898200cc52640698066299a032c5950b3642c2019c4b720f10096009802502c24fb2012c0130012023401291970326001c0af84911cbd00960048007210a002400380331e52002c0098009000e040c012806500f600e44118827105e36f40b980bf1232547c04b8451095e0b0495140658012045a012c00700120194012907e80cb001c093810302ea3a02019c009000e3ca4004800b0206049c019807b1052215c0b981ac8067049c0818173035a214c4288847105e48241504013800e06cc004c009091a004a004c0d300d2002c0048033207a036c00480950067002c15d8009051a00cc032903920e6166c0b4808480cb16540bd80650146037481b40659cae1df4722403380ca002c15d8009051a004c046819301c200cc72c40e18b2a05ec2d68bcc80cb002c004938526aa0194070903920e6166c0a28e590d562d5a070c4c90b2a05ec070877d25b63912070d0371cae03760a0807f22c624da034c06901a74844009406980d2034c004903d0016036e0329077028a036c73380a32131036e10f812f1cfd034e0048095a07a002c03290770b362f9483e406980264844004800b00d20254069946903c63f8a069ce350efa38b204ac0090026002c0e3874680d30254024800900160a44034859b01a640e425486dd01b6042c72c40db80b24d540a58e7c81a70a440bd84870a12025c89f8830810b0fd43ce814516e62df44008b7680d3002c0328e5716b6121c839400980120254009801d88da3792004c01d0016002403480d3028601fc415881b10460f1c5cf92d51fb901a6004801d0016023472e8e53261e143424191511c5d002600e80090286166c286806909f24e1a004c013003a002c0048cc91cba05cc9aa859b010a396c2d386dd0de62f52042d355270a166c04689b3010a0f9c2bb8e5b1c5e1b7414886f318d1002600e93850992166c0b9850d1cb2121ca2c856d00122364423970c803b036c83b8013012a002c15d801d1cba41940948a0881b701940058e57057602349bf882b1046206c5cf8fe114864b4a042ceaf0ed20aa2032c1c7002500ce1be9060803b0104757938500b24d543b485fd0bf643e40af830d0f22544c04581128027025400e803302b608ec009800b040602b42cd89e31be61a52019c033003a004c0b4806502e60eb453d406581ba1f54019800b02e62a4c009801d02d2156404a80b7000e2a0c1f887cf125e220c53d83b707622a441818a7e8067037404a800b011a00cc0a7806507ba03da032c6ed0faa204c07b833907ce036a019c31301ba01640058013015a166c00e8169070a001c3ea803307ce0f8c08f802e8067025404680f6805f2c6457588a71595007600981470066025400980dd026204840a383130082021422c845700ea002cafe8041057602343ea86ed02221d0400e8589005e4af419c80f5233a00d4070806502e62a3453c82c31505051e04a80410242021422c808d028e1bb431780f6828f04c418941218026051c1fd812d0252085200ec6ed2cba1f540208cbb003a564c2c4834308c22dea00ec04101ea054c8ce80e101ce00748bd812082a7010408495ed24c656aa090c0f5239a1cc43538ec502410446088877504c20c24208836c828f002c00981310626037404a808d028e053c3ea86ed01ee0ce41f3968f01b7036c31d86c8829f025400582bb011a15dc2bc86ed01ee0ce41f380db0d92) (ReplayFast.packedGroup 6 0x59fc6ec8ddb05aa3f2c01f8e79267a20ac40d876c81571b3405580bd093e084205ec0010d9a1a7c9a080328157000434f80ab1d9e0aec05e847324e2014c8d491f303764b34087852e817b1b3490782108157162c15d869f014602ac73c81ab1bb2376c10891a92c1605bc6128f951e7228340818082815702ac058c0010d3e00ca055c6cd2821028e0008ece8133010c16a4089833a00aa003c089000d025e186823a812b11bc0af83d90f821552049d333101d02462cd83ae80cb166cae540278076172c01380808067079c04e80ad04360134019811b0b3603f40e995cb1196235486e8ebf23924dfc031c16f234e03a2019c11b00ca07440198203009e06cc0e7804100a601dc096806301d257f48f981a5259a52ac04f8d2110de05bc158884b280a0cac05386a680c7018c186807b80fe01cc4154065843601940198d5501d10196032811b0a1a166c9cc81d280cb00cc08d919501d206cc0a18063061a21a40f9804f0dae0a4ca34842f10460fbc3dc826906de3182031c14300c900ce10d823b00c6046c101804f006606ca031c21b00c608ec08d859b07ea01ec0488473243200fc0879271045a16d426080fd1911024611d83f5028a05b40e184b7020613045948573174102360ff95c3009d01ee11d811b07ea166c031804101d211cc90c810f24e216d41168af680c7086c11d81b300c6013a039c2930da622144dd881b21e60b2487f85c3161901960d29235009d018e14994b900065a6a019c6d31bae56f4b10402d808202f2009c01f0405004611d879d009e090414f84e080130fd43ce839a800f01949fa4001802201cc00980090002001c01680331f7e4cf4411971b063641fa019c073000200cca4b807a806700b429284c10012001c04680631e5200cc049406380c601ca008c001002601cc0048007011a02c4a09811902920042016c009000e00b483c40138012001c00980912109024e1598b51158d02460048007000206cc1b2803f00ca41e45119067207e120c1bd402d80024874039401380e600b403d8a4b0012001c00990670122407c004800718063fa2048c709000e002408c40138002004c38588dd14960024003907900021304794803323f641fc382908302923efc2f084f4811f0434aab402d805a127c039402d80120004003802c80f7002408b4073800e00240d9402d8b6606ca004c219005a0024039846d013101ce016820280cb00fc9f691d5038a47a2016c009005a11b49028000805b00040e08001001201341bb806500f600b402283150de20a8a016c04d005a08ec1bb815700e602b43ce823f011e1e3c0e9408f809a0ddc0c5803f12b901ce056823b0f3a069402781d303e601cc262407b837a000203ac4b70a6501ce2e581a480cb0194000804d001200b411d80ad03fe013c24384e080cb00241b280008013002437996a70001018eb5a800080ab41f41ef907680a302dc25b81ec80274874000400d821a01240a88107061a288465d80e317d6008c39187550246100caef95168013000402680e90002002410181cf021a010415d8377009e00340f9834904be1bc41008f9b0ad2120c0118825225e0ba400989ad0515004e0e682d104761384056400d8c120c52004c00903e6000437882bb06ee058a004c00103a600240d2804f0406172c304800103b232ac11d800d015a47ec17581fe801b000410185cb03b232ac11d8609107900260e782bb06ee010c82b8251054e42a2000c007000200247bd400b8dde17d421c86c3274a15ea004c00b24220022005c00900160004046800d1c2a3dcc0098f77002a3d447a28f6f00a21e84917803b029a3cf41718f5e8027000470a800b1ee600347a88f4500aa004c7b78137245d004e004860905224fcc00580011ee63dd48fd8ef924863dcc092814d00263d7a02ac0011c2a00347a8800b1ee63d141488f7900a2195c36e930b1e7a010c02c806d046a019200ac6ef0bea271424d80630d610036004954300023de402a800100e6002415d8377001a006c9aa8f451e7a3be400a8f6e801b0154000807300121bdc2f08c8b12d638547bb96ff1eea47ec77c80412ec6003475740738002002c7b940558012000402a95431ef1015612880090086079400082bb06ee1bdc005866d1ee601cc3049101003643f487d95572df6116c260806900aa1a94b8380ef06ba05b43518b9316c22ea439e835480e700044b0976480d312dc77c4065826e4472005c00700023dec03280010016046c44d8f7680cb002c00080092ec600969f6815d27e9002e00380011ef6002c8728008801700240008065001211a40008025001601a42d08f5100a23d14757849700e60a4435d80aa80d3002c01280011ea23de47ba8487077901961529355001601467a88f451ef2300c7b7402581260022005c0011c29002608d80018016000400493f3011d002e032802508c6002c004804100a200be2f3802e804b0094032c0090002504c0474051800e05cc833907f25ce52f430740258002002404786ff001200040129341011d00960008009011e05cc0468193004a1c0c028402580120004005808d032600940328173008201a403d93851d5e179c1598641138e06844b589b70c42061a034c0090b5a023a032d543011d00960b9808d0326000403286850cf60092032c0090002504404740518566)))) (q (q (ReplayFast.packedGroup 6 0x20ac02780130cae07440e78003097612f47c380d300120694021805300ee046c40d80632cde00d439988f503ae119c96392d30a92151c1b78241051e00f43ca830d1dbe0facac3819480c722140e881cf097612f47c380d3013a086c009805300ee029c06880cf015e4dfc41190dd2cd207fc30b8c2b055a38e4af481f3010a037a01ed66f006a1ccc0eb8963060d002600184af0236018c0e9803d001203a409d8081104e36f49f5400980c6074c004804f00ca004c06991f3051e5764437884b01dd019607a803280c7002400184af0236018c747804f015a01fc469806480ff465410181d901a6206c77092d280c7013c04b821b0012079400184af023603a409480dd003e0a1c031815f14b9018e5fb80ac8013034c004809d0435002603181d300fe002474780ac801308ec03f811b028a14940278241147207640ff80a9040600248e192c68153034c00f810e80ff046c11d80e9028200ec040882321ba20ac40d80d301523b7c147807e815303a411d816f026a013a031c11b000612bc081823b05fe04f401e80c1107e36f4414885501a60fd404080630359029610d8097813a034a04ac657112e1434bca407f870a013c12096988023004c0d9820300f60b2416286d7002207ca03dc01303660a4c02740118bb60fd406c823a800b0aec0d997b72c42025c03d400381a601dc04e8053009a0044002801f03a2080c08d81cf040a086c074809500fe20ac411881b0152074c0208121015a143452084b50962000c0b78171014a013c147826925a6075c0ed81dd11ca0dcc1a292ac8007034c002801f04060274026811b04360044074809500fe20ac4148857024202b42cd91130a1a14dc3cc8a41096212d405481d30082208c86e885f040a081c041811d036203fc0828101014e003c00183f101ca095c17e81a503d607c42e482368243034c002801101d2027410d804d0236025403f882910ae208c86e882b1036048411d887d009e07fc80881348243034c002809d009a046c10d801101d2025405481d3008201fc41190dd039e0744029815f2d0a30cc9e492ad0b16168c05281ff02de4a7491180828153007c101807f1052215c4138dbd104643744158885040a081c01c80a92596040c61881ff2a3e02b425c84b30b4646ec3ea816f1faa06b4b0984510a2e0fbc11d87bb10221b3437688ad0cea253c0f9400180022aca08fc00119d504660008ce8822f000475d411380023a92088c0011d41042e0008df482130004744410780023bba07ec00102f903ee0008ebc81ef000474d40eb80023b5a06ac0011da503160008e9c8143000467340958022034c074809d009a04a408d4005809e034c04e800504350236b4580c4800b028401980d3013a0134002889d011a046c09480dc811b034c04e804d023602840028033036607fc046817704763e1404a81d2800b034c04e804d00a601dc101811b03665edc9bf82930252587c4158827223a037411d8885103636f411a804321e6174c03d85c3000a075c186803501aa074a06ec1a5246a06ca050c0e90023004406e80d3013a013408d821b034a06cc0508bb11d1e04940b081d304760bfc1fa8399009d0286019801181ba034c04e804d003e469c0b7811b0406086c050823b050a0fd490c823308e2049400880ac81430374069801f034a080c02791f3051e5764437884b039e4b7c050805300ee00fc30c80eb03a603be07780ad01eb11c44ab40ef81a645fc8d340eb82b61d3206ec0d300a601dc01f86192262073c10180eb234e47cc07092df009e05bc14794b504f657f405680dd03a61b2c0eb91c91e8e4b4a075c0d3013a086c026811b007e170c07581b301de08ec0198e8f0fb60232019c001006503be00094b5006503ae069809d043644c410181cf00a601dc01f8619234e47cc050804f02de0a3c32b80e1296a09ecafe80ad03a647244268885103643c4aa592d30a5607cc0eb94a1254d0386069809d2262080c027865723e60a3c8d3816f009a046c11d80e1015a3a3c095824109de074a070c0d3013a086c026811b04760fd48988203234e05bc0a2801081bb57a40fd966b041d036ead092ca81ab040c95740d38002079a065c08108fe132c2c68509104620a445b951b22260c742b586530caa458429b83d710864d2a063c0011d2902fe0008ed0817b000476540b580023b52058cd7500bd02ae0008eb080bf017c04cd01700020274767405f80be028c029809900861a7c5ac806c8133028c04c907500a619b415d869f23e63484158822f1d5e17843d685eb16c62c6a04cc6d30cda0aec34f80b116b2478414387051571017e05e80ab2166017c7e584532005017e02f80ab0422376c6ec80988157000434f803300be014c05582bb0d3e47cc5ac8d21259a0ac41178eaf016a02fc55b90750bd61eb205fc46b01561a1c34f82bb017e47cc0298d21056208bc1958b5908d61bfc58f8aa30d262c741d986112f362b8a05fd1f300a63484158822f16b21a0433f8b1f15462c743089074816b47cc1148333067e014c690846b235201dc0218123006a02fc13e80b508ce1a0407540b5824612ac07580b501f63e6cb3b40bf80862ae410681fb0cf6032c51a846680bf00040558eed0002017c37f80be817b000405580bd00be3bb437d80bf80020aec34f8eab0566582205ec0b12826) (q (ReplayFast.packedGroup 6 0x31c9c28041000a042c28680370f2e1a4c34c820904fa05a43c8401980020014085814303721984069860908d6001c088803b267a20a488991ed0a1a47dc29a8797095e1a4c2f1871b0eb650c426a4015802a017c06980bd0032005434f86090002001c0198041005e550c9c280591d5e00a401880070082000400286010e5a307412e84d500de095caff4019800e237405e401581a614940584001802a035401c80010145005600a8001009a028a00ac6090002001c0698445014602d405e8469002a547413c4015833a111405e80d3004a042c9bf80d3088a02f49c284c9033a0094085882b002a006405f4015910a02ac36e80d308d2001c00a862916ba03ec0af96268033208c45b80d30b2a5a0c0e380ea802b43c40894001816a000408580d3000e0114a4b80c701f60244089400d8692001a000c0d3001a5ad405a8001018e003405a81130cae034c4b080bd04a2001c2228c9b01aa5bac07d82bf2b9202fa000c0c7022200ec0a180811056217c44288230232003403c800701a6000405e8425002a006c075963300a202fa00ac00d022200ec0a180811056221442f8001017a034c050811f01aa006401380cb091a02fa000c0d3000e010408881190e563abc9c2904f0bc2000400c823512d607bc01681d70c81003600a80b5001a012c027811f0142044405e8137084a00ec3df874b0195012e00388dd018d003600a80c70a4a012c00680068097005405a804f016603ea00ac0d328d220ac4118885108a206c05580b50226195c025860900a202fca8d80bd002a03aca558485063d012e05a865728d220a488988571046437441588850b36001c06a86dd2a9619d478180010b8a1e6407d8049061a01cc02584af2b95012e06980eb0de6001c18680490142047c2cd93231896139c05f89310b4e1f543e48ca8808b001c00e80d2800f011400380a2808b034c02296ff0212034c37980450b4e1c2c01e8559000e12dc260804f0b36040c59d804b16a2318a028c06101a5011600380a3000e0144084806301d602fc2c68509008a015a031c0bf021247ec08580631e66034a031c109000e0144063813f23fe232c86e92ca80af4e240854007800e013604280c68073283c0694007800e015c08480b5017e001401c40078212015c05f804d01aa001c01cc0390215001e0698007113603aa026c0630216067406980250099018e0848057017e00e609d803880af465c06940318062089c19b833f0666218a018c03100c5014604480a28063034c0188065044e015c195833d2e3e00f403f806d093e010c042808d04ba136438d872d093223242f1877708d601ec0008109096e014427e8c9e811b034c9c286f30bfe01ec38c877709ca022625b8108810b4874069407f81a616ccb8f403180ae034c01888cd243a1302018c06300625c7a031c22700e100c603180d3044e015c807810b00ca08ac19b833d0082064403794cb01ae033422d807f00624e1489e9513293e1f941414031a33a00c40949763018901fe19e80f700f617f4094919d0061018e113806300ae403c0858065045e08ac29284c1008204dc03794cb01ae03344cd8031135e2684ab386311192061c08b406581a60194b0580c680cb089c0ce806480f7017c0834065866e0ccc19f833d122603c2031c33706560ccc19f833d080a01c2027c0c7007a02fa022c005000e02d201bc143006e14da019c52527e600ca01ec045063600f2022c04f145a02ac516803d00c6237405e8045292e042c09b84451bc20354377808f01d6044491a811280c728b405a8a2d0212011401e8525145a1304031960b01a9018e02284b70c12013c01e8a2d091a0acc0758b51000e111461780bd02920a1a027d6b50079013622280bc808b28b40519197007b28b4069403982ee036a008c46b002100ae2368de5008a5e74bcb401f812e013200cc0eb0002493406a4013a59a026c29740118dfe126a002c011000a03aa008c1b9000a483c00f80fc800b001437f920f000b1a7c00280790112000a003c0130022017c06993ed0d3e001c0ad979d017a03ec05584250902591a009c0d308da3bd4008805f01a64fb4092869f000e194405e80bf02124db4b3988ca8023034c9f6869f000e01e4292815d0056465c05e80bf02121204170400f89a6136438d832d0eed00260ce8002800b14940194003802600cc00481a5000603a400981b3023652d423888f90436001413f82032f6e013cb0f823a800b000c07484712431000e0098009034a000c08d800f03a600e4069809d0436010c02981b300ee013c32d829326fe20ac4dd881b04ce075c01a80cd019e04a40028203002208d400c403984760504069809d043606cc027824125264d5a007c11b01a6027410d8009034a010c00981b3000612bc09d8039007a19b403d800f04760fd42ea80810dae20ac41381f3103636f42ed8259009e196c0618266801f19b4257827d009e034c04e821b00f600e409d80430cb6020441588271376206c6de801104ce08d400781d7011900f601c811b0276034c04e821b0012069402180130366000c2578203087a20ac413881b1b7a013c03990ff05fa5732009c003095e00240d2801303a6046c01e80e9087a209c6de851e807b0384a5a84c0802700240d2801301d257f407040138006046c00980ad0a1a2912009c11b26fe) (ReplayFast.packedGroup 6 0xc0ce8033005e020c0298049000e0144022809b091a0082007c003033a00cc03d800f00960002007c011008e13040078033005e014c0038003033a008cb8f96f7162e006c0508aaf152a1bcc04282c31571008e02380230982003c00d83668047003c019802f00a6001c001819d0046011c001819d003629240d3831880475c7c013400f8006067403d8057008e010c019802f02ca091c04e800514b9000e0118079000600341f7800f002a011c019816b098200bc0db802900a616cc003803d00ea01c4012806306d2138c0ef8729076e26fc049400f808e000c0068033005e014c2d9802300f2001c01e83ef03aa043416b800f00f2296c03a8b16801f011c00680030066008c03c85b307de075408682d70982004c01e8235100a299c53586f30e0a13cc26e8a73005a003c53440238006003490080470006003401e8e571cb22fa42d9806b0056163401f80231cbd00fe032816f00d20a3c2848013090a194401f8967261100fe24288d911f615b41a584c90bd210e2015c047001a000c01f8e051ca6395c2d9803d1cb2142466583ef0066014c0869119005600bc02d81d5044602242c684cb11b204940a88c7323c6153c722403f808e00340018e530b6600f472c8e57016e016c260948126f100ae0198ad3005d000e0068011008e000c029828f006600bc0038f731a2e3de4028807d00863be479e90951056206caec8f448007000c70a846d007e01cc043400380263d7c001806700fe0534019802f02de3de40158f4480ff011c7b940038022000a025d413009501ee023800a80ef011c16b4075808e365c6c88ccb23f6342202ac04700aa397201dc001007500c60188229014101ce140800080df011c010807d048d01b60238c051cae04e4722406b9cba292c6ee406780023852023cd75008e000a027c041006d012e017803f21aa001404e402380465a9a00bc00700f90056020810d0095001e045800708d212742d68007802e001c69c83270066019c017803f008200549d98afd009e55b42768a4c809f00cc0178007011606ec24f401780d600cc0208066800f34e404582f5000e013c65d80e3002e06fc017404f9a7201ac0278a6680d7363425b8d06809f00cc033803f05ad001e193833505f60bd469c804f022a01ac683806d000e04fc6c6406d95ba02e4526406b864e0cd417d82f51a72013c08a80bb1a0d013e02080e6805b00b4050822f1d5d011e90e800c80030004006402b86e21e74027854309c1000690787051bfa4804000802b001601b2000d187008e48040198053005e020c90880010142026c035800a80db11b4019803f005e020c0438005032901ae114804d006d001619680f301da025c01b81f50009017601e805d00d6002c020803300ce332c03e406b807a465c02ec0090449015e02182590089014e019802c80a3011458b804a809f04e404a40278eca009a015c02b0019012e019806a808b00cc036401d803a003201ccaa51b0100de019806e804701a435d8eae803f008c057809c80270294009809908d200e48808045006e007a01cc04b002602c40524037802602640528469011e01da009c05f0026437401b803d00ae05bc28691ad009e014c1bb807c806f004c45b80510b1a00e401b831d00b305bc02f403980f600e402c805d00a100e603a8057002643740529497009e41048e4816f00e605540468371007101d6028807500b2014c0528377007e01fa03ac013116e017c0b79615006e01ec02ed1fb009d007e22280368027149402980a506ee004c028807d0015004e00980591196014c1bb87e700fa013a009c8cb014a004c02e801f00a201d4046801d009e04cc9b64075803e0144052940300ea015ca4b804e803f02942368525007a002c02b8de50b36278c0464013814a1bfc90780a4801b007c0014001801a004c00040a1801a282c000409fab0a000202dc05b00010016002800d07f902762978000813700346dd4097800a1b2a048c0050cf1023e6a78000811b00348064089ab460002042c00d250d020e690800080ff0b54000407d984a000203dcc55000101de006965b000101ce89d800080d34d340004067800a1862032c9230001018e48b800080bf46a4000405d801a407202cc00d1c75015e0068f5080a700346ad4051801a4062027c00d1e21013600280c88097003480f4045801a406a01dc00d051100e60068fce806f00348094035801a098a019c053000100c60028034805f027c000402da24a0002014c1830001009e1b587f2804b000402e8223224900861a0833b0329006e006828680330cb494f4015807a0592005c001001600fc63f400b807a05941238a2f0002002c01e91a902de3dcca238ef88017002c00091a902de050c2cd850d27de13e4041400b8016003604e80008017405c0008f21020600f403c8165121e31fc02f818d148e019c83c97270de62012003c0691ee5001603b800181a60004a0980d5088a005406a80bd0002001433080d30016271401082ee800b02f400388dd0032005406a800101a64d0c2c580a3018e003402c8001000e02ac02080050216050c0758b510226052c91a80fb00fa044200cc0d3056a000200ac01501d6034c0e3801501d6028c05e80d3000206e4330846b000e23749c28eaf092e031c2fd858b0032169c069800108d6125c2c5800711ba))) (q (q (ReplayFast.packedGroup 4 0x104005400f801a014c02f80090052007c8b3400d8002003472c400180220002006c01100b20a6472e8509001a394c212847f159a22d446c400d80be014c015801119964e1475780f927f613540148027003a1c6c3968043001a179400b800f04c21dd4b4e40178022014c72e80131cb64d846498c128023005c00d8010805f010c014402d851e014a015c0330105000e88d8002800b00140374029800a0142013c00500f9003602394808017011c005800c804b582c006402380c2003200fd4bf001900760028b8280371bfc006401788d60032008c49b0019000e00182c4801f1c1400640098b4e0032003c5b300190016003800c8007000c0048011000a003c019804100a6000c0ce80170de6000401d801b003e00c200dc047033a017464088a0802f011c003800f000a0fbc613807c800b008c00780050e0a005ca0987692dcd0016019802f0106003c02080530046000c0ce801d000a009401b801b00990096019802f0106014c012809b004e00d200ec309003a013c0128034803b00cc017808300a6024400dd73b045212340504005808e0014019802f0106003c0208023003a000c0ce83ef17d65cec9f9801b2a5d001600783110f6a1c5c019802f0082008c00e8003033a0fbc04f83bb003600149f9809c804f123400c4023801e) (ReplayFast.packedGroup 2 0x3c12005c02d001a004c3df882b1376206caec8fe5005a1b74550400980be00ac00780090032160cb9d803500e1002600480270015002602f800f0ed60cbc19f8767006a005c0108009003e160200bc001007a446403a400f802e003c2228038802f014c02f80431b3e00a2007c05f005e014a006c00d001e)) (q (ReplayFast.packedGroup 1 0x1400980030101001e0008009000e002c092806d00ee105c509400b8012002c0088001007a005402a400b80b200340078009007a002c7dc8f85002a) (ReplayFast.packedGroup 0 0x15805f005a00040068007004a008cb9d8071046a015c01080272e9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41164 : (runProg 6 (evenMask 217) (s41164,get4 s41164 0) p41164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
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
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h13 h22 h34 h36 h38 h44 h68 h72 h77 h85 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s41164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3306 128),(R Z7618 u85 85),(R u1 Z3 1)⟩,⟨Z921,Z4478,Z921,Z921⟩,⟨Z1634,Z5355,Z1634,Z1634⟩,⟨Z2642,Z6905,Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3563,(R (R Z7763 u34 34) u98 98),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1141,(R (R Z4772 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1970 37),Z5675,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2786,Z7029,Z2786,Z2786⟩⟩,⟨⟨(R u44 Z572 44),Z3824,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1329,(R (R Z4870 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u44 Z2242 44),(R Z6182 u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u128 Z2900 128),Z7198,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u13 Z739 13),(R (R Z4048 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R Z1498 u77 77) u85 85),Z5106,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R Z2429 u103 103),(R (R Z6536 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u57 Z3118 57),Z7456,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3341,Z7661,(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z4610,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z5409,Z1653,Z1653⟩,⟨(R u36 Z2659 36),Z6943,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3602,Z7804,(R (R Z349 u72 72) u103 103)⟩,⟨Z1180,(R (R Z4794 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2086,Z5819,Z2086,Z2086⟩,⟨Z2808,(R (R Z7085 u34 34) u98 98),Z2808,Z2808⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z3873,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u27 Z1364 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z6334,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2936 121),(R (R Z7251 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z783,Z4134,Z783,Z783⟩,⟨Z1531,Z5139,Z1531,Z1531⟩,⟨Z2463,(R (R Z6558 u34 34) u98 98),Z2463,Z2463⟩,⟨(R Z3180 u64 64),(R (R (R Z7491 u34 34) u85 85) u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3418,Z7697,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1014 u4 4),Z4696,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5452 u22 22),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2691,Z6977,Z2691,Z2691⟩⟩,⟨⟨Z482,Z3692,Z482,Z482⟩,⟨Z1210,(R (R Z4813 u8 8) u72 72),Z1210,Z1210⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6052 u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2850,Z7120,Z2850,Z2850⟩⟩,⟨⟨Z685,(R (R Z3984 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1392 91),Z5029,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,(R (R (R Z6409 u34 34) u85 85) u98 98),Z2368,Z2368⟩,⟨(R u57 Z2952 57),(R Z7411 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z813,Z4226,Z813,Z813⟩,⟨Z1551,Z5187,Z1551,Z1551⟩,⟨Z2537,Z6596,Z2537,Z2537⟩,⟨Z3204,Z7531,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,(R (R Z7736 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u68 Z1035 68),(R (R Z4755 u8 8) u72 72),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1901 101),Z5521,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),Z7001,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z507,Z3776,Z507,Z507⟩,⟨(R Z1248 u72 72),(R (R Z4832 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2226 44),(R Z6118 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2878,Z7143,Z2878,Z2878⟩⟩,⟨⟨Z717,(R (R Z4018 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1425 91),Z5079,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2391,Z6470,Z2391,Z2391⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7435,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4348 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R Z5320 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),Z6667,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3263,(R (R (R Z7591 u34 34) u85 85) u98 98),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3310 128),(R Z7625 u85 85),(R u1 Z9 1)⟩,⟨Z927,Z4512,Z927,Z927⟩,⟨(R u128 Z1641 128),Z5362,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2647,Z6911,Z2647,Z2647⟩⟩,⟨⟨(R Z297 u72 72),Z3570,Z7771,(R Z297 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z4777 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1974 37),Z5718,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2794,(R (R Z7043 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u68 Z593 68),Z3833,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1345,(R (R Z4876 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u37 Z2278 37),(R (R Z6196 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2904,(R Z7215 u85 85),Z2904,Z2904⟩⟩,⟨⟨Z759,Z4088,Z759,Z759⟩,⟨Z1503,Z5112,Z1503,Z1503⟩,⟨(R Z2434 u103 103),(R (R Z6540 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3137 121),Z7462,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7674,(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z4632,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5417,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2663 36),Z6951,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3615,Z7809,(R u13 (R u1 Z411 1) 13)⟩,⟨Z1184,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2106 121),Z5849,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2815,(R Z7099 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u13 Z673 13),Z3879,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u91 Z1379 91),Z4912,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2339,(R (R Z6361 u34 34) u98 98),Z2339,Z2339⟩,⟨(R u121 Z2940 121),(R (R Z7255 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z793,Z4162,Z793,Z793⟩,⟨Z1537,Z5162,Z1537,Z1537⟩,⟨Z2470,Z6569,Z2470,Z2470⟩,⟨(R u128 Z3187 128),Z7503,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,Z7702,(R u65 Z69 65)⟩,⟨(R u68 Z1021 68),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1879 37),(R Z5478 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2697 u100 100),Z6984,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z486,Z3727,Z486,Z486⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4818 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2170,(R (R Z6062 u34 34) u98 98),Z2170,Z2170⟩,⟨(R Z2857 u103 103),Z7126,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z689,(R (R (R Z3992 u8 8) u22 22) u72 72),Z689,Z689⟩,⟨(R u27 Z1396 27),(R Z5058 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2373,(R Z6414 u85 85),Z2373,Z2373⟩,⟨(R u57 Z2956 57),(R Z7415 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z822,Z4239,Z822,Z822⟩,⟨(R u27 Z1558 27),(R Z5208 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2548,Z6612,Z2548,Z2548⟩,⟨(R Z3232 u64 64),Z7552,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3517,(R (R Z7742 u34 34) u98 98),(R (R u68 Z188 68) u72 72)⟩,⟨(R (R Z1066 u5 5) u22 22),(R (R Z4760 u8 8) u72 72),(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u101 Z1933 101),Z5568,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2740 101),Z7007,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z511,Z3787,Z511,Z511⟩,⟨(R Z1253 u72 72),(R (R Z4840 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2230 44),(R (R Z6130 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2888,Z7150,Z2888,Z2888⟩⟩,⟨⟨(R Z721 u77 77),(R (R Z4024 u8 8) u72 72),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u91 Z1429 91),Z5084,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2402,(R (R Z6496 u34 34) u98 98),Z2402,Z2402⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7440,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z899,Z4387,Z899,Z899⟩,⟨(R u91 Z1597 91),Z5327,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z6701,Z2594,Z2594⟩,⟨(R u128 Z3294 128),(R (R (R Z7595 u34 34) u85 85) u98 98),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3314 128),Z7638,(R u1 Z16 1)⟩,⟨Z932,Z4540,Z932,Z932⟩,⟨(R u128 Z1645 128),Z5372,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2651,Z6934,Z2651,Z2651⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3577,Z7782,(R (R Z321 u5 5) u8 8)⟩,⟨Z1151,(R (R Z4782 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u36 Z2028 36),Z5790,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2799,Z7070,Z2799,Z2799⟩⟩,⟨⟨(R u68 Z605 68),Z3854,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1352,(R (R Z4884 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u37 Z2290 37),(R (R Z6309 u34 34) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2923 57),(R (R Z7228 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z771 u77 77),Z4096,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨Z2439,(R (R Z6548 u34 34) u98 98),Z2439,Z2439⟩,⟨(R u121 Z3149 121),Z7474,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7683,(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4659,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,(R Z5427 u22 22),Z1765,Z1765⟩,⟨(R u36 Z2667 36),(R Z6962 u85 85),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3642,Z7835,(R u65 Z441 65)⟩,⟨(R Z1196 u85 85),(R (R (R Z4805 u8 8) u22 22) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2118 44),Z5863,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2830,(R (R Z7108 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u13 Z677 13),Z3883,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u91 Z1383 91),(R Z4957 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,Z6366,Z2348,Z2348⟩,⟨(R u121 Z2944 121),Z7263,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4180,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1543,Z5171,Z1543,Z1543⟩,⟨(R u128 Z2477 128),Z6578,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨(R u128 Z3195 128),Z7516,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3469,Z7708,(R u1 Z101 1)⟩,⟨(R u68 Z1027 68),(R (R Z4744 u8 8) u72 72),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1885 37),(R Z5491 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),Z6990,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z495,Z3746,Z495,Z495⟩,⟨Z1231,(R (R Z4822 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2214,Z6070,Z2214,Z2214⟩,⟨Z2862,(R (R Z7132 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨Z709,(R (R Z3998 u8 8) u72 72),Z709,Z709⟩,⟨(R u27 Z1401 27),Z5065,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2378,(R Z6432 u85 85),Z2378,Z2378⟩,⟨(R u121 Z2976 121),(R (R Z7424 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4271,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),Z5278,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u34 34),Z6619,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R u128 Z3239 128),(R Z7570 u85 85),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3524,(R (R Z7746 u34 34) u98 98),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨Z1133,(R (R Z4764 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1940 101),Z5604,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2764,Z7013,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z548 91),Z3813,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4846 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6136,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2892,Z7165,Z2892,Z2892⟩⟩,⟨⟨(R u13 Z725 13),(R (R Z4034 u8 8) u72 72),(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R u13 Z1455 13),(R Z5090 u22 22),(R u13 Z1455 13),(R u13 Z1455 13)⟩,⟨Z2407,Z6504,Z2407,Z2407⟩,⟨(R u128 Z3089 128),(R (R Z7445 u34 34) u98 98),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z908 u22 22),Z4410,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1614,Z5340,Z1614,Z1614⟩,⟨Z2621,Z6889,Z2621,Z2621⟩,⟨(R u128 Z3298 128),(R Z7601 u85 85),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R Z7647 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z936,Z4594,Z936,Z936⟩,⟨Z1649,Z5403,Z1649,Z1649⟩,⟨(R u36 Z2655 36),Z6938,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z326 u5 5),Z3593,Z7788,(R Z326 u5 5)⟩,⟨Z1160,(R (R Z4787 u8 8) u72 72),Z1160,Z1160⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z5799,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2803,Z7074,Z2803,Z2803⟩⟩,⟨⟨(R u13 Z628 13),Z3861,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1356,(R (R Z4888 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u101 Z2304 101),Z6314,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2932 121),Z7239,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z775,Z4112,Z775,Z775⟩,⟨(R Z1521 u22 22),Z5129,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2446 44),(R (R Z6553 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3166,Z7479,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,(R (R Z7692 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z1002,Z4676,Z1002,Z1002⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5441 u22 22),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2680,Z6971,Z2680,Z2680⟩⟩,⟨⟨Z471,Z3668,Z7846,Z471⟩,⟨(R Z1200 u85 85),(R (R (R Z4809 u8 8) u22 22) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2133 44),Z6034,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2837,Z7113,Z2837,Z2837⟩⟩,⟨⟨(R u13 Z681 13),(R (R Z3978 u8 8) u72 72),(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u91 Z1388 91),Z5021,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z6382,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2948 57),Z7280,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z806,Z4202,Z806,Z806⟩,⟨Z1547,Z5177,Z1547,Z1547⟩,⟨(R u121 Z2516 121),Z6588,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3199 128),(R (R Z7526 u34 34) u98 98),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3475,Z7719,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1031 68),(R (R Z4751 u8 8) u72 72),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1892 101),(R Z5500 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2712 37),(R (R Z6996 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z499,Z3752,Z499,Z499⟩,⟨Z1238,(R (R Z4826 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2221 u108 108),Z6086,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2869,Z7137,Z2869,Z2869⟩⟩,⟨⟨Z713,(R (R Z4006 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1421 91),(R Z5073 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,(R (R Z6454 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u121 Z2980 121),Z7429,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4302,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1580 91),(R Z5313 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2578,Z6662,Z2578,Z2578⟩,⟨(R u128 Z3247 128),(R Z7579 u85 85),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨Z247,Z3546,(R (R Z7757 u34 34) u98 98),Z247⟩,⟨Z1137,(R (R Z4768 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1960 37),Z5648,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7024,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3818,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4855 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6150,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u128 Z2896 128),(R (R Z7192 u34 34) u98 98),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z729,(R (R Z4040 u8 8) u72 72),Z729,Z729⟩,⟨Z1477,(R Z5098 u22 22),Z1477,Z1477⟩,⟨Z2418,Z6526,Z2418,Z2418⟩,⟨Z3105,(R (R Z7450 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z913,Z4440,Z913,Z913⟩,⟨(R Z1629 u64 64),Z5350,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2630,Z6893,Z2630,Z2630⟩,⟨(R u128 Z3302 128),(R Z7607 u85 85),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3307 128),(R Z7620 u85 85),(R u1 Z5 1)⟩,⟨Z922,Z4480,Z922,Z922⟩,⟨Z1635,Z5356,Z1635,Z1635⟩,⟨Z2644,Z6906,Z2644,Z2644⟩⟩,⟨⟨(R Z294 u72 72),Z3564,(R (R Z7764 u34 34) u98 98),(R Z294 u72 72)⟩,⟨(R Z1142 u85 85),(R (R Z4773 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1971 37),Z5677,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2788,Z7031,Z2788,Z2788⟩⟩,⟨⟨(R u44 Z578 44),Z3825,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1330,(R (R Z4872 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6186,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2901,Z7200,Z2901,Z2901⟩⟩,⟨⟨Z755,Z4054,Z755,Z755⟩,⟨(R (R Z1499 u77 77) u85 85),Z5108,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R Z2430 u103 103),(R (R Z6537 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u57 Z3123 57),Z7457,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,Z7662,(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,Z5412,Z1659,Z1659⟩,⟨Z2660,Z6944,Z2660,Z2660⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3603,Z7805,(R (R Z350 u72 72) u103 103)⟩,⟨Z1181,(R (R Z4795 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z5820,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2810,Z7087,Z2810,Z2810⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z3874,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u27 Z1371 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2325 u77 77),Z6338,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2937 121),(R (R Z7252 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z784,Z4147,Z784,Z784⟩,⟨Z1534,Z5146,Z1534,Z1534⟩,⟨(R u128 Z2464 128),(R (R Z6560 u34 34) u98 98),(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R Z3181 u64 64),(R Z7492 u85 85),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3420,Z7699,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1015 u4 4),Z4700,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u36 Z1824 36),(R Z5460 u22 22),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2694 u100 100),Z6980,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z483,Z3694,Z483,Z483⟩,⟨Z1219,(R (R Z4814 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2167 u98 98) u108 108),Z6054,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2853 u103 103),Z7122,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z686,(R (R Z3986 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1393 91),Z5033,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2370,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2370,Z2370⟩,⟨(R u57 Z2953 57),(R Z7412 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z815,Z4227,Z815,Z815⟩,⟨Z1552,Z5190,Z1552,Z1552⟩,⟨Z2541,Z6605,Z2541,Z2541⟩,⟨Z3209,Z7533,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R (R Z7737 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z4756 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1902 101),Z5552,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),Z7003,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z508,Z3783,Z508,Z508⟩,⟨Z1249,(R (R Z4834 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u44 Z2227 44),Z6122,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2881 u64 64),Z7146,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z718 u77 77),(R (R Z4020 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1426 91),Z5081,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z6486,Z2392,Z2392⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7436,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4356 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),(R Z5321 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),Z6682,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u128 Z3291 128),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3311 128),(R Z7628 u85 85),(R u1 Z10 1)⟩,⟨Z929,Z4522,Z929,Z929⟩,⟨(R u128 Z1642 128),Z5366,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2648,Z6913,Z2648,Z2648⟩⟩,⟨⟨Z298,Z3572,Z7772,Z298⟩,⟨(R Z1146 u85 85),(R (R Z4778 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2011,Z5736,Z2011,Z2011⟩,⟨Z2796,Z7044,Z2796,Z2796⟩⟩,⟨⟨(R u68 Z596 68),Z3835,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1347,(R (R Z4879 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u37 Z2284 37),Z6210,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u128 Z2905 128),(R (R (R Z7217 u34 34) u85 85) u98 98),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z760,Z4090,Z760,Z760⟩,⟨Z1504,Z5113,Z1504,Z1504⟩,⟨Z2435,(R (R Z6545 u34 34) u98 98),Z2435,Z2435⟩,⟨(R u121 Z3138 121),Z7463,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z7675,(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4636,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5418 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u36 Z2664 36),Z6954,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3616,Z7810,(R u13 (R u1 Z417 1) 13)⟩,⟨Z1193,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1193,Z1193⟩,⟨(R u121 Z2109 121),Z5853,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2824,(R Z7101 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u13 Z674 13),Z3880,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u91 Z1380 91),Z4923,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,(R (R Z6362 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u121 Z2941 121),Z7257,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z796,Z4163,Z796,Z796⟩,⟨Z1539,Z5163,Z1539,Z1539⟩,⟨(R u128 Z2471 128),Z6570,(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨(R u128 Z3188 128),Z7504,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨Z88,Z3446,Z7703,Z88⟩,⟨Z1022,(R (R Z4737 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u37 Z1880 37),(R Z5481 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2698 u100 100),Z6986,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z488,Z3742,Z488,Z488⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4819 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 Z2175 44),(R (R Z6064 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2858 u103 103),(R (R Z7128 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z690,(R (R Z3994 u8 8) u72 72),Z690,Z690⟩,⟨(R u27 Z1398 27),Z5059,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,(R Z6418 u85 85),Z2374,Z2374⟩,⟨(R u121 Z2973 121),(R Z7417 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4242,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5214 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,Z6614,Z2554,Z2554⟩,⟨(R Z3233 u64 64),Z7554,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3519,(R (R Z7743 u34 34) u98 98),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R (R Z1067 u5 5) u22 22),(R (R Z4761 u8 8) u72 72),(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R u101 Z1934 101),Z5591,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2748 u85 85),Z7010,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z541 91),Z3789,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1254,(R (R Z4842 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6131 u34 34) u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2889,Z7159,Z2889,Z2889⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4026 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u91 Z1430 91),Z5085,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z6498,Z2403,Z2403⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7441,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z904 u22 22),Z4394,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1598 91),Z5328,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z6702,Z2600,Z2600⟩,⟨(R u128 Z3295 128),(R Z7597 u85 85),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3315 128),(R (R Z7643 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z933,Z4542,Z933,Z933⟩,⟨Z1646,Z5384,Z1646,Z1646⟩,⟨Z2652,Z6935,Z2652,Z2652⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3579,Z7783,(R (R Z322 u5 5) u8 8)⟩,⟨Z1152,(R (R Z4783 u8 8) u72 72),Z1152,Z1152⟩,⟨(R (R Z2035 u8 8) u38 38),Z5793,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2800,Z7071,Z2800,Z2800⟩⟩,⟨⟨(R u68 Z608 68),Z3858,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1353,(R (R Z4885 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u37 (R u13 Z2291 13) 37),(R (R Z6310 u34 34) u98 98),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R u57 Z2929 57),Z7230,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z772 u77 77),Z4104,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1512,Z5118,Z1512,Z1512⟩,⟨(R u44 Z2440 44),(R (R Z6549 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3150 121),Z7475,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R (R Z7688 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z985,Z4662,Z985,Z985⟩,⟨(R u36 Z1773 36),(R Z5431 u22 22),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2675,(R Z6963 u85 85),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z447 65),Z3661,Z7837,(R u65 Z447 65)⟩,⟨(R Z1197 u85 85),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2121 44),Z5907,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2831,Z7109,Z2831,Z2831⟩⟩,⟨⟨(R u13 Z678 13),Z3886,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u91 Z1384 91),(R Z4959 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),Z6370,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2945 121),Z7269,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4190,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1544,Z5174,Z1544,Z1544⟩,⟨(R u128 Z2481 128),Z6580,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 Z3196 128),(R (R Z7522 u34 34) u98 98),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3470,Z7709,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1028,(R (R Z4745 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5493 u22 22),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2706 37),(R (R Z6992 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z496,Z3747,Z496,Z496⟩,⟨Z1232,(R (R Z4823 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2217 u108 108),Z6078,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2863,(R (R Z7133 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z710,(R (R Z4000 u8 8) u72 72),Z710,Z710⟩,⟨(R u27 Z1402 27),Z5066,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2379,(R Z6434 u85 85),Z2379,Z2379⟩,⟨(R u121 Z2977 121),Z7425,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4278,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),Z5282,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,Z6620,Z2568,Z2568⟩,⟨(R u128 Z3240 128),(R Z7573 u85 85),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3525,(R (R Z7754 u34 34) u98 98),(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨Z1134,(R (R Z4765 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1941 101),Z5625,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7014,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3814,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4847 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z6138,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u128 Z2893 128),Z7168,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u13 Z726 13),(R (R Z4035 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u13 Z1461 13),(R Z5091 u22 22),(R u13 Z1461 13),(R u13 Z1461 13)⟩,⟨Z2409,Z6510,Z2409,Z2409⟩,⟨(R u128 Z3091 128),(R (R Z7447 u34 34) u98 98),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z909 u22 22),Z4424,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1618,Z5341,Z1618,Z1618⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,⟨(R u128 Z3299 128),(R Z7602 u85 85),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R (R Z7648 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4596,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1650 128),Z5404,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2656,Z6940,Z2656,Z2656⟩⟩,⟨⟨Z343,Z3596,Z7789,Z343⟩,⟨Z1162,(R (R Z4788 u8 8) u72 72),Z1162,Z1162⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),Z5802,(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,⟨Z2804,Z7076,Z2804,Z2804⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z3862,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1357,(R (R Z4889 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u101 Z2307 101),Z6318,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2933 121),Z7242,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z776 u77 77),Z4126,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1524 u22 22),Z5131,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2448 44),(R (R Z6554 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3175,Z7480,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R (R Z7693 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1011,Z4679,Z1011,Z1011⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5443 u22 22),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2682,(R (R Z6972 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z475,Z3670,Z7849,Z475⟩,⟨Z1201,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1201,Z1201⟩,⟨Z2150,Z6042,Z2150,Z2150⟩,⟨Z2839,Z7114,Z2839,Z2839⟩⟩,⟨⟨Z682,(R (R Z3980 u8 8) u72 72),Z682,Z682⟩,⟨(R u91 Z1389 91),Z5022,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),Z6386,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2949 57),Z7400,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z807,Z4206,Z807,Z807⟩,⟨Z1548,Z5179,Z1548,Z1548⟩,⟨(R u121 Z2525 121),Z6590,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u128 Z3200 128),(R (R Z7527 u34 34) u98 98),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,Z7725,(R u65 Z125 65)⟩,⟨(R u68 Z1032 68),(R (R Z4752 u8 8) u72 72),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1893 101),(R Z5505 u22 22),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2716 37),(R (R Z6997 u34 34) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z500,Z3754,Z500,Z500⟩,⟨Z1240,(R (R Z4827 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2222,Z6094,Z2222,Z2222⟩,⟨Z2871,Z7139,Z2871,Z2871⟩⟩,⟨⟨Z714,(R (R Z4008 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1422 91),Z5075,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2386,(R (R Z6456 u34 34) u98 98),Z2386,Z2386⟩,⟨(R u121 Z2981 121),Z7431,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4303,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1584 91),(R Z5314 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,Z6664,Z2580,Z2580⟩,⟨Z3251,(R Z7586 u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3548,(R (R Z7759 u34 34) u98 98),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1138,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1961 37),Z5656,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,Z7025,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z558 91),Z3820,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4857 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),Z6154,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2897,Z7193,Z2897,Z2897⟩⟩,⟨⟨Z733,(R (R Z4042 u8 8) u72 72),Z733,Z733⟩,⟨(R (R Z1494 u77 77) u85 85),(R Z5099 u22 22),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2420,(R (R Z6533 u34 34) u98 98),Z2420,Z2420⟩,⟨(R u57 Z3106 57),(R (R Z7451 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z914,Z4442,Z914,Z914⟩,⟨(R Z1630 u64 64),Z5351,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2632,Z6895,Z2632,Z2632⟩,⟨(R u128 Z3303 128),(R Z7608 u85 85),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3308 128),(R Z7621 u85 85),(R u1 Z6 1)⟩,⟨Z924,Z4486,Z924,Z924⟩,⟨(R u128 Z1636 128),Z5360,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2645,(R (R Z6907 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R Z295 u72 72),Z3566,(R (R Z7766 u34 34) u98 98),(R Z295 u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z4775 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1972 37),Z5691,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2791,Z7034,Z2791,Z2791⟩⟩,⟨⟨(R u44 Z584 44),Z3828,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1331,(R (R Z4873 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u44 Z2246 44),Z6190,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 Z2902 128),(R (R Z7205 u34 34) u98 98),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z757,Z4066,Z757,Z757⟩,⟨Z1500,Z5109,Z1500,Z1500⟩,⟨(R Z2432 u103 103),(R (R Z6538 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3132 121),Z7458,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3373,Z7665,(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4622,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5415,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2661 36),Z6948,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z352 u103 103),Z3613,Z7806,(R Z352 u103 103)⟩,⟨Z1182,(R (R Z4796 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2096 121),Z5839,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2811,(R (R (R Z7097 u34 34) u85 85) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z671,Z3875,Z671,Z671⟩,⟨(R u27 Z1377 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,(R Z6350 u85 85),Z2329,Z2329⟩,⟨(R u121 Z2938 121),(R (R Z7253 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,⟨Z1535,Z5158,Z1535,Z1535⟩,⟨Z2465,(R (R Z6562 u34 34) u98 98),Z2465,Z2465⟩,⟨(R Z3184 u64 64),(R Z7493 u85 85),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,Z7700,(R u65 Z66 65)⟩,⟨(R u68 Z1018 68),Z4712,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5474 u22 22),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2695,(R (R Z6982 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z484,Z3696,Z484,Z484⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4815 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2168 u98 98),Z6058,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2855 u103 103),Z7123,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z687,(R (R Z3988 u8 8) u72 72),Z687,Z687⟩,⟨Z1394,Z5039,Z1394,Z1394⟩,⟨Z2371,(R (R (R Z6411 u34 34) u85 85) u98 98),Z2371,Z2371⟩,⟨(R u57 Z2954 57),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z816,Z4230,Z816,Z816⟩,⟨Z1553,Z5199,Z1553,Z1553⟩,⟨Z2542,Z6607,Z2542,Z2542⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3510,(R (R Z7738 u34 34) u98 98),(R u68 Z175 68)⟩,⟨(R (R Z1063 u5 5) u22 22),(R (R Z4757 u8 8) u72 72),(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u101 Z1903 101),Z5553,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z7004,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z509,Z3784,Z509,Z509⟩,⟨(R Z1250 u72 72),(R (R Z4836 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6126,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2886,Z7147,Z2886,Z2886⟩⟩,⟨⟨(R Z719 u77 77),(R (R Z4022 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u91 Z1427 91),Z5082,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,Z6488,Z2398,Z2398⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7438,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z883,(R Z4364 u22 22),Z883,Z883⟩,⟨(R u91 Z1592 91),(R Z5322 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),Z6690,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R u128 Z3292 128),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3312 128),(R (R Z7633 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z930,Z4524,Z930,Z930⟩,⟨Z1643,Z5370,Z1643,Z1643⟩,⟨Z2649,Z6915,Z2649,Z2649⟩⟩,⟨⟨Z300,Z3574,Z7773,Z300⟩,⟨Z1147,(R (R Z4780 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u36 Z2016 36),Z5748,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2797,Z7045,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z602 68),Z3837,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1350,(R (R Z4882 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u37 (R u13 Z2285 13) 37),Z6226,(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,⟨Z2908,(R Z7218 u85 85),Z2908,Z2908⟩⟩,⟨⟨Z768,Z4092,Z768,Z768⟩,⟨Z1506,Z5114,Z1506,Z1506⟩,⟨(R u44 Z2436 44),(R (R Z6546 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3143 121),Z7465,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z7676,(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z4638,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5420 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2665,(R Z6960 u85 85),Z2665,Z2665⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3619,Z7815,(R u13 (R u1 Z424 1) 13)⟩,⟨Z1194,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1194,Z1194⟩,⟨Z2112,Z5854,Z2112,Z2112⟩,⟨Z2827,(R Z7103 u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u13 Z675 13),Z3881,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨(R u91 Z1381 91),Z4939,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,(R (R Z6363 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z2942 121),Z7260,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4168,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1540,Z5164,Z1540,Z1540⟩,⟨(R u128 Z2475 128),Z6571,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3192,(R (R Z7512 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3447,Z7706,(R u1 Z99 1)⟩,⟨(R u68 Z1025 68),(R (R Z4742 u8 8) u72 72),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1882 37),(R Z5487 u22 22),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2699 u100 100),Z6987,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z489,Z3743,Z489,Z489⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4820 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨Z2859,(R (R Z7129 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z691,(R (R Z3995 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1399 27),Z5061,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2376,(R Z6426 u85 85),Z2376,Z2376⟩,⟨(R u121 Z2974 121),(R Z7421 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4246,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1560 27),(R Z5215 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2559,Z6617,Z2559,Z2559⟩,⟨(R Z3234 u64 64),Z7559,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3521,(R (R Z7744 u34 34) u98 98),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R Z1068 u5 5),(R (R Z4762 u8 8) u72 72),(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u101 Z1935 101),Z5594,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2753,Z7011,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z544 91),Z3810,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4843 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6132 u34 34) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u128 Z2890 128),Z7160,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z723,(R (R Z4028 u8 8) u72 72),Z723,Z723⟩,⟨Z1446,Z5086,Z1446,Z1446⟩,⟨Z2404,Z6500,Z2404,Z2404⟩,⟨Z3052,Z7442,Z3052,Z3052⟩⟩,⟨⟨(R Z905 u22 22),Z4406,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1603,Z5329,Z1603,Z1603⟩,⟨Z2616,Z6703,Z2616,Z2616⟩,⟨(R u128 Z3296 128),(R Z7599 u85 85),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3316 128),(R (R Z7644 u34 34) u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z4548,Z934,Z934⟩,⟨(R u128 Z1647 128),Z5400,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u36 Z2653 36),(R (R Z6936 u34 34) u98 98),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3589,Z7784,(R (R Z323 u5 5) u8 8)⟩,⟨Z1157,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1157,Z1157⟩,⟨Z2051,Z5796,Z2051,Z2051⟩,⟨Z2801,(R (R Z7072 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨(R Z614 u108 108),Z3859,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1354,(R (R Z4886 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u37 (R u13 Z2294 13) 37),(R (R Z6311 u34 34) u98 98),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨(R u121 Z2930 121),Z7236,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4108,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1513,Z5125,Z1513,Z1513⟩,⟨(R u44 Z2442 44),(R (R Z6550 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3155,Z7476,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,(R (R Z7689 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z989,Z4664,Z989,Z989⟩,⟨Z1791,(R Z5432 u22 22),Z1791,Z1791⟩,⟨Z2677,(R Z6966 u85 85),Z2677,Z2677⟩⟩,⟨⟨(R Z455 u77 77),Z3663,Z7838,(R Z455 u77 77)⟩,⟨(R Z1198 u85 85),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2129 44),Z5919,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2833,Z7110,Z2833,Z2833⟩⟩,⟨⟨(R u13 Z679 13),(R (R Z3974 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u91 Z1385 91),(R Z4963 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),Z6372,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2946,Z7270,Z2946,Z2946⟩⟩,⟨⟨(R Z803 u8 8),(R Z4194 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,Z5175,Z1545,Z1545⟩,⟨(R Z2483 u108 108),Z6582,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u128 Z3197 128),(R (R Z7523 u34 34) u98 98),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3471,Z7710,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1029 68),(R (R Z4747 u8 8) u72 72),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1890 101),(R Z5494 u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2708 37),(R (R Z6993 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z497,Z3749,Z497,Z497⟩,⟨Z1234,(R (R Z4824 u8 8) u72 72),Z1234,Z1234⟩,⟨(R Z2219 u108 108),Z6081,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2865,(R (R Z7134 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨Z711,(R (R Z4002 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1403 27),Z5069,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2380,(R Z6438 u85 85),Z2380,Z2380⟩,⟨(R u121 Z2978 121),Z7426,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4286,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1571 27),Z5294,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2571,Z6656,Z2571,Z2571⟩,⟨(R u128 Z3245 128),(R Z7574 u85 85),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3539,(R (R Z7755 u34 34) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1135,(R (R Z4766 u8 8) u72 72),Z1135,Z1135⟩,⟨(R Z1957 u98 98),Z5634,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7022,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3816,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4848 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z6140,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u128 Z2894 128),Z7170,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u13 Z727 13),(R (R Z4036 u8 8) u72 72),(R u13 Z727 13),(R u13 Z727 13)⟩,⟨(R u13 Z1467 13),(R Z5093 u22 22),(R u13 Z1467 13),(R u13 Z1467 13)⟩,⟨Z2414,Z6512,Z2414,Z2414⟩,⟨(R u128 Z3096 128),(R (R Z7448 u34 34) u98 98),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z910,Z4428,Z910,Z910⟩,⟨Z1620,Z5345,Z1620,Z1620⟩,⟨Z2626,(R (R Z6891 u34 34) u98 98),Z2626,Z2626⟩,⟨(R u128 Z3300 128),(R Z7603 u85 85),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R (R Z7649 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4607,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1651 128),Z5405,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u36 Z2657 36),Z6941,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R Z347 u72 72),Z3598,Z7794,(R Z347 u72 72)⟩,⟨Z1164,(R (R Z4792 u8 8) u72 72),Z1164,Z1164⟩,⟨(R (R Z2061 u72 72) u103 103),Z5803,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2805,Z7078,Z2805,Z2805⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z3866,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1358,(R (R Z4890 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u101 Z2310 101),Z6320,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2934 121),(R (R Z7248 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z777,Z4127,Z777,Z777⟩,⟨(R Z1526 u22 22),Z5135,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2450,(R (R Z6555 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3178,Z7481,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,(R (R Z7694 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R Z1012 u4 4),Z4680,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5450 u22 22),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2686,Z6974,Z2686,Z2686⟩⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,⟨Z1206,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1206,Z1206⟩,⟨Z2162,Z6046,Z2162,Z2162⟩,⟨Z2841,(R (R Z7118 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z683,(R (R Z3982 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1390 91),Z5023,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2359,(R Z6402 u85 85),Z2359,Z2359⟩,⟨(R u57 Z2950 57),(R (R Z7401 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z809,Z4210,Z809,Z809⟩,⟨Z1549,Z5180,Z1549,Z1549⟩,⟨(R u121 Z2529 121),Z6592,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3201,(R (R Z7528 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R (R Z7733 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1033,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1898 101),(R Z5506 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2719 37),(R (R Z6998 u34 34) u98 98),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,⟨Z1242,(R (R Z4829 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u44 Z2224 44),Z6110,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2872,Z7140,Z2872,Z2872⟩⟩,⟨⟨Z715,(R (R Z4014 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1423 91),Z5076,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,Z6458,Z2388,Z2388⟩,⟨(R u121 Z2982 121),Z7432,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z849 1),Z4304,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1585 91),(R Z5315 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z6665,Z2585,Z2585⟩,⟨Z3252,(R (R (R Z7588 u34 34) u85 85) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3550,(R (R Z7760 u34 34) u98 98),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1139,(R (R Z4770 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1962 37),Z5659,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2781,Z7027,Z2781,Z2781⟩⟩,⟨⟨Z560,Z3822,Z560,Z560⟩,⟨Z1307,(R (R Z4868 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6158,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2898,Z7194,Z2898,Z2898⟩⟩,⟨⟨(R u13 Z737 13),(R (R Z4044 u8 8) u72 72),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R Z1495 u85 85),(R Z5100 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2421,(R (R Z6534 u34 34) u98 98),Z2421,Z2421⟩,⟨(R u57 Z3112 57),Z7453,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z918,Z4470,Z918,Z918⟩,⟨(R Z1631 u64 64),Z5352,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2639,Z6899,Z2639,Z2639⟩,⟨(R u128 Z3304 128),(R Z7609 u85 85),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3309 128),(R Z7624 u85 85),(R u1 Z7 1)⟩,⟨Z926,Z4506,Z926,Z926⟩,⟨Z1640,Z5361,Z1640,Z1640⟩,⟨Z2646,Z6909,Z2646,Z2646⟩⟩,⟨⟨(R Z296 u72 72),Z3568,Z7770,(R Z296 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z4776 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1973 37),Z5703,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2792,Z7038,Z2792,Z2792⟩⟩,⟨⟨Z592,Z3830,Z592,Z592⟩,⟨Z1344,(R (R Z4874 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2276,(R (R Z6194 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u128 Z2903 128),Z7207,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z758,Z4078,Z758,Z758⟩,⟨Z1501,Z5111,Z1501,Z1501⟩,⟨(R Z2433 u103 103),(R (R Z6539 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3136 121),Z7459,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,Z7673,(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4624,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5416,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2662,(R (R Z6949 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z406,Z3614,Z7808,Z406⟩,⟨Z1183,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z5843,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2813,(R Z7098 u85 85),Z2813,Z2813⟩⟩,⟨⟨(R u13 Z672 13),Z3876,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u91 Z1378 91),(R Z4906 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2333,Z6354,Z2333,Z2333⟩,⟨(R u121 Z2939 121),(R (R Z7254 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z789,Z4158,Z789,Z789⟩,⟨Z1536,Z5161,Z1536,Z1536⟩,⟨(R u128 Z2469 128),(R (R Z6564 u34 34) u98 98),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3186 128),(R (R Z7502 u34 34) u98 98),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,Z7701,(R u65 Z67 65)⟩,⟨Z1019,(R (R Z4733 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5475 u22 22),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2696 u100 100),Z6983,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z485,Z3706,Z485,Z485⟩,⟨(R Z1223 u22 22),(R (R Z4817 u8 8) u72 72),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6061 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2856 u103 103),Z7125,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z688,(R (R (R Z3990 u8 8) u22 22) u72 72),Z688,Z688⟩,⟨(R u27 Z1395 27),Z5043,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2372,(R (R (R Z6412 u34 34) u85 85) u98 98),Z2372,Z2372⟩,⟨(R u57 Z2955 57),(R Z7414 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z819,Z4238,Z819,Z819⟩,⟨(R u27 Z1554 27),Z5206,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2545,Z6610,Z2545,Z2545⟩,⟨Z3225,Z7544,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3512,(R (R Z7739 u34 34) u98 98),(R u68 Z181 68)⟩,⟨(R (R Z1065 u5 5) u22 22),(R (R Z4759 u8 8) u72 72),(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5555,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u101 Z2738 101),Z7006,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z510,Z3786,Z510,Z510⟩,⟨(R Z1252 u72 72),(R (R Z4838 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2229 44),(R (R Z6129 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u128 Z2887 128),Z7149,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R Z720 u77 77),(R (R Z4023 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u91 Z1428 91),Z5083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R Z6494 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7439,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z898,Z4386,Z898,Z898⟩,⟨(R u91 Z1596 91),(R Z5326 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),Z6696,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u128 Z3293 128),(R (R (R Z7594 u34 34) u85 85) u98 98),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3313 128),Z7637,(R u1 Z15 1)⟩,⟨Z931,Z4526,Z931,Z931⟩,⟨Z1644,Z5371,Z1644,Z1644⟩,⟨(R u36 Z2650 36),(R Z6933 u85 85),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z320,Z3575,Z7774,Z320⟩,⟨Z1148,(R (R Z4781 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2019,Z5789,Z2019,Z2019⟩,⟨Z2798,Z7047,Z2798,Z2798⟩⟩,⟨⟨Z603,Z3841,Z603,Z603⟩,⟨Z1351,(R (R Z4883 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u37 Z2287 37),(R Z6298 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2915 57),(R Z7219 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z770,Z4094,Z770,Z770⟩,⟨Z1507,Z5115,Z1507,Z1507⟩,⟨Z2437,(R (R Z6547 u34 34) u98 98),Z2437,Z2437⟩,⟨(R u121 Z3144 121),Z7466,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,Z7680,(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4640,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5422 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u36 Z2666 36),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,Z7833,(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),(R (R (R Z4804 u8 8) u22 22) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,Z5857,Z2117,Z2117⟩,⟨Z2829,Z7107,Z2829,Z2829⟩⟩,⟨⟨(R u13 Z676 13),Z3882,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1382 91),(R Z4954 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,(R (R Z6364 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u121 Z2943 121),Z7262,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4178,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,Z5165,Z1541,Z1541⟩,⟨Z2476,Z6572,Z2476,Z2476⟩,⟨Z3194,Z7513,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3449,Z7707,(R u1 Z100 1)⟩,⟨Z1026,(R (R Z4743 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1883 37),(R Z5488 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2700,Z6988,Z2700,Z2700⟩⟩,⟨⟨Z492,Z3745,Z492,Z492⟩,⟨Z1228,(R (R Z4821 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2211,Z6068,Z2211,Z2211⟩,⟨Z2860,(R (R Z7131 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z708,(R (R Z3996 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1400 27),Z5064,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2377,(R Z6430 u85 85),Z2377,Z2377⟩,⟨(R u121 Z2975 121),Z7423,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z826,Z4250,Z826,Z826⟩,⟨(R u27 Z1564 27),(R Z5221 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,Z6618,Z2563,Z2563⟩,⟨(R Z3236 u64 64),(R (R (R Z7568 u34 34) u85 85) u98 98),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3522,(R (R Z7745 u34 34) u98 98),(R (R u68 Z191 68) u100 100)⟩,⟨Z1132,(R (R Z4763 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1939 101),Z5601,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2755,Z7012,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z546 91),Z3811,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4845 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2233 44),Z6134,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2891,Z7161,Z2891,Z2891⟩⟩,⟨⟨Z724,(R (R Z4032 u8 8) u72 72),Z724,Z724⟩,⟨Z1447,(R Z5089 u22 22),Z1447,Z1447⟩,⟨Z2406,Z6502,Z2406,Z2406⟩,⟨(R Z3074 u64 64),(R (R Z7444 u34 34) u98 98),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),Z4407,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1606,Z5338,Z1606,Z1606⟩,⟨Z2618,Z6886,Z2618,Z2618⟩,⟨(R u128 Z3297 128),(R Z7600 u85 85),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R (R Z7646 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z935,Z4592,Z935,Z935⟩,⟨(R u128 Z1648 128),Z5401,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2654,Z6937,Z2654,Z2654⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3591,Z7785,(R (R Z324 u5 5) u8 8)⟩,⟨Z1158,(R (R Z4785 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2058 u100 100) u103 103),Z5798,(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,⟨Z2802,Z7073,Z2802,Z2802⟩⟩,⟨⟨(R u13 Z621 13),Z3860,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1355,(R (R Z4887 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u37 (R u13 Z2296 13) 37),(R (R Z6312 u34 34) u98 98),(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨(R u121 Z2931 121),(R (R Z7238 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z774 u77 77),Z4110,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1519,Z5127,Z1519,Z1519⟩,⟨Z2444,(R (R Z6552 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3158,Z7477,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3390,(R (R Z7691 u34 34) u98 98),Z35⟩,⟨Z990,Z4670,Z990,Z990⟩,⟨Z1811,(R Z5436 u22 22),Z1811,Z1811⟩,⟨Z2678,(R Z6969 u85 85),Z2678,Z2678⟩⟩,⟨⟨Z459,Z3666,Z7840,Z459⟩,⟨Z1199,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1199,Z1199⟩,⟨(R u44 Z2130 44),Z6030,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2836,Z7112,Z2836,Z2836⟩⟩,⟨⟨(R u13 Z680 13),(R (R Z3976 u8 8) u72 72),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u91 Z1387 91),Z4975,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z6378,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2947 57),Z7279,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z804,Z4198,Z804,Z804⟩,⟨Z1546,Z5176,Z1546,Z1546⟩,⟨(R u57 Z2490 57),Z6586,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3198 128),(R (R Z7525 u34 34) u98 98),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3472,Z7718,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1030,(R (R Z4750 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1891 101),(R Z5496 u22 22),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2710 37),(R (R Z6995 u34 34) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z498,Z3750,Z498,Z498⟩,⟨Z1236,(R (R Z4825 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2220 u108 108),Z6084,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2866,(R (R Z7135 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z712,(R (R Z4004 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1404 27),Z5072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2381,(R Z6442 u85 85),Z2381,Z2381⟩,⟨(R u121 Z2979 121),Z7428,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z830,Z4300,Z830,Z830⟩,⟨(R u27 Z1572 27),Z5303,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,Z6658,Z2574,Z2574⟩,⟨(R u128 Z3246 128),(R (R (R Z7578 u34 34) u85 85) u98 98),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3545,(R (R Z7756 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1136,(R (R Z4767 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1959 37),Z5636,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7023,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3817,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4852 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6146,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2895,Z7191,Z2895,Z2895⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z4038 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1469,(R Z5095 u22 22),Z1469,Z1469⟩,⟨Z2415,Z6518,Z2415,Z2415⟩,⟨(R Z3102 u108 108),(R (R Z7449 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z911,Z4435,Z911,Z911⟩,⟨(R Z1628 u64 64),Z5349,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2627,Z6892,Z2627,Z2627⟩,⟨(R u128 Z3301 128),(R Z7606 u85 85),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R (R Z7650 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4608,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1652 128),Z5408,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2658,Z6942,Z2658,Z2658⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3599,Z7803,(R (R Z348 u72 72) u103 103)⟩,⟨Z1174,(R (R Z4793 u8 8) u72 72),Z1174,Z1174⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),Z5804,(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨Z2806,Z7080,Z2806,Z2806⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z3868,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u27 Z1363 27),(R (R Z4894 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),Z6332,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2935 121),(R (R Z7249 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z780,(R Z4130 u22 22),Z780,Z780⟩,⟨Z1528,Z5136,Z1528,Z1528⟩,⟨(R u44 Z2453 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3179 u64 64),Z7486,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3417,(R (R Z7695 u34 34) u98 98),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1013 u4 4),Z4684,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R Z1815 u100 100),(R Z5451 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2688,Z6976,Z2688,Z2688⟩⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,⟨Z1208,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1208,Z1208⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6050 u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2845,Z7119,Z2845,Z2845⟩⟩,⟨⟨Z684,(R (R Z3983 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1391 91),Z5026,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,(R Z6406 u85 85),Z2367,Z2367⟩,⟨(R u57 Z2951 57),Z7403,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z810,Z4222,Z810,Z810⟩,⟨Z1550,Z5184,Z1550,Z1550⟩,⟨(R u121 Z2532 121),Z6594,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3203,(R (R Z7529 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R (R Z7735 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u68 Z1034 68),(R (R Z4754 u8 8) u72 72),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1899 101),Z5512,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2720 37),(R (R Z6999 u34 34) u98 98),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z506,Z3757,Z506,Z506⟩,⟨Z1245,(R (R Z4831 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6114,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2875,Z7142,Z2875,Z2875⟩⟩,⟨⟨Z716,(R (R Z4016 u8 8) u72 72),Z716,Z716⟩,⟨(R u91 Z1424 91),Z5077,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,Z6462,Z2389,Z2389⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7434 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4307,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R Z5316 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),Z6666,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3257,(R (R (R Z7589 u34 34) u85 85) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3551,(R (R Z7761 u34 34) u98 98),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1140,(R (R Z4771 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1969 37),Z5674,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2783,Z7028,Z2783,Z2783⟩⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,⟨Z1324,(R (R Z4869 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6162,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u128 Z2899 128),Z7196,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u13 Z738 13),(R (R Z4046 u8 8) u72 72),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1496 u77 77),Z5103,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2427,(R (R Z6535 u34 34) u98 98),Z2427,Z2427⟩,⟨(R u57 Z3117 57),Z7455,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z920,Z4472,Z920,Z920⟩,⟨(R Z1632 u64 64),Z5354,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2641,Z6902,Z2641,Z2641⟩,⟨(R u128 Z3305 128),(R Z7610 u85 85),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41164 ok41164)
