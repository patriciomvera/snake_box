import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s43840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 8781641079862801956934) (lf 57349)) (node (lf 125906229436549) (lf 1135014319756378152) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 1144031964640034902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062975421309026468) (lf 120955675049996) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13490135175) (lf 3391797) (lf 13490135175) (lf 13490135175)) (node (lf 7583834153) (lf 1008916280780783688) (lf 7583834153) (lf 7583834153)) (node (lf 1513271053890756680) (lf 891794094777851924) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826572574823) (lf 8781650056275731136526) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 3342687) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 783718704608559144) (lf 8120639513) (lf 8120639513)) (node (lf 16711868569) (lf 417834) (lf 16711868569) (lf 16711868569)) (node (lf 8389566565) (lf 103364428267546) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282651824268) (lf 107212853936152) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808193998979228) (lf 1135030261869674592) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701855) (lf 14764703795) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599005) (lf 13153894442) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1138823) (lf 3260687) (lf 1071986461069115472) (lf 1138823)) (node (lf 15503515811) (lf 139651064365182) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 8855446057362144362542) (lf 876635) (lf 876635)) (node (lf 9076870067985174806694) (lf 81373390077966) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 147335430619140) (lf 3309885) (lf 147335430619140) (lf 147335430619140)) (node (lf 33538661720085) (lf 1026938375871692886) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 84670381637658) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735759) (lf 8781388850795878055956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 3260781) (lf 14429659287) (lf 14429659287)) (node (lf 67624059232283) (lf 131952939335792) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117015867118911640) (lf 1071960072789655603) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9298276040562678857908) (lf 1071941381092147226) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218076303) (lf 1135014318682636312) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 963864888861179934) (lf 12819226783) (lf 12819226783)) (node (lf 8265145767599913156766) (lf 7231763265011608305676) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 1071977664975962154) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3162395) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 900827139937992756) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226382986) (lf 1112511163147206668) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1941613) (lf 882783596853936142) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3260747) (lf 13892968591) (lf 13892968591)) (node (lf 516147) (lf 1135032463510175844) (lf 516147) (lf 516147)) (node (lf 16443482325) (lf 1062947928685772826) (lf 16443482325) (lf 16443482325)) (node (lf 1657386792662171728) (lf 891794095449096212) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12416393365) (lf 3252619) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 864790094971142196) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 1112518863486812228) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 7305793448880598712356) (lf 2056315) (lf 2056315))) (node (node (lf 158336117375000) (lf 125357413072996) (lf 158336117375000) (lf 158336117375000)) (node (lf 811075) (lf 1135001675372658728) (lf 811075) (lf 811075)) (node (lf 6913040483) (lf 8191093036038052151308) (lf 6913040483) (lf 6913040483)) (node (lf 17114833137) (lf 12617121852) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 4764917767) (lf 4764917767)) (node (lf 7449468967) (lf 1035935129162006586) (lf 7449468967) (lf 7449468967)) (node (lf 6375989263) (lf 1112497969141694478) (lf 6375989263) (lf 6375989263)) (node (lf 132507057823949) (lf 107761669537806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161240211) (lf 3408215) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 9150395792063801491480) (lf 1564823) (lf 1564823)) (node (lf 14967038163) (lf 16577232932) (lf 14967038163) (lf 14967038163)) (node (lf 2007219) (lf 7305649328194964455450) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 3383707) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 1080969474155085888) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890928797) (lf 120952453726259) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 120957285662756) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773348921001831055364) (lf 1026927928028200990) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172895966150788) (lf 1026919682630516788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 64328745918501) (lf 8191237151226128269324) (lf 64328745918501) (lf 64328745918501)) (node (lf 16712081601) (lf 120959433146436) (lf 16712081601) (lf 16712081601))))) (node (node (node (node (lf 90119) (lf 3383707) (lf 129755660517446) (lf 90119)) (node (lf 8412526037914533249156) (lf 107214867365946) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 180324806475844) (lf 1144037462198173792) (lf 180324806475844) (lf 180324806475844)) (node (lf 1892455) (lf 8781650055176219508748) (lf 1892455) (lf 1892455))) (node (node (lf 1384601) (lf 3522869) (lf 1384601) (lf 1384601)) (node (lf 1369155863667130408) (lf 1117002671837872200) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6107619411) (lf 135799618797588) (lf 6107619411) (lf 6107619411)) (node (lf 69826438324327) (lf 693635709294297108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230220957885309074) (lf 3309923) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 1116985077034582056) (lf 16711622837) (lf 16711622837)) (node (lf 16711852233) (lf 130849266098218) (lf 16711852233) (lf 16711852233)) (node (lf 7852564533) (lf 8707745992987516633114) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228112411) (lf 878297595049787416) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 1135032460892930148) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418591) (lf 1071977665580089436) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 990900775847247914) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204363) (lf 3178773) (lf 129757136912476) (lf 1204363)) (node (lf 1384489) (lf 900827139535339566) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 9150666023434607001652) (lf 1794253) (lf 1794253)) (node (lf 8255283307) (lf 7231817309306648477710) (lf 8255283307) (lf 8255283307))) (node (node (lf 11611119757) (lf 3195205) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447589) (lf 1135024766928781398) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 882803943590625306) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 9932455956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 810743600907714606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255152219) (lf 1112497972765573188) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 8781650062872800903194) (lf 974935) (lf 974935))) (node (node (lf 855771350710796430) (lf 11544002699) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592317) (lf 1080958479173025822) (lf 4362592317) (lf 4362592317)) (node (lf 9371950412022486253726) (lf 8707502790911056789516) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14093884496544902398014) (lf 15838576682) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1351813) (lf 3293467) (lf 1351813) (lf 1351813)) (node (lf 103365704188044) (lf 1026927929504596020) (lf 103365704188044) (lf 103365704188044)) (node (lf 15906611405) (lf 16577036300) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930661) (lf 999877188910399502) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 516119) (lf 1135033563021803622) (lf 516119) (lf 516119)) (node (lf 16443416725) (lf 882803944261713956) (lf 16443416725) (lf 16443416725)) (node (lf 958563) (lf 990873288056635412) (lf 958563) (lf 958563))) (node (node (lf 10404224882845061103626) (lf 3449251) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 68723839311925) (lf 1135006072613863476) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846119067) (lf 108859637760070) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 107763145932836) (lf 8389615675) (lf 8389615675))) (node (node (lf 6644080675) (lf 138548935098379) (lf 6644080675) (lf 6644080675)) (node (lf 1859779) (lf 837765199745728558) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 891789696731267084) (lf 15504023779) (lf 15504023779)) (node (lf 17114800353) (lf 130854501072956) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 1237127) (lf 3162411) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 900827140743299136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893165199) (lf 9529876494) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590573) (lf 8191246159524894654478) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29138736029701) (lf 3539287) (lf 29138736029701) (lf 29138736029701)) (node (lf 2023575) (lf 783713207050420254) (lf 2023575) (lf 2023575)) (node (lf 14967038103) (lf 107764152565802) (lf 14967038103) (lf 14967038103)) (node (lf 2023603) (lf 8707601877799440515098) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230805) (lf 3506559) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557073053) (lf 1135017067730141256) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053717661) (lf 122052099571763) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 8781650068370359042084) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99517145063587) (lf 107213927809064) (lf 99517145063587) (lf 99517145063587)) (node (lf 47833655336967) (lf 1116994973712973882) (lf 47833655336967) (lf 47833655336967)) (node (lf 13134604257418382426148) (lf 891789697402585100) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 1144052860462170304) (lf 8707863109667572662340) (lf 1144052860462170304) (lf 1144052860462170304))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 14764703824) (lf 286739)) (node (lf 3154452519) (lf 117660831809622) (lf 3154452519) (lf 3154452519)) (node (lf 1646791) (lf 1144050656337707128) (lf 1646791) (lf 1646791)) (node (lf 13208400238163494748198) (lf 5682263785514463297550) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 106507) (lf 3522871) (lf 106507) (lf 106507)) (node (lf 483379) (lf 1008922877850550356) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 1112511163684077588) (lf 14295916691) (lf 14295916691)) (node (lf 61029808201775) (lf 8781343814799604269076) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 102266125385786) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 1112496872717058108) (lf 15101141145) (lf 15101141145)) (node (lf 16712114389) (lf 8191246166121964421146) (lf 16712114389) (lf 16712114389))) (node (node (lf 4228112399) (lf 900827138058944536) (lf 4228112399) (lf 4228112399)) (node (lf 8523341855) (lf 1144046257217454192) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424664121374) (lf 16577708126) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980484317) (lf 120952453726250) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1597587) (lf 3293461) (lf 130857722298476) (lf 1597587)) (node (lf 11342766245) (lf 1026927929101942830) (lf 11342766245) (lf 11342766245)) (node (lf 1794255) (lf 129754385539180) (lf 1794255) (lf 1794255)) (node (lf 7449960491) (lf 84671925010446) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 1080987068958376032) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509764628) (lf 98416626106394) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9372026984762365821102) (lf 103364025614356) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910037) (lf 3441009) (lf 1677910037) (lf 1677910037)) (node (lf 138001528627387) (lf 963865988238589998) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376087579) (lf 1112510067393658948) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 891802890870800420) (lf 2023639) (lf 2023639))) (node (node (lf 999903581552427150) (lf 107214867234874) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 532537) (lf 8855220868584682405918) (lf 532537) (lf 532537)) (node (lf 6510338129) (lf 693631311247785996) (lf 6510338129) (lf 6510338129)) (node (lf 17114816703) (lf 8117450201319434911804) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221601413) (lf 3211553) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 1135014320561684532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465223) (lf 806229005224329230) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399517284) (lf 7231970431693979353102) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 1144046259834699888) (lf 1564857) (lf 1564857)) (node (lf 134704470204565) (lf 98417297195044) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007667) (lf 1071938082557263892) (lf 1007667) (lf 1007667))) (node (node (lf 85232590957989897410068490) (lf 3187075) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1423205656265465908) (lf 1008908581582143546) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 68725718605909) (lf 13288128563) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255266875) (lf 108862657576996) (lf 8255266875) (lf 8255266875))) (node (node (lf 15235063971) (lf 107213927727134) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 1008901985586118702) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007331) (lf 9395585036) (lf 15504007331) (lf 15504007331)) (node (lf 17114603713) (lf 8707755023276515573828) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 130854635823270) (lf 1026927930309902400) (lf 130854635823270) (lf 130854635823270)) (node (lf 53331750412361) (lf 1062947927880466446) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 990869989521752078) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182981059645083369476) (lf 3244381) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639465) (lf 963857192145567774) (lf 3825639465) (lf 3825639465)) (node (lf 14430150857) (lf 5369126954) (lf 14430150857) (lf 14430150857)) (node (lf 1859763) (lf 84667764391962) (lf 1859763) (lf 1859763))) (node (node (lf 103914386137229) (lf 107214061027339) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905971885) (lf 1117009266290393172) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811278492) (lf 974928) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329235005) (lf 891816085010481194) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 125906229436579) (lf 878307491728326696) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1135012670757371968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681061) (lf 8707754992490189996044) (lf 130307497681061) (lf 130307497681061)) (node (lf 1135043461647171776) (lf 990900775847329862) (lf 1135043461647171776) (lf 1135043461647171776))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 1062971565098647632) (lf 1106053)) (node (lf 11745435815) (lf 131952938975299) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 8412580084404233699374) (lf 876623) (lf 876623)) (node (lf 1108016365720846534) (lf 7231790287708884205582) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155211) (lf 3522875) (lf 1155211) (lf 1155211)) (node (lf 1532083) (lf 1117009268907638868) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 1112518860265586708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332299202606) (lf 738671708118220820) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5838725143) (lf 3506535) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 117659288174678) (lf 1531963) (lf 1531963)) (node (lf 1008923978503880856) (lf 999902477677985843) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549813) (lf 990876586591518746) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 1026927927625547800) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 8855193846986918133790) (lf 17114341567) (lf 17114341567)) (node (lf 123710025097375) (lf 16577822828) (lf 123710025097375) (lf 123710025097375)) (node (lf 139104664527037) (lf 130849266335786) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 1135014320159031342) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1925315) (lf 891789700019830796) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 7305649321597894688782) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598986) (lf 3490121) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9002857885867424759956) (lf 1035953271707844708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 10335182874) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856946257) (lf 8117450179329202356244) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893333) (lf 3424627) (lf 10268893333) (lf 10268893333)) (node (lf 1126004373065261234) (lf 1116988375569465390) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967087323) (lf 13154803780) (lf 14967087323) (lf 14967087323)) (node (lf 206716307161144) (lf 11006197796) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 6510092313) (lf 116561320050772) (lf 6510092313) (lf 6510092313)) (node (lf 1597507) (lf 900814494748966952) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 84671790792716) (lf 15101321437) (lf 15101321437)) (node (lf 140204578824415) (lf 8191246184813662093372) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 954870335869190202) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 882803942785318926) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 8781496933888400261134) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (node (lf 1564851) (lf 94568470216728) (lf 1564851) (lf 1564851)) (node (lf 52232641372183) (lf 1112511164757819428) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 8707863083279293595668) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399665325) (lf 1135009371148746810) (lf 103916399665325) (lf 103916399665325)) (node (lf 1567320846489067610) (lf 1062958375723958342) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 11006509092) (lf 16980598971) (lf 16980598971))) (node (node (lf 55528894275619) (lf 900827138461597726) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 1135002775152721966) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162520133) (lf 103363488743436) (lf 59930162520133) (lf 59930162520133)) (node (lf 16980517089) (lf 13153992772) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1253511) (lf 3211569) (lf 1253511) (lf 1253511)) (node (lf 1071961176664227982) (lf 1135014321366990912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078771784) (lf 81367283351572) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007367613317292) (lf 1071934784022380558) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283283) (lf 3162463) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 1116979579476443166) (lf 4362543129) (lf 4362543129)) (node (lf 16711950551) (lf 120958292295722) (lf 16711950551) (lf 16711950551)) (node (lf 8389599349) (lf 1062934181702877210) (lf 8389599349) (lf 8389599349))) (node (node (lf 846763051944411276) (lf 116561319460875) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401697964) (lf 1144031963566293078) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701915) (lf 129750358917200) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020088513050675216444) (lf 891820483057057834) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229469349) (lf 1008913530189774888) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 1117009267364134996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307497435301) (lf 9395896332) (lf 130307497435301) (lf 130307497435301)) (node (lf 3252619) (lf 1071965570347958342) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 122059079008326) (lf 90117)) (node (lf 6641602578041397330052) (lf 1144021519011135528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1026943871886327904) (lf 1646665) (lf 1646665)) (node (lf 1099004218327990436) (lf 8781641047976964751372) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1253509) (lf 3424565) (lf 1253509) (lf 1253509)) (node (lf 167130062766120) (lf 1026930679290298440) (lf 167130062766120) (lf 167130062766120)) (node (lf 5839167571) (lf 891811142442729492) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 129751902421006) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 954855490448949288) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 1466410) (lf 15101239497) (lf 15101239497)) (node (lf 8389566549) (lf 882790194729222170) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 878288798956634136) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1144037461124431968) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 14765416540) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980598973) (lf 1062957271447273514) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1204359) (lf 3293455) (lf 122060555403356) (lf 1204359)) (node (lf 15503581351) (lf 878300895061114926) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063621130) (lf 7084387492795500675124) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925227) (lf 8781316789903305113614) (lf 1925227) (lf 1925227))) (node (node (lf 147335430619140) (lf 3350935) (lf 147335430619140) (lf 147335430619140)) (node (lf 93091568025198314593337380) (lf 1035945575126450262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 135800021139482) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 81369229508628) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 136350985846904) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 891820483057057843) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 120956614574106) (lf 991351) (lf 991351))) (node (node (lf 122608365592731) (lf 1144021517937393688) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 1008900885134966814) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194654) (lf 7305550241306580729868) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 69827243663455) (lf 14898937898) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 4630814725) (lf 3195163) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 954870335466537012) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738501) (lf 9395658764) (lf 14832738501) (lf 14832738501)) (node (lf 62129722712165) (lf 891790796242894862) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7600842271574514024582) (lf 3293515) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417831) (lf 1144039662764933220) (lf 417831) (lf 417831)) (node (lf 14832803989) (lf 98417296883748) (lf 14832803989) (lf 14832803989)) (node (lf 16175194349) (lf 108861583835156) (lf 16175194349) (lf 16175194349))) (node (node (lf 1515673) (lf 3375481) (lf 1515673) (lf 1515673)) (node (lf 35738222026805) (lf 900818891990171700) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 1112519962998456388) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 882795692287361060) (lf 8523849851) (lf 8523849851))) (node (node (lf 1335331) (lf 126456924700774) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 7084360464600666636328) (lf 1614019) (lf 1614019)) (node (lf 7181475939) (lf 90169349013516) (lf 7181475939) (lf 7181475939)) (node (lf 17114833121) (lf 120958896275516) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 4765048839) (lf 3375401) (lf 4765048839) (lf 4765048839)) (node (lf 7449600047) (lf 1080971125435793466) (lf 7449600047) (lf 7449600047)) (node (lf 7449731087) (lf 98415820800014) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823917) (lf 8781532962685419290638) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023615) (lf 9371846792941266337816) (lf 2023615) (lf 2023615)) (node (lf 14430134471) (lf 1062947929356861476) (lf 14430134471) (lf 14430134471)) (node (lf 2056439) (lf 738675006653104154) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 3408255) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138605) (lf 1135012669683630144) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890863261) (lf 120958292295760) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846119099) (lf 8781641061171104284708) (lf 16846119099) (lf 16846119099))) (node (node (lf 10773348927598900822020) (lf 1116999920575774750) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1135006073687605300) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 107761535320076) (lf 59930162274341) (lf 59930162274341)) (node (lf 16711950529) (lf 8707854102468317904964) (lf 16711950529) (lf 16711950529))))) (node (node (node (node (lf 155655) (lf 3424519) (lf 130855172161606) (lf 155655)) (node (lf 8412526040113556504708) (lf 107215270019136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 180325276262468) (lf 1080989266438127716) (lf 180325276262468) (lf 180325276262468)) (node (lf 61029808365639) (lf 129751768203276) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1646745) (lf 3359031) (lf 1646745) (lf 1646745)) (node (lf 167133284139048) (lf 1135017070347386952) (lf 167133284139048) (lf 167133284139048)) (node (lf 102157552558725185994768402) (lf 990890334245060628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826438324271) (lf 7231817312605183361044) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230218758660702340) (lf 3375461) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 1144006674798854184) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 130853897093162) (lf 14295834777) (lf 14295834777)) (node (lf 7852433461) (lf 8781532969282489057306) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375596059) (lf 878300893584719896) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 1144039660147687524) (lf 4228341791) (lf 4228341791)) (node (lf 69825364353055) (lf 14898937907) (lf 69825364353055) (lf 69825364353055)) (node (lf 16980549869) (lf 13288128554) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1335435) (lf 3195157) (lf 130856648556636) (lf 1335435)) (node (lf 2751782949) (lf 954870335063883822) (lf 2751782949) (lf 2751782949)) (node (lf 1925325) (lf 8855446071655795523656) (lf 1925325) (lf 1925325)) (node (lf 7315742763) (lf 7305604285601620901902) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758603405) (lf 3227973) (lf 13758603405) (lf 13758603405)) (node (lf 103916265447573) (lf 1144031966183538774) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 891797393312735258) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372026984762366017742) (lf 1071938082556952596) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 3285391) (lf 14429642887) (lf 14429642887)) (node (lf 94905178115550791936065562) (lf 837765198671986734) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869851) (lf 107764152664132) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 129752707727386) (lf 2040055) (lf 2040055))) (node (node (lf 999886538786652302) (lf 13087637660) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532543) (lf 1116987276192055326) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 666609716033650700) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 15972810794) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1613957) (lf 3326235) (lf 1613957) (lf 1613957)) (node (lf 129754989961380) (lf 1035935128759353396) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832738445) (lf 666610813599121422) (lf 14832738445) (lf 14832738445)) (node (lf 13429788193594314408036) (lf 9529802766) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1543675923) (lf 3244369) (lf 1543675923) (lf 1543675923)) (node (lf 319511) (lf 1144040762276560998) (lf 319511) (lf 319511)) (node (lf 134705007206597) (lf 891802890870874148) (lf 134705007206597) (lf 134705007206597)) (node (lf 958515) (lf 999880487445594132) (lf 958515) (lf 958515))) (node (node (lf 10404368998033136959498) (lf 3473785) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1423172670715281460) (lf 864793393506025530) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 9224371956933029675162) (lf 135802974240838) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833451) (lf 8707745998485074772004) (lf 8523833451) (lf 8523833451))) (node (node (lf 2886000675) (lf 138551552606332) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 864786797510000686) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 76971182997516) (lf 15772459235) (lf 15772459235)) (node (lf 17114800321) (lf 891820483728162884) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 1368199) (lf 3195179) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 954870336271843392) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 12013649934) (lf 16040845519) (lf 16040845519)) (node (lf 130307497500845) (lf 108861181181966) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 864778000343236638) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430036119) (lf 135802839924778) (lf 14430036119) (lf 14430036119)) (node (lf 2056419) (lf 846761396367867930) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186381) (lf 3539327) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472877) (lf 1144024266984898632) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976811344076) (lf 135804584968272) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727732019261) (lf 129753378816036) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 125905424130211) (lf 878297596123529256) (lf 125905424130211) (lf 125905424130211)) (node (lf 56629748359175) (lf 1135009372222488634) (lf 56629748359175) (lf 56629748359175)) (node (lf 13134604253569890156580) (lf 8117459182130410602508) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 1144052860462039232) (lf 8781650085962545086532) (lf 1144052860462039232) (lf 1144052860462039232))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 1062970465587003472) (lf 548883)) (node (lf 6912548903) (lf 123158389948512) (lf 6912548903) (lf 6912548903)) (node (lf 1646789) (lf 7084360467899201519662) (lf 1646789) (lf 1646789)) (node (lf 13208400242012120989734) (lf 6051198666989325418510) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 417827) (lf 1026937276360065108) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 12013699092) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567834702) (lf 6936714443421567451156) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080579607) (lf 3408231) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 105564660269120) (lf 16711622825) (lf 16711622825)) (node (lf 16711950489) (lf 891816085010481203) (lf 16711950489) (lf 16711950489)) (node (lf 16712114357) (lf 108861986488346) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375596047) (lf 954870333587488792) (lf 6375596047) (lf 6375596047)) (node (lf 12953575611) (lf 1135043456009207928) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424395685918) (lf 15838576691) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980484285) (lf 122052099571754) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597603) (lf 3326229) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1035935128356700206) (lf 12416524453) (lf 12416524453)) (node (lf 1925327) (lf 1112470481216372748) (lf 1925327) (lf 1925327)) (node (lf 7181459499) (lf 8707556835206096961550) (lf 7181459499) (lf 7181459499))) (node (node (lf 9961448981879698046982) (lf 3162439) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 1117015865977405536) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804051) (lf 135800021450778) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762097385646) (lf 8781496937186935144468) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410069) (lf 3482023) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393243) (lf 1008901984512376878) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107586587) (lf 999906881429028932) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 90165322530852) (lf 2039929) (lf 2039929))) (node (node (lf 4362330137) (lf 107215269888064) (lf 4362330137) (lf 4362330137)) (node (lf 12953575613) (lf 8855301933377975222302) (lf 12953575613) (lf 12953575613)) (node (lf 6510321745) (lf 7305604284502109274124) (lf 6510321745) (lf 6510321745)) (node (lf 17114718431) (lf 107764756545596) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 11074183301) (lf 3277089) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 1144021519816441908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376005711) (lf 806234502782550030) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441600868452) (lf 7305757407988951777294) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5570256915) (lf 3162451) (lf 5570256915) (lf 5570256915)) (node (lf 1515687) (lf 1135043458626453624) (lf 1515687) (lf 1515687)) (node (lf 9003002017000365523092) (lf 135800692539428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 8191345242015231868948) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557187765) (lf 1026922980091658298) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057749) (lf 13289021510) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 8781541981979301953572) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235080355) (lf 878300893987373086) (lf 15235080355) (lf 15235080355)) (node (lf 11953940559313576148996) (lf 1026916384095633454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442787) (lf 1062926485121482764) (lf 15772442787) (lf 15772442787)) (node (lf 16980582641) (lf 8781541999571487998020) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 13355835527) (lf 13355835527)) (node (lf 130853629116558) (lf 1035935129564659776) (lf 130853629116558) (lf 130853629116558)) (node (lf 62127843434569) (lf 1071934784626606094) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 999877188910710798) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645284720644) (lf 3277149) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639449) (lf 1008893188419354654) (lf 3825639449) (lf 3825639449)) (node (lf 16711868629) (lf 7986610218) (lf 16711868629) (lf 16711868629)) (node (lf 1728691) (lf 990876586591207450) (lf 1728691) (lf 1728691))) (node (node (lf 121506572181645) (lf 107214866432011) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971869) (lf 1135023664799907924) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298154428528259072156) (lf 2023504) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68726792364093) (lf 990895278289027114) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99517413531813) (lf 900827139132686376) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 1117002670294368328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 8781541968785162420236) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162371) (lf 999907975236288582) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1071978764487606352) (lf 1204357)) (node (lf 11342766215) (lf 131954482970736) (lf 11342766215) (lf 11342766215)) (node (lf 647179) (lf 9371846805035894243374) (lf 647179) (lf 647179)) (node (lf 1108016365720846502) (lf 7305577264003856629774) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1171595) (lf 3178813) (lf 1171595) (lf 1171595)) (node (lf 1466531) (lf 1135023667417153620) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 806234503587856410) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 8117306064141126238228) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838659591) (lf 3178861) (lf 5838659591) (lf 5838659591)) (node (lf 34638710399003) (lf 123156846313568) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867253227672) (lf 12616958003) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547861) (lf 999883785980477466) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 1035935126880305176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325103) (lf 783720903766032414) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862815) (lf 15972810803) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 999920069864292394) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380318601226) (lf 1144021519413788718) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1925339) (lf 98415686582284) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 738668409583337486) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723245044522893318) (lf 3162443) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9002839869819446395028) (lf 1080989262411497539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330785941) (lf 12013748250) (lf 121510330785941) (lf 121510330785941)) (node (lf 7584211053) (lf 107762072190996) (lf 7584211053) (lf 7584211053))) (node (node (lf 1253527) (lf 3473779) (lf 1253527) (lf 1253527)) (node (lf 9224227824150620029082) (lf 1135002774078980142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853203) (lf 13154312260) (lf 14832853203) (lf 14832853203)) (node (lf 2040053) (lf 7305757420083579682852) (lf 2040053) (lf 2040053))) (node (node (lf 158333969612824) (lf 117660831678550) (lf 158333969612824) (lf 158333969612824)) (node (lf 565315) (lf 954857690277511208) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 8707556834106585333772) (lf 1843423) (lf 1843423)) (node (lf 140204578824383) (lf 108864268189756) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (node (lf 3154468879) (lf 963877535123947578) (lf 3154468879) (lf 3154468879)) (node (lf 7449731143) (lf 891790796242968590) (lf 7449731143) (lf 7449731143)) (node (lf 130307900350637) (lf 7305793436785970806798) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14161191059) (lf 3391829) (lf 14161191059) (lf 14161191059)) (node (lf 1466535) (lf 864776900563173400) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248672278) (lf 11006271524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056437) (lf 8781650059574266019860) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 3441021) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399665309) (lf 1144016570403504186) (lf 103916399665309) (lf 103916399665309)) (node (lf 1567320846287716436) (lf 1071965570347876403) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 17114816747) (lf 1062939679261327396) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528894308389) (lf 954870333990141982) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 1144009974407479342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520101) (lf 7305793435686459179020) (lf 59930162520101) (lf 59930162520101)) (node (lf 16980517057) (lf 1062957271447371844) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1384583) (lf 3309873) (lf 1384583) (lf 1384583)) (node (lf 4362461225) (lf 1144021520621748288) (lf 4362461225) (lf 4362461225)) (node (lf 1513262256791076936) (lf 98416223141908) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1957999) (lf 120955809267726) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 3211615) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705081) (lf 1134993977985957918) (lf 8120705081) (lf 8120705081)) (node (lf 15101255833) (lf 135804450734122) (lf 15101255833) (lf 15101255833)) (node (lf 8121131109) (lf 1071941381091835930) (lf 8121131109) (lf 8121131109))) (node (node (lf 990878240020267148) (lf 125357412614155) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9298023808194401697948) (lf 1026943870812586080) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690034719) (lf 135805524607056) (lf 53332690034719) (lf 53332690034719)) (node (lf 14020088513050138345532) (lf 107757508788266) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905424130181) (lf 1026927928699289640) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 1135023665873649748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 1062926485121794060) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293443) (lf 8191345269503022563398) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8707863110767084290118) (lf 155653)) (node (lf 8412526040113757855906) (lf 107214062059566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 1080987067414872160) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074083391570215076) (lf 122055186694156) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1384581) (lf 3473717) (lf 1384581) (lf 1384581)) (node (lf 167133283991592) (lf 1035937878545055816) (lf 167133283991592) (lf 167133283991592)) (node (lf 6107603027) (lf 81369229582356) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574767) (lf 130851414065166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 1008898685977493544) (lf 12416622761) (lf 12416622761)) (node (lf 16711950549) (lf 129754385449002) (lf 16711950549) (lf 16711950549)) (node (lf 8389566517) (lf 8191237158922709663770) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080595991) (lf 878294296514854936) (lf 2080595991) (lf 2080595991)) (node (lf 4362592315) (lf 1080989265364385892) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451359) (lf 14764925020) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180253) (lf 1071964470836232234) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335431) (lf 3326223) (lf 8707863122861712195676) (lf 1335431)) (node (lf 15503515783) (lf 878304193596047406) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 8412580087702768582708) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 693632410759413774) (lf 7449976939) (lf 7449976939))) (node (node (lf 17985282058) (lf 3547567) (lf 17985282058) (lf 17985282058)) (node (lf 93091568025198314593337364) (lf 1080981571400237142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 846761396367941658) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485287) (lf 990873288056324116) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 67623924883483) (lf 138550009102460) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376104027) (lf 891820490371940420) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 122056126218266) (lf 1040503) (lf 1040503))) (node (node (lf 122606218043535) (lf 107212988186654) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 1026915283644481566) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 639588118269378572) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14093884496544902529118) (lf 1062971565098647594) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1155205) (lf 3244315) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 963877534721294388) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 12013633548) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930667) (lf 78070694625294) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171597) (lf 3342667) (lf 1171597) (lf 1171597)) (node (lf 417815) (lf 1080990367493259366) (lf 417815) (lf 417815)) (node (lf 16443416773) (lf 135800692228132) (lf 16443416773) (lf 16443416773)) (node (lf 16175186156) (lf 8707754996888236507156) (lf 16175186156) (lf 16175186156))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 954862087518715956) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967070875) (lf 108857020432435) (lf 14967070875) (lf 14967070875)) (node (lf 8389615723) (lf 8117450188125295378468) (lf 8389615723) (lf 8389615723))) (node (node (lf 2617548835) (lf 131954482839664) (lf 2617548835) (lf 2617548835)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 7181492323) (lf 846753699786473484) (lf 7181492323) (lf 7181492323)) (node (lf 17114833089) (lf 122058407919676) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 9666409167489918418951) (lf 3408169) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 7449468943) (lf 1116999922454822970) (lf 7449468943) (lf 7449468943)) (node (lf 14966972615) (lf 135799216144398) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091565) (lf 891790796914212878) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 756691609286148126) (lf 1368215) (lf 1368215)) (node (lf 14430134423) (lf 1112518861339328548) (lf 14430134423) (lf 14430134423)) (node (lf 2023651) (lf 8191093043734633545754) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 3441023) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557138589) (lf 1144019868938387520) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218653) (lf 120954265763920) (lf 139103322218653) (lf 139103322218653)) (node (lf 9372081034554964132026) (lf 122056797306916) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10773348927599102173188) (lf 1135014319085289502) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 56630151028807) (lf 864793394579767354) (lf 56630151028807) (lf 56630151028807)) (node (lf 64328208785445) (lf 8707745985290935238668) (lf 64328208785445) (lf 64328208785445)) (node (lf 16175079617) (lf 8781641078763290329156) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 286727) (lf 3522823) (lf 8781713137456840015942) (lf 286727)) (node (lf 8412526040113757855876) (lf 109964250415176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 1117018063457157220) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 130851279847436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1646761) (lf 3408183) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 1144024269602144328) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1112510064172433428) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291535) (lf 693635711844433940) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957683957892) (lf 3391845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 95669055619118) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 882808885621522483) (lf 16711852185) (lf 16711852185)) (node (lf 16980582645) (lf 891797393983979546) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080563215) (lf 878304192119652376) (lf 2080563215) (lf 2080563215)) (node (lf 8523341883) (lf 1117024659453182064) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664186958) (lf 14899634270) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980549853) (lf 1062958370958917674) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597579) (lf 3227925) (lf 129757271130206) (lf 1597579)) (node (lf 3825541157) (lf 963877534318641198) (lf 3825541157) (lf 3825541157)) (node (lf 1679499) (lf 9150666047623862812768) (lf 1679499) (lf 1679499)) (node (lf 7449960547) (lf 693632413309550606) (lf 7449960547) (lf 7449960547))) (node (node (lf 13758734477) (lf 3260741) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 1026943873429831776) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 891811142845382682) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372026984762366017710) (lf 7231970434992514236436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 864786796436258862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087635) (lf 135802840023108) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 130852219371546) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552459926) (lf 107214061928494) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575929) (lf 1144008873956327454) (lf 4362575929) (lf 4362575929)) (node (lf 53332690051153) (lf 8117234002149041668108) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816751) (lf 1071986461069115434) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (node (lf 129753983254668) (lf 1080971125033140276) (lf 129753983254668) (lf 129753983254668)) (node (lf 15906480269) (lf 806225706689396750) (lf 15906480269) (lf 15906480269)) (node (lf 1639371844329750628) (lf 1062927584633110542) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1812111379) (lf 3260753) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123072213014) (lf 1117024662070427760) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510330671253) (lf 891811143516471332) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007715) (lf 9932767252) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426501148682) (lf 3506553) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1423205656265465914) (lf 900822190525055034) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810525) (lf 990900781685899334) (lf 1810525) (lf 1810525)) (node (lf 8523833435) (lf 891802891542118436) (lf 8523833435) (lf 8523833435))) (node (node (lf 6644129827) (lf 139651064234110) (lf 6644129827) (lf 6644129827)) (node (lf 55531042054213) (lf 900815594529030190) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 990868890009813004) (lf 15369789603) (lf 15369789603)) (node (lf 17114734817) (lf 8117459212916736180292) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1630343) (lf 3244331) (lf 1630343) (lf 1630343)) (node (lf 131404458745999) (lf 963877535526600768) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 9530433550) (lf 14966972559) (lf 14966972559)) (node (lf 139104127393965) (lf 8707754993589701623822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182836929063844724740) (lf 3178845) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 900806797362266142) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 108856349188138) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 882790193923702810) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 13087506443) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 1008922875233304660) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265136760400524181660) (lf 655411) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727731888189) (lf 130852890460196) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 99517413499043) (lf 878300894658461736) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 900825490133680192) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134604257418382180388) (lf 8191246158425383026700) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 1144052859925168320) (lf 129755526299716) (lf 1144052859925168320) (lf 1144052859925168320))))) (node (node (node (node (lf 548899) (lf 3260685) (lf 1071977664975962192) (lf 548899)) (node (lf 6912598055) (lf 125357413204068) (lf 6912598055) (lf 6912598055)) (node (lf 647235) (lf 7084387489496965791790) (lf 647235) (lf 647235)) (node (lf 131407143526599) (lf 666610812995141646) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 3391803) (lf 221195) (lf 221195)) (node (lf 417811) (lf 1035944475614822484) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 16577101844) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 7231862348601457147924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838675991) (lf 3424615) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 109962706780232) (lf 16711622809) (lf 16711622809)) (node (lf 16711753881) (lf 891816092325429308) (lf 16711753881) (lf 16711753881)) (node (lf 16980549861) (lf 8707755000186771390490) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375858207) (lf 963877532842246168) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1144050655263965304) (lf 12953575599) (lf 12953575599)) (node (lf 105785658223678075989245982) (lf 15839158380) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 16980353213) (lf 655402) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166412513444) (lf 1080971124630487086) (lf 101166412513444) (lf 101166412513444)) (node (lf 1695883) (lf 1112496869495832588) (lf 1695883) (lf 1695883)) (node (lf 8255266859) (lf 8781343811501069385742) (lf 8255266859) (lf 8255266859))) (node (node (lf 9961593097067773902854) (lf 3227975) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 6936804533563976614036) (lf 1135030264486920288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 990890334647713818) (lf 14295916741) (lf 14295916741)) (node (lf 9372022478413690945710) (lf 7305793440084505690132) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261038683667218452) (lf 3359091) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 138001528610971) (lf 1026916383021891630) (lf 138001528610971) (lf 138001528610971)) (node (lf 8255135771) (lf 1112511166905303108) (lf 8255135771) (lf 8255135771)) (node (lf 206716307161204) (lf 990882084149346340) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6509813785) (lf 109961632899144) (lf 6509813785) (lf 6509813785)) (node (lf 12953559225) (lf 8855446048566051340318) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 693631313797922828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114718399) (lf 8781532987974186729532) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221666949) (lf 3293473) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 878307492936286266) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 98415820488718) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 8117414147233648443406) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 82814444134824463330082835) (lf 3227987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515671) (lf 1144050657881211000) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 990890335318802468) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 120956211920916) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187757) (lf 1080966175620202554) (lf 106115557187757) (lf 106115557187757)) (node (lf 12839492374438441861204) (lf 13288529990) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 990882084149657636) (lf 16980599019) (lf 16980599019))) (node (node (lf 1017911383462019235) (lf 878304192522305566) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940565910645915652) (lf 1080959579624177710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8634112179769926238370) (lf 1071933684510441484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 16980582625) (lf 990899676335702084) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 13355901063) (lf 3440943) (lf 13355901063) (lf 13355901063)) (node (lf 130854635823246) (lf 1080971125838446656) (lf 130854635823246) (lf 130854635823246)) (node (lf 62128917192783) (lf 806229005626982420) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 9530114062) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516071190675) (lf 3293533) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 1026907586928869406) (lf 8120639541) (lf 8120639541)) (node (lf 14430150809) (lf 16576544810) (lf 14430150809) (lf 14430150809)) (node (lf 9224480056518695862450) (lf 999883785980166170) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719730837) (lf 107215269134347) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 1144030864054665300) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976408625308) (lf 129749620490291) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14020088513050675347548) (lf 12616957994) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552453) (lf 954870334661230632) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 1144024268058640456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134706081079493) (lf 990868890010124300) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195139) (lf 13288210502) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 15838576720) (lf 1335429)) (node (lf 15503532199) (lf 136352529481848) (lf 15503532199) (lf 15503532199)) (node (lf 745539) (lf 9298113871936450363438) (lf 745539) (lf 745539)) (node (lf 1108012517094375590) (lf 666610815545278478) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 3195197) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1144030866671910996) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 84665818234906) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735783) (lf 90169885884436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517438318590189256710) (lf 3195245) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064422427) (lf 125355869569124) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117010369560772760) (lf 12617932860) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16443547829) (lf 10335420442) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 1080971123154092056) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 900814494077878302) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 15973376110) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104127525053) (lf 14764703786) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 878304193998700596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794187) (lf 135799081926668) (lf 1794187) (lf 1794187)) (node (lf 16040943843) (lf 90169483231246) (lf 16040943843) (lf 16040943843))) (node (node (lf 11745353871) (lf 3195211) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 1080989267981631588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 10335739930) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211025) (lf 8707745989688981749780) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416393365) (lf 3506547) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450842) (lf 1144009973333737518) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846135515) (lf 16577495108) (lf 16846135515) (lf 16846135515)) (node (lf 16712114361) (lf 8117414159328276348964) (lf 16712114361) (lf 16712114361))) (node (node (lf 158336117096472) (lf 123155772432480) (lf 158336117096472) (lf 158336117096472)) (node (lf 581699) (lf 1008900885806055464) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 7305649320498383061004) (lf 1843421) (lf 1843421)) (node (lf 9408965512754617893054) (lf 8707755018878469062716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 7449468971) (lf 1008913531397734458) (lf 7449468971) (lf 7449468971)) (node (lf 5302181903) (lf 891811142040076302) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 8117450176030667472910) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 783720903363379224) (lf 1466519) (lf 1466519)) (node (lf 12618104419007622332438) (lf 12013830180) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007267) (lf 129752305074196) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 3539325) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399599773) (lf 963875883843240000) (lf 103916399599773) (lf 103916399599773)) (node (lf 1567320846489067604) (lf 1071965570952183878) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 17114816731) (lf 1071946878650286116) (lf 17114816731) (lf 17114816731))) (node (node (lf 10773132748219717271556) (lf 963877533244899358) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412634141899923931268) (lf 837768498280611892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 55531981545509) (lf 882782498147827724) (lf 55531981545509) (lf 55531981545509)) (node (lf 16980385985) (lf 1071964470836330564) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1646727) (lf 3326257) (lf 1646727) (lf 1646727)) (node (lf 7583686697) (lf 954873085252239432) (lf 7583686697) (lf 7583686697)) (node (lf 1513271052884099144) (lf 846758097833058324) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 69826572574827) (lf 122055320911886) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525703317) (lf 3277151) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825541145) (lf 1144001177240715294) (lf 3825541145) (lf 3825541145)) (node (lf 16711868617) (lf 122052099334186) (lf 16711868617) (lf 16711868617)) (node (lf 8121131093) (lf 7231970438291049119770) (lf 8121131093) (lf 8121131093))) (node (node (lf 990895282651873428) (lf 126456924258315) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808194401632412) (lf 1080987066341130336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825498701911) (lf 130853897093200) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088509751603462204) (lf 990899676335603754) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 99517413499013) (lf 1080971124227833896) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 1144030865128407124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820260036) (lf 1071933684510752780) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 120959567364166) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3358983) (lf 8781650087062056714310) (lf 286725)) (node (lf 8412490009117514285188) (lf 107214464712756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1477224663142154308) (lf 1117015864433901664) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1099008066820014244) (lf 8707863078881247084556) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1646725) (lf 3506485) (lf 1646725) (lf 1646725)) (node (lf 167133284139054) (lf 1080973874818842696) (lf 167133284139054) (lf 167133284139054)) (node (lf 5704933395) (lf 98416223453204) (lf 5704933395) (lf 5704933395)) (node (lf 62129856700463) (lf 8781713106670514438158) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 1080956280015552552) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 135805524607018) (lf 15101239449) (lf 15101239449)) (node (lf 7852564565) (lf 107762474844186) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080595983) (lf 107213927677976) (lf 2080595983) (lf 2080595983)) (node (lf 8523358271) (lf 1117018062383415396) (lf 8523358271) (lf 8523358271)) (node (lf 69825364418639) (lf 16577691740) (lf 69825364418639) (lf 69825364418639)) (node (lf 139105067180221) (lf 108857020432426) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597575) (lf 3522835) (lf 8781650099156684619868) (lf 1597575)) (node (lf 8486285992611741450374) (lf 878307492130979886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 8855446060660679245876) (lf 1679555) (lf 1679555)) (node (lf 7315742819) (lf 6936669404126758780942) (lf 7315742819) (lf 7315742819))) (node (node (lf 147335430619140) (lf 3178821) (lf 147335430619140) (lf 147335430619140)) (node (lf 93091568007182266614972436) (lf 1117010368419266646) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327672045589) (lf 846775146571595802) (lf 64327672045589) (lf 64327672045589)) (node (lf 131407411994799) (lf 999880487445282836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546503) (lf 3162479) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665770) (lf 139649520730238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869907) (lf 891820486345408580) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 8707863086577828479002) (lf 974951) (lf 974951))) (node (node (lf 122608365592719) (lf 107213659275304) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 1035922482899238942) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 78074720927756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14093884496544902529086) (lf 1071978764487606314) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1220741) (lf 3277083) (lf 1220741) (lf 1220741)) (node (lf 130304812884109) (lf 1008913530995081268) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758931085) (lf 9396215820) (lf 13758931085) (lf 13758931085)) (node (lf 68726792478821) (lf 990869989521440782) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1163404) (lf 3178833) (lf 1163404) (lf 1163404)) (node (lf 516135) (lf 1117019164512288870) (lf 516135) (lf 516135)) (node (lf 14295802005) (lf 846775147242684452) (lf 14295802005) (lf 14295802005)) (node (lf 1007733) (lf 8781541973183208931348) (lf 1007733) (lf 1007733))) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 1080962877085319220) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569883) (lf 108863664291910) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 8191237164420267802660) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885984291) (lf 136352529350776) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 810743601981456430) (lf 1728707) (lf 1728707)) (node (lf 106993846205060452603936802) (lf 882782497342308364) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 17114800369) (lf 129754989428796) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1171591) (lf 3457321) (lf 1171591) (lf 1171591)) (node (lf 61026049810447) (lf 1135014320964337722) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040714439) (lf 990890333842407438) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590605) (lf 8117459183229922230286) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023591) (lf 94568604467230) (lf 2023591) (lf 2023591)) (node (lf 14967038151) (lf 103358119960618) (lf 14967038151) (lf 14967038151)) (node (lf 2023635) (lf 90170288537626) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186389) (lf 3473791) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472885) (lf 1008916278163537992) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053717709) (lf 135804450734160) (lf 139103053717709) (lf 139103053717709)) (node (lf 2072701) (lf 8707863092075386617892) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552483) (lf 1144021518340046878) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687899719) (lf 1008908582655885370) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426180) (lf 8781532961585907662860) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 1144052860462170336) (lf 122058944790596) (lf 1144052860462170336) (lf 1144052860462170336))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 999920069864292432) (lf 548871)) (node (lf 1368103) (lf 116561320181844) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1144039661221429348) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219110) (lf 8781713105571002810380) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 900812294652477572) (lf 3424567) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 434227) (lf 963886881576763476) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 999880487445356564) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 84672327663636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309060) (lf 3457381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 98967590502452) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 882808893070671932) (lf 16711950537) (lf 16711950537)) (node (lf 16712114405) (lf 8117459189826991996954) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375596055) (lf 878307490654584856) (lf 6375596055) (lf 6375596055)) (node (lf 8523341871) (lf 1135039057962696816) (lf 8523341871) (lf 8523341871)) (node (lf 105784551419033653416149022) (lf 14899142750) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980549821) (lf 1071965570347876394) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335443) (lf 3277077) (lf 130856782774366) (lf 1335443)) (node (lf 1333096278779019300) (lf 1008913530592428078) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695939) (lf 9372081019704308629600) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 8191048001141289992206) (lf 8255299691) (lf 8255299691))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 1035951072684589152) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 84667764465690) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8855513644349823500462) (lf 7305757411287486660628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 954858788983832622) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255168603) (lf 990899682174271556) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 846766893926006820) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552459918) (lf 107214464581684) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532541) (lf 8264925058224903012382) (lf 532541) (lf 532541)) (node (lf 6510338141) (lf 81373255860236) (lf 6510338141) (lf 6510338141)) (node (lf 17114816735) (lf 7305793462074738245692) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11074117765) (lf 3178785) (lf 11074117765) (lf 11074117765)) (node (lf 129754989961356) (lf 1116999922052169780) (lf 129754989961356) (lf 129754989961356)) (node (lf 1695823) (lf 666610818162524174) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868458) (lf 1071934784022069262) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5570207763) (lf 3293521) (lf 5570207763) (lf 5570207763)) (node (lf 1515699) (lf 1135039060579942512) (lf 1515699) (lf 1515699)) (node (lf 134705007206549) (lf 90165322604580) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007699) (lf 1062930883168305172) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426299748362) (lf 3539321) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1423205656064114740) (lf 954865386053599290) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 68725987057755) (lf 1112510067527876678) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523833403) (lf 8117459195324550135844) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 878294296917508126) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910847266882) (lf 954858790057574446) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15772475619) (lf 999876089398771724) (lf 15772475619) (lf 15772475619)) (node (lf 17114734785) (lf 108864805060676) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 10134610055) (lf 3260715) (lf 10134610055) (lf 10134610055)) (node (lf 104465350049934) (lf 1008913531800387648) (lf 104465350049934) (lf 104465350049934)) (node (lf 16040714383) (lf 16577052686) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368016167116) (lf 8781541969884674048014) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10182981044251920580612) (lf 3195229) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362543157) (lf 954849992890810398) (lf 4362543157) (lf 4362543157)) (node (lf 15101255893) (lf 108863664209962) (lf 15101255893) (lf 15101255893)) (node (lf 1859795) (lf 891797393312661530) (lf 1859795) (lf 1859795))) (node (node (lf 121508719730843) (lf 13087637515) (lf 121508719730843) (lf 121508719730843)) (node (lf 103915996946589) (lf 1026937273742819412) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298167940976811344028) (lf 1466448) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366109) (lf 882808885621522474) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905692565667) (lf 878304193193394216) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848834) (lf 1026926279700283456) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307497681093) (lf 108861046964236) (lf 130307497681093) (lf 130307497681093)) (node (lf 1144050660901912768) (lf 130855037943876) (lf 1144050660901912768) (lf 1144050660901912768))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 14898937936) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 126456924831846) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 7379562416274619760686) (lf 745551) (lf 745551)) (node (lf 131407143297191) (lf 6936642382528994508814) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 3440955) (lf 352267) (lf 352267)) (node (lf 1482931) (lf 1080980471888609364) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 1062947928283119636) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332567638062) (lf 7305649324896429572116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5838659603) (lf 3457383) (lf 5838659603) (lf 5838659603)) (node (lf 9150449853405299277976) (lf 116559776546900) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227720) (lf 990895278289027123) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549845) (lf 8781541976481743814682) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636696870927) (lf 1008913529116033048) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575583) (lf 1144052854287220860) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862871) (lf 15838666860) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 129749620490282) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 1116999921649516590) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794243) (lf 891789696731340812) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 6936714440123032567822) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3457353) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 1144037463741677664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 999883785980239898) (lf 14295916693) (lf 14295916693)) (node (lf 1974385) (lf 882786896194338836) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 3391859) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221082) (lf 1080959578550435886) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961242) (lf 13153894451) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693419988264583224) (lf 999889283538305060) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6510092319) (lf 109964250284104) (lf 6510092319) (lf 6510092319)) (node (lf 106115624304824) (lf 864785697729937448) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321437) (lf 8117261023746805940236) (lf 15101321437) (lf 15101321437)) (node (lf 17114587327) (lf 8117459208518689669180) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13221798021) (lf 3326241) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 900827140340645946) (lf 3154468903) (lf 3154468903)) (node (lf 5436465167) (lf 846775145766289422) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091627) (lf 103363622961166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3342675) (lf 10134659219) (lf 10134659219)) (node (lf 2023609) (lf 1144052856904466556) (lf 2023609) (lf 2023609)) (node (lf 52232641470535) (lf 1112510065246175268) (lf 52232641470535) (lf 52232641470535)) (node (lf 111830139851395718072385586) (lf 122055723565076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557187741) (lf 1116994972639232058) (lf 106115557187741) (lf 106115557187741)) (node (lf 1567305453124927572) (lf 16577511494) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16980599003) (lf 999889283538616356) (lf 16980599003) (lf 16980599003))) (node (node (lf 1351717) (lf 878307491057238046) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1116988376643207214) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7305757406889440149516) (lf 1876069) (lf 1876069)) (node (lf 16980582593) (lf 999906875724660804) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 1116999922857476160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 806234503185203220) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 1062927584633421838) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 3342685) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 1080950782457413662) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 120952453488682) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 10335109146) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730829) (lf 109964249595915) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 1008923974744932438) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 129754385449040) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 1071960072789655594) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692598437) (lf 963877533915988008) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 1080980470345105492) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081079461) (lf 999876089399083020) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 1062958370958999622) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 15972810832) (lf 1597573)) (node (lf 11745419427) (lf 138551552737404) (lf 11745419427) (lf 11745419427)) (node (lf 876611) (lf 9371900848231422787630) (lf 876611) (lf 876611)) (node (lf 1108016365720617126) (lf 8191020979543525720078) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1008923977362178134) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 98416625795098) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192058031) (lf 8707601874500905631764) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671562903) (lf 3244397) (lf 10671562903) (lf 10671562903)) (node (lf 67624059232299) (lf 126455381196902) (lf 67624059232299) (lf 67624059232299)) (node (lf 1117015867253129368) (lf 16577429564) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16443416757) (lf 1062934181703188506) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 1116999920173121560) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 954857689606422558) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194702) (lf 16577839214) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 1062970465587003434) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 878307492533633076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925259) (lf 1112510063635562508) (lf 1925259) (lf 1925259)) (node (lf 16846282987) (lf 846754799298101262) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892837519) (lf 3244363) (lf 13892837519) (lf 13892837519)) (node (lf 466995) (lf 1117018065000661092) (lf 466995) (lf 466995)) (node (lf 14832804037) (lf 16577151002) (lf 14832804037) (lf 14832804037)) (node (lf 7584194641) (lf 8781532965983954173972) (lf 7584194641) (lf 7584194641))) (node (node (lf 1253525) (lf 3539315) (lf 1253525) (lf 1253525)) (node (lf 1126004372998078618) (lf 837768497206870068) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853147) (lf 1062957276212330564) (lf 14832853147) (lf 14832853147)) (node (lf 2039993) (lf 103365099356196) (lf 2039993) (lf 2039993))) (node (node (lf 158336117375006) (lf 123158389817440) (lf 158336117375006) (lf 158336117375006)) (node (lf 680003) (lf 1026915284315570216) (lf 680003) (lf 680003)) (node (lf 1859683) (lf 738667310071709708) (lf 1859683) (lf 1859683)) (node (lf 17114833145) (lf 8781541995173441486908) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (node (lf 3154436111) (lf 1026927929907249210) (lf 3154436111) (lf 3154436111)) (node (lf 7449862223) (lf 891790799531458574) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091621) (lf 8191237152325639897102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3359063) (lf 14161207443) (lf 14161207443)) (node (lf 1564839) (lf 1026915283241828376) (lf 1564839) (lf 1564839)) (node (lf 12618104422856248573974) (lf 11006828580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007251) (lf 130851816718356) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 3359103) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021037) (lf 1008911880117026880) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890977949) (lf 1112519963132674118) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816699) (lf 8191345250811324891172) (lf 17114816699) (lf 17114816699))) (node (node (lf 10773348927599102173218) (lf 1008913529518686238) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670170696942895236) (lf 864790096044884020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 64328745918533) (lf 8117450174931155845132) (lf 64328745918533) (lf 64328745918533)) (node (lf 16712081633) (lf 8191345268403510935620) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 11342651527) (lf 3375413) (lf 11342651527) (lf 11342651527)) (node (lf 7583834159) (lf 963880284506996808) (lf 7583834159) (lf 7583834159)) (node (lf 1513271053890756686) (lf 882803943187972116) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856929839) (lf 8707863079980758712334) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516071190661) (lf 3318163) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639529) (lf 94569275555880) (lf 8120639529) (lf 8120639529)) (node (lf 14430052505) (lf 122057803939882) (lf 14430052505) (lf 14430052505)) (node (lf 8121131061) (lf 7305757414586021543962) (lf 8121131061) (lf 8121131061))) (node (node (lf 990895282651873420) (lf 138551552344075) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298010295745849426076) (lf 1117015863360159840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690001951) (lf 135805658841168) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599021) (lf 999906875724562474) (lf 16980599021) (lf 16980599021))) (node (node (lf 125906229502117) (lf 1116999921246863400) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1008923975818674262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820260004) (lf 8191345237617185357836) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326211) (lf 8707854103567829532742) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p43840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c8af8db31cda394c3278457124224ac479916f1cce248c47f88171dfe368c22584531cd214e41d7889f123e2504455891d12a621440c18415037606fc1a885ab08e241fc70d80eb01d220ec1e88e2b1cb605b425f856c9dff106c0524db3a2be060c22984191b663ee47de81a10c9e3bfc87580c51bad43ae20d841721e541fe29c844b02e616e48754db39b663c3e229900290a724ac4294db3a2be06840628db290eb21e4143483b875e115422b841b082e246c48e892112a2254c495884110a221e444f814d029606ec143828b06a20c6c18e80cd01a208441788269026a20ec43a4db3875e457c0c1841b083244fc83f864f22e636cc8a08f0ea0ff37c47ff85b320fd44fe20d8419229a36cc89f8f14a29b106c20c841722e6193c6f8914d014a3b1440b880f1022011c47f895112a62284420885106a2052c0dd829f019204bc8bac4c3021545ce20d8417123643cc4a88841029a0c746e4517192a623ba8b7c41722dd45a648a894912c9457e229900322d210648af91710c9d457e7ff85b322bd45c620b8921125623cc7fe916f8b6615628afd15f1ffd45a622a844f22d21ecc805516d8b7616928b5c31d0475459e29c87b322cd45a629c91678b7216928b2c09d01b242628b1c0670185458606c854502b9457e83f8df108ae0314736507f8836105c83f515da262233a8adc41922714566398872d0b512e9e398872d0b3d0fde5ce83f7174d455e16d86f10c354556119808ea2a701cc2138425081a42428a8c29f0411453e08383650215453689580cd21dd211e4958846a297130c0ba856ea2931ecc2d2478f8096023a3c1c7830f1e1bd28a3c06d081e0ff28a2c26f0d6943ce48d892312a223fc420881721e544e689c80a2a287131c08351418ee644fe3279051014944f6213842d22770a7414d8034a27341443275137825e06e40478229051544d63b3864ea2671cec37a513191fe21ea897c8d111ee11ec20b8556a1d300f4874512d80aa110c26683daa257024401c80a0a253084c81951278b661202892c039014e4144326512391fe248a350c447015d169e02b83de8b47169c21885a28d3710cc21d85a0866f1a8434d8440856f0a641ac82b9056e0cdc02981ed01b200d2890c04b08260f7a88fc7430e4a1a143d3511d852e03ec18382b8a21f0a64887511b8fd214143f65119838e413a462c8c50845445e45488c8a22b00f4889c0a308f6444640c88a311a1443e1ce8336a18b126c2b5495fa18a257a886c64f22172074884c9531239441e07e817aa20b027404d8397025206a2881c7c70a3d44062618178a1ff13ec2d4432985220ca287ec2d505a206a287dc96112bd43e62988199029543de066814aa1eb22c405150f3814200140a550f1903a22a64a988a8a1df052c876d057101d43a687480a0a1d7130c2b650e987a222c640c88a31161439e45a8941103d439647c8951118d438e04d80c69107252444150e181d60a92449c9611125437e0f982488e731c8c39c50dd874209ba86dc5c10bcd436610e861ca1af200415250d589ce1682869c4b30de909e610c8278a1a30e8c35750cf827e042a866c2df0469237e39186fd20921cdc444d0c511bd20164028888854b0a3c15250cb928a43264ac88daa183430409a50c7852e0d9c1818719057142c639790b0a18b25844a148679266219a861c2990ebe0cfa4a3c949128d4306401894c857b0a5c15e50bf8d4609ca85ec8671266252a440c29706060ae2400d0af128906be4008880835706ac17081aea17706f440890b992a62142400c801107204d285bc12f011d20ee4a4883aa16b239448bc933122d42ce2a98fe0926b256441c4809901224d436b50b18b921872857c9591101222e404888b059924464b08910a15b120c8329048a1571bb417550a98ea61bd2853c71d057520fe09682ea9007200c41f50a585321cb43af86f4a1470a5c15b42bb852e0aea850c13f011d0c9e1488326a13f026c04c80c6a13b18ac327427592c2237a139c27305be09d284dc1cf044d20be495882ea13314fc0ae42b5852e0ad25e1c2fb05ea2f0a84bc299066d425638b879e8c0f1cbc11085d10c35180630086dd0c0d424e38d85fca123139c1fd508f923e42364a088aa89bf1ca426f504380a2410a845c8751292223a1fec3c507f9422611185c90c35421e01d80a3210b0a14841c81112a621e211cc097047142064a888688ff3028c40987f911560f4a83fc0a520fb156483dc81520f324ac47950778776178c1e948718776178c02183d28ffb1ff443850758c6e1102839c8af10bf23fc42f50718a821bd2435c95310d541be13280b6a0db02dc829d05310d541ae2a28440a09f00ec82780a38122028a834c63104ba08e205bc093016d419e26d90658dae2384831c959126d22ce4a888b2a0c31aec326505f8c56193282ec86912a2203a82dc05f016d4166407881b92a2206a82bc95110814156421905392a62072828c92311fe205a827c1e1209b204c42ec94110b9412e2a987030ef124164838904a093120c26d50478e5e0874175504588de030a0fdc1eb03f600d2821c44707b9410639686a9207f088c3104c2585ea0bec612503d843a186a81dc4ed0242148281cc5c10bd140de0548180a06b02a412950338b82183a0fac1e703ea00d239ac7230e692b8617782f915c1) (q (ReplayFast.packedGroup 6 0x1ed413686b09ce70e5c73981b086770a641ce833aa20327a4505827b140921ee18e887aa1171bac31f861d0d693ee61db82d30c3939e614c833a9ce70b541db4c658dea464c1e48440926f214c0dd491d875e0a1a48ac949122921f6451887c84d3123437a40e981d211441348fc0913f24dc36b426981d211642288269202d21ee20d8417211509a6074826908a24072134c26910f603a422e84510832105c1d78c650306031473887730c9e247449089531256214444f88f306a20d342ad829f093639cc73b8e1d01d606ea73bc04d02ca03640864e7388ba11448804c65875e116c22e8451089e106420b8c651ce239e43b9864f124224ac44f88f3069a15642d587b30b4a15148804c65875e026422d8451083231942a28e771ce6193c48e892112a624ac43c889f069a0c640b18023235e411273bc3af089e106480a87730c9e24744908953125621e444f8287069a095418c80c30046058a632c3af08a210646328e7388a21dcc8084c658c9e2484495889f069a3e5418e8f1c95b300941034923804a080a134c87b01d21164228841b083209a48078df722824062134c87b01d21174228841b083209a46d28e71228239da134c0e908a211741d7845b089e3194074845110f611741d7845b0832105c56c8183034205fc13487730c9e246c48e8921124625444a9892b11fe2104428889f11e6205c7dc91ba84d335946b08df504d23c6256cc0e910f616ec56c4c638fca2c8256cc45108b6318c2279163049e09b41d78ad902fe15148a44ad996262b9c58d83b7036a0c3456c4c638836106480a91411bf921ee074845d08b21144631887b22d60314739516b8b6e318a880d1011c5921ee2d585b908ba1164228844f1ce60ebc8de8817102223fc4a9887b10a20a1c0df82550306458a880c31d1c89422e1a6814d20ae226a632cd751af237ec77f881711fe21ec143825522c6060c0d082691e3d318e074845b08ba1164228844f18c635d480c8d791cee40848b383af0306068478f82691bf6112c83f91951d9e1d9c875884112a23e5c44d916a84d30ebc20d84171dfe205c407881111fe25444a9887b10822144143828b029605340dd82110712034418e82fd059a422c1344c6381d2116c22e845908a2113c20c91010c9e246c49089511256210444f919b0132112c0628c6518c639cc73c853922ce0ebc0c1907f1c3a43ac1a68e2d063205b40b08571006203843c69196a37f43ac18e8ea2a3371064880864f124623fc40b80e908ba11448de919b1dfe36928dec45908a23bfc6fb519b81d21064880864f124623fc40b919b123625444208451089e106c20b91670306068477f8db5029a0c746e551bb8836105c77f8db521d6052c1a881bb1b56032414f812f0211466e22d84511dfe37f2880c0e908b6117422c8451089e1d9c880844b237639cc73c8539233546ee0629100a373116480b510181d211742288e7501d246e43b3845b08a2440422c8451202d440622785390ae215ac8ca91011bf946568ca81a122cd440622783af1dfe205c47f887b050e09548809162a37311742288e7508b2114480b84511bf2110c22d8451089e46e48b38183034211447ec841b082e00f4051880f12a2210478e814d063a3e528d8c7b3236146e6227841b082e0ebc77f8817101e23fc4a8887b10820a1c12a916303060684790814d063a3e628dbc557236b45c446451b3923a254c46451b18fda1f9c18783b7034e09b42d2843b0d6146be12a8286a32b026c8b381a7232903a60748fba9057254c41551ad85c20eda8d5d00308c239aa8d4c7ed0fce0c3c1db519981e220b64a0882ca31b2104787c951114d238e4a488e29ccb0864138433985320ce2074c0e90ece3c3c8c6918f23323fcc23080c51cc9469e0dd91a5908225444275199889614e42dc856b0ae205b406285b90a72113c73284631ff2459c3d991990b3d468e18a82eaa31b03a48c690090ee63ff28cfc7b322d94636787918d233d46862de8570a33f114c22b80c51cd1467646888579146215a8c6cf0f0896115422b80e90ece113c29c918d1cde16e48cdd1670f6615c42b5859f02da466609481a9072e46228cbd1930881465629c85b90f6615ac2cf8731091a13cc26087eb076e0b3c8c9844107921bd484b8764a32718fc31e86f4a32316dc2b8518d818a3c3e074841b08323c3c8c68ffd228240228c7cff70ee63fc28b1c09b22c546366f887731bd5462e1d781bea31313cc3f5518786060eda8c2c3c30096104c1ee5183830606fa880c1a1220145be10482ad05d53c3e7878ff508aa45bc0634f0f9e1e3fd28c0c9351ff2117c7f9493588aa114c80348db926a236a8b7d00b2302060c0d08f130836105c6f780a5101e2544420916f02994606227916681d303a47dd517f8bae0a7c105517d806211028bdc12f020d45e636e86eb0f3d45de3d986b0a2e71d6419c4db3888222ae1e486f481d336cc07488ab1cca096c7c348ab875e1064143887912a62474455516f863a3e2a8b5c31d069922764a9889ca2bf0c341db514d863a45341a6886912a2226a8a6c41b083245aa89fc2ad021543de840891aa1e704f417550eb8836105c87b4db3818a36ca7dcc49b0ab536ce0748de901d2106c20c80a5102e23fc49188ab8c9e3fda41dc921069a2066495889e882b228c40c40e98832) (ReplayFast.packedGroup 6 0x49c01a51e7908e208405a51e5819a052a8f1c81d016947863b38650817702ec8298238a3bf1c6c26951dd8e3618128edd18d225947660e38238a0d711ac83551d787b6475638d85fea3a7104c1ed51d180da00d28e7c5d703c1473612d91cb103a02da8e5c86b012618ac12d8835002a08e2836c25b20da40ca8e3d1c7047147264768556a38f21cc46251c5913e244a8e1c26704710fd635a85a30c1213541fa51c18a4a23128c7c46900e609540615173839e00d28b3c52b029925ae44c896aa2af193c2108558a28317cc2fd86f4a25b12941ea448b893e135c067848aa2531c3c2e485fea24b24b434a50f98936155a874c52b21ab03340a7509181b20572845c44300aa13341f050698a62029a824c46707f540ee2348073018540ce315825b04753fe63af839f06712586132905a92b306644998957801602d24a9c62504ca1a5a4a8c18321a9252600680ba92831b8c845493f812243a249ec09122491fe601e87f892771cc481d40a78072029a49cc3bb231d24d623791409267025487c49278e4e44a2487c465212108de04b8236847b025c11e490d8e4e40ca308c7270c21184e39386128c1f1c9c30743d187760f4211fc097047d08ee04b823a9213025c83443d587760f521e7c3bb079d0f4e1dd83d2865b0a4419644db8e52136a483c72920911cde391873689bb1ca426e47a98e4a1ea23d5c7250f551e9639287a48f4f1c943d343f5877a0fd2195c2910655054604a8150829302540a4414f812a053a0a6c09502990fbe1de83ee87e70ef41f9414b812a052a05cc09301710a8e14782a2854f0a3c15340b3812602ca05dc093017502d604980b487e30ef41f840a58122029247fc29922e523e67fc88bf88a224d2452c46b22cd035645280d48feb22943fa4899914a2262451c949117d0b364a482cc9017252440547ff91461ffa439c8a310e5218645188609097228c4254833914620ca412c8a3104920d64a98834802f254c00b485b92a6216a29bc9070a6d239e48388e691bb241c46e48b9920e22e2475c933121d22de49988b6913f256444f48d792b2255a46ac959121922564ac889480cb258403245c791fe171a450c8ff114122ee4a088ba823b250408e47f792821fda45ac9411169223e4a8888e901b254440647f392a21fca469c951124d230e4a888f88daf24fc36b48c1927a1b5a45fc9390dad22f649d86d68b8f24242e3453791d614da245c8d7091522ee46a848a911f234c24544239182108a446c8bf084520d645e8422904f230c211480d9176108a166c88f0599201e44682cc823b20d408e40d5904e0352032c80700c9202e40580648feb203403240178fea005a3ffc7ff002d1fee3fd80168fef1fdc00b47f38fe6005a82dc45d0126416a890c04b07b9447e1e191208d43026435050ef871e447a86cc72f21b1169e1e185a6a133027484c4bc385fe2f0a844c72f2111057e04e815e82b702740ad4161813a05820b1c09d02c510061e2840087f30f141fc504581364112061c09b01852b8617d8ae0867f0a6419f433d85320cf23dec72d0f79057604e815c89330f1c24c40af813202ba1edc3c307b5038e14e80e285730a5c15c461d8e5e187281fc72f207d188639786208c331cbc30c503d8e5e40f230dc72f0c35187e397861e87ff0f141ff43fb878a0fea2eac3c90ba90f861e183e087bf0f0c1ef43dd87860f720eac29b03a913b639884ec8dd31ba48ab5043878644b2495c3c3208523f649588fc814f024406690ef014d46fe23384409f7314f47dc51bd88ca43528ddc7670add24b647f892ca37302443159124a363012c22183c3097e104c1ed51af80a6081a8c7c03d0bc61fe2035c06900d60baa8c0c6250d2d418e847864c8143101401e847d1192466c050441b8ee61562106c41b041a3f027dec2cd0dae418c446420d81d2114435f8fbc840b083400e8204a2eb1c543cf516d876e4536181830d020942e60ce82ea9f7314ec37a441b883603a47dc91b91f723fd27fcd18108b2116c80d4fb988a2114c35f90049f1b1ff44244891854203c2421c2cd114a224220dc5bb083511d64a98842883711d43d9841b01d21adc22791b11f1a069c05e86b10d6618f431f872f0f3e1c347dc87ee9f1b113c074841b08ea1adc8d887b30b4a168c21d85430e621ac4355879f04d61b7430e4eff805e042a5f3c30b076d23be4b289470e6911d68d7847490f70704420d0b911dd11d620d80e90d6e113c7fc87b308ea463c1d7884122da060c0d091bc9083113c21d85450d623c3412a914d1f0d11d60748ff908361adc35f84751ffe0ebc2dd87b3089e105c8d887670ab223d447788ff12a62284428834d037e060c2d28f8d0a8a0c7478a441b818a106a408c59d0a31106e8dd8be701d21adc22785b922ce46c40c181a10ece11441d7841b1dfe36d443d8dca8837114440b880f102223fc4a8895311422104428834d06a206ec14f812f1e3a106c20b814b237e0324023917497cf46ec12785b9089e03a48b381a103061adc8d887670f020cec8de86bf08ea3c547c6831d17cd46f67868f87075e21ea8ddc0e91ff246be228845b203d3fe67fc8ff708aa40327fcc6bb0d7e3fe28cdc953102146561e38440a2c302748b048f391e624ac456516b8ee6193a787cedd094a3fb2434cf0f10d145268418286a283))) (q (ReplayFast.packedGroup 6 0x4ede12d8f38a76b41e42ae53b380be0fc29d8c52b23c94ebe479855aa75b1dcc79f53ab84ce3db29d4c84b11ed4e9e1e888f30aad4e96888847ea74701340288e9d24323d229d0c0b524da060c8b08f64a73f10149a2539d918e11ea9cdc13d055604129ccc00101694e5e315823ca37700f4051919b1192204c846842907a2120423e849b0b5646ec8ad53958c563ce29c9d11707a1426601e80a291ff0064011853f02da058484c80af0ae20e741af88fea723219c45e538f8822023c28083faa71b38f4062938b8146370a0d7c1af054d4e26109822e8cf31bec39a46718ce210ac33c53878d3e088c30d5385843208d29c1c54502bd1d5e01a913b043e0baa3aac7550eae1102942c055081a4a129c0c0bd03614dfe1c787a6a6fb097411d537b880a11ea9bcc3931cf14dde3a187a6a6eb1c0c17c834921c14dce1b9911c8677055419d53718832232c23e536f88ae11f49a580b6a6db18dc33a536b8a7211ac22053698002028a9b3d33726894d062de9340a6cb072c10a8238a6c74714493488590ce221296fd2df21214d8629f856ca6bf10ec2b6535d8b7247aa9adc04d02e602ba9acc4b326af130492253558a8a4d4e0b29090a3d711ac8f553518a56155a908c091038e48429a7c7f710254d3621d866e8997232423d44b98c7618e426584b90de94d2e41288d0a693203446351e3819a478a9a3c18701694d162d9847a90c3218449253438f66168a9a0c7910ad507860e381e0a67f22d4465533da36a157299dc46d0b414ce6467847ca66f444405153358a5620d2999c28501724cc640d8876a2ab04f48aa532f88c2064c05c532d84b6206c840906f232f003497a5077878a465a434c04310d241da995c81b260d4ca6011808ea64f15140d8532583fe0422836c45d20d94c8e31b86b0a64306848b0531f886202fc84853018e3a4c0298ec233046207d498dc0d705d544968928826a6330ce43b08440a47748ec2c753178eb239e298ac12f02154c4e83981e0a47b116c91e53118b921bd2978c47510d64bc40a5530f8a86150496a530d8c5619348918826a617010c2f183d4a61318ac406530780be117405a530589d60fea981c5af23f606f424d917aa60307fc85152ff8c5620d297ec4c725914bee2c784d507f5465e2339196a5f3099405c52f784b64bd63158238a4b7058492d815ca5e701b41e28411121d4bc60088238a0df118c83752ef894a486447991faa5db0bd439b52eb84ce416a974c2e504e14b9e2e78400a5cb15c42b687170eaa1bd2971c0cd25294b86201890ea5bf0e740b052198082486296ec8c30b1d4b6e46b8776a5b315242a392d4a5af18f48ff52d58bde17d437a52d3a3f64b4693692cf904a23da966d27701714b2e25f92c9881a0f6a8f1c095077a017c0c3801723c54b1e11085d103a94b162f19060a58716dc2b550618c4a4182950c04b0786111489083db0bde480495091fea583050c09d82ea9b671e149228db2a57f14ac94a85af20ae472295ec18b014d4aee38a85fea57314c495bc45f10194ad683c8556a567126437a52b1860e0ae2419c83311ed4abe1e68a70a55b00bc0648209053e03b2955c4d91f794aa6135826d05d54a9e0c581bea54b06940d382eaa547126c8fdc5af23f54a862a48440a53f05a494ec0d902c14a6e22081610ec20ce2128c25116294a660f88034a52f0ca444cc8990dad4a560c5853102954a4e2de856aa27f050489f529184da458a947c631047142e60cf90b8a51b14cc29a928b895a237646e88c0a5134914220528780aa4a1622284c707b54a0e8a09120a50314ac0c391e7029549fe0128208a4fb464c8355275828249d293dc62b047a41740525279a0a602e292ac3c524a949de4298820a143011c8505275826e0baa939c07705d549b6230926ca4e3061c87580b4a4df0334077526d832602d2935c0d924d3011c933c4c3027e041a932c4e10931498e02f845d030e416405a5261897e0f6a92fc63720d70274835525d8ae6058492dc39d11fd49662fc908aa3c3175c8f047fb8ffa1fea191c323064a3ef292bc44d048a013c05752558c6e46fa458c8b12259494e0519251905e2052927d05920b5493623081990171492e04e80d9020a49260f48034a48f041438f8106a48b18ec31c86f4a46f112491b5243820a041c38f90a2a483080c10385f70571470e31881c7238548fe7dc86f50c76110291ec631106948ee41a88faa4730f0c2228440a46f1e4433b514380aa450a90ec445243948ae230922aa46b036c24c5233805e081a8d7d1af0571043e1f990e720b50426087801b021148c62a386f4a32b112433787970f0a3ee48ca86f4a45f0e6c47f522d894a24fa915c199016948a61ee83db088217bc2fa848f0a861bd2913c313046948963c586f4a4471124910c7910cdd487e222840f243b17e4890521b8076071c051905d1211486625283d0a42f481490ac81d2427466c05252118fe647da907c3050e3e0ae2906c7670cdd482e02b85f907c1416682c80a2a4130e7c3af87bca40f172430d45e98bd223ac45e520584b6416a901d05d0471480631d863923ff12d426286f4a3fb14ac0a751fb8a4a155a8fcc415014547de40780a2a3eb175c20183d2a3e722cc1f951f18096131c8e951efa336028a8edd1db23c947b600680b2a3d71ecc2cf51e98246) (q (ReplayFast.packedGroup 6 0x4074a1ac405201150ce29c84650b3d50c602883e0a85f04fc290542d9276145aa15c02f003a042a77fc0531dfe082aa14c0a9049d509e24184aca84b214ca11c8cd08f546fe1e291bea84301cca0fc46907f550761e68feca837076c1a8517da2fa0582a0cc4550d7a11f2a0bc801054d50568408236a8274cfc23e541180a6042ca07c02f0411503602583e0a81711749d9540988ae11eaa03c79d0f3617f2a02c1750211500e37e873697e338f473085e31d052fae2258177015d2f968a0805707c12f8e5888b0f06862c4a5efc0cd00724fcc0a74bdd97ba2fc45f1834317d52f765ee8be5068e2f7a5eec34506922f72986c097261950066b984051aad4fc608093f0a7ff115c05b53fd8f2a15ba4acd057103611844ac53fba336232423e53f98d864db29fbd24d20aa207400291eea7eb049401a53f3908e205405153f18e3e0aea9f7cecd080a3b0a9f6cdc30bc6382a9f5c74326ee1de49f4c8d712c54f9e40d93e588ae02e29f1c04107a14f8623e804127254f7e5908b1d0c922c929eec43b08521b0c33753db8dfe4bb29ecc80512b94f5e4498954a7ab00f49e9d0f507a14f46228847ca7931cbc39686aaa673014c08247f987761fe2878d0f120b54c6e14380e922624ce2909c0cd20ab4934499d0551265454e0298109020e0a5c98d464380d6023a128c2511e92110c7ac8f610b664f247b286432426232423f845708a238f48a98f50a79f126c9e5521384a2484c7a4464384a23d247ac84450c854f36312845510194f2e240864d0806175c1ef5213888e484c6e153c984a23d247ac84471b8611147b5845312a202922c9c18309aa164a9dec8f727771054052425184a23d629cac6bb0c9d4e360c185a0a607255c0a552e18a56052a946d12b20f741ec2ab4251885209442d585b30b623d847b2844b1b864a3496e845508a23db49dd8f50a5bb02440508566a51b1124321c6bf1ed509469468e9d0c864b747b082511ea245ee9cf84050ac72324454921884a3190c9468e9d25ba3d849e48f6522f60944773806d251a3a74252842725c2370c226816b1ed63cfc3b985630ab94b861dd92e124594b76321928d1d3a11242258f6b1b8644ac4a8d19b1192191e35f847e8c870944773845708a6115471e8f651eda068432188a51ec1190e22b8417251a3a7402084a50aae23dc20a938c84a34a3474e84270c86105c22b845308a238f47b28f5100e609447b084a50aae158e478908d25c24862128c429084a112c12885631b8625440534643a51a3a7496e8f650c8614ac7b0844b1b8644ac8cd88c926f6159a321d2dd1eca191c9468e9d028a025402083bb26063d840bd84a5089a155c7b588ed11e241e4406908d119a44b4321847ea6070254224844b1ed6370c895880f272a203296ed28d1d3a4f24298818b1ec2029c2258dc2a51b10949468403080a3d44979806d1eca0fec22984d526063d84225825102d2370c77390990b6214c40c592dd101d4c0e94684051ea24bcc7b284530a4a16b4981928d080a3d449798f650b5a1494201813f008e01b40478229084a0fec26a845310f223ec2c7818322f6064c0c58e3d1dce030c0b382551e7e4e861d78282a51b4a342288f5108aa3db42298f65085216ec9dd528da7423d94323928d1192466c8b890991b861134225817102ca3dac7b08f3f1dce16cc3b993ad8a561562946d3a11eca191c07283bb19be336c9a2847d1ec2112422581691ed6370c7738091127e426420a87f90e0e1764321928d11894e869d08f610896370c265d3bd0b62132a9d0d3450b6614944649303a33645c48bd90990ab2370c2268171275a3daa8bdc6471eca4f2474e93a11dce4c0c8bd9344a607191c7b293c91d3a4e84773818b0a4a16cc2128403080a3d44023806d07f613542c788fb120245c423a8857252a032498153c98a4a16cc21284a525de155c201840511da23dc7a888c3082a01b484c83fb1b8613542c793c7818a064c71e53a18c8e3d941dd8429084a424406c8161073a4f1c9a288c9233642649d08dc2a78f337420184051ea2011c09f806d011e04141fd83fd060a4f1627590468c8f191c9e1c4050acd4e8e292845310694e86292844d1ed64bfe79c91bb812e4bfa8bdc8c91152486474e88d110ae11d48b8919b0b5e42640c591fb252a370c0de849b01924e8c8bd464784a23d849a288c922e2466c2d983cb077642646e1844d1ed618048dd8ee7012a14ac41a85590c8e16ec5bd51bb84a23d849a288c91152486474e88c710364c8471e93a10aeb017c2b3d2f31ea109467ac842904a2114c22a84511eca3db47a885b92775094622484430c023d247b58f59085246ec20184051ea216f403692f304a23d943ca914b0ade3a7426085750b6223242b351bb88863d242258dc308923dac7ac86bf23754f0627983faa773204c8cd908d11920f4423d849b0b5615ba128c44b08863d247ac93b91ea2101412853bf80be0fca9dcc44b1b86110c7a4803d1ed6028c8cd88c90c023d64213806d121e3d9422985b10acf11ec23f8b7b0c920f345c0856716d915d61dd919b0aea15c4225912b1b8515d66708cdd0862148c29f8fb907fa3b9c30a809527723db22b7c56f085215d29dec03d23dd4eee27391eaa3db096c143887910ee21ac40d91ed25e94ee63128834a733466c40d93990145) (ReplayFast.packedGroup 6 0x561600f80330405557614a82912ab9560e23680c2ab0303640b1557f884a10cc33b557d8e3a428aabdc6db0dd6180aabcc73102520baaabbc37902aa0e02abac8d3118d55ce38a8602aae35534634556f8bae55b63b386708d171064345531380864c4a0d7c2f3035d484601d9210a3c711748f151db8082476a925c0532495137e37f84dea4f3099c93c48ff889623fa9cfc451273d4e3e036938ea0db017c836523d812e48f2245c3bd0915254e35d895290030bd4400441d802a1072ab5c6fb0e6d55a6023939aa7030c4c9c2522d87424e02447c3bb2459171e1e085c681ab0a5406a43bf877e223a45dc3bf117544b6020912ca907011ca4154f985ea53e2a42c0492909559e1c394eca77f11749df54db871a536aa3ac6ff28e949962a09264a5fb015497e5063a0c60f4a9adc44b26b552de22594b6a98b0d94a6254f786ce53daa1ec051287950c62239430a7e30c1c9f853738e324dcaab2c4330ce95536aa68d00aa9f00f4aa75563aabe11f2a60c449298146be8d78204aac314fc8df505da0ba08f2aafd11707a549ae0b4926aaabb42648768148a33300f414a828f23324262aa6c03d2a9a4174051555b8d761a52aa7c0a3102e217caa755598a4a163a345c5250b5a19fc345947b21ca1642aabc71d0bf9555611490a0a3fb42648768295052247f29a7c295052600f49a79098a1a34344355503d8b9240f2aa9c4112141554601e8295051e44ac2529198a913014ca4448b1807a22c4895554f85260a3c01d81e2aa9b0a44149825b046d46668cc8812aa9716cc2ab46a180a21a828b2c16922c955262079120aa8f0a4414783af0695494e14a828f0072494a2b1c56326894b0e29c92c2aa8b14fc0b78572aa8716bcaa0c525251954fe960808ea4cf04fc933553da9aa5292a9dc8c908f154e62328440aa6f231c40d88c910d6096ca9ad197290154ce07a8034aa63114c2d6847aaa3b114ca8e552f8a4a1562a96c80912aa1de2a95c44111570f1c455525d889605cc06c853f24ba4d4aa94c4830e964a2aa93c80912a954961228676aa47115435c847caa430ef429284591019508e2ab845320f2508aa8fc46125f5482e222920aa593012c96452cb88864b2a9b0c44b26c14c4e98983d2aa3b16c423d551b80a212fca1e5085832611842d7852521094bb622b9344a45f0134057496b8a4a4ada1afc35f245d137e08a92ed1112137a359c38d0e9e0c9c4b587a68d5b1acc21986ac900353e440093daaa331134057545b8b5a4f34476945aaa2f03640ad5173878a01dc8b9551589d216821ecc3d90bfa112426955138e921de2a88c7010e9219243bb550f8e120a92a86c57f287d542e38f81012561542610a86831219541e37d950585fe1cdaa81c3012805540617d8738a9a30e34a6854ff873609baa7ec6f90e6d53ee38282a4a9f31bfc15154f7860653d638c90a2a9e703ec0bc54f1a1f64ddaa77c749065153b63a187a8a9d70e6c19f54e984b60a1aa73d08120ae08ec11b84210022053aa72c7370ef2538e46b8944a4f3118c93c91c2a09b028c82681e2a9c31e14a3f54df8a56052c87680a4a9bb1e542b854db8e9e1ea2a6cc3050e3a07e415d54d7a7a2535688880a4a9a7175c3fc54d18e9e16043d454cf80b6017416654cd86120ae2a65c3090e26428aa64c3710ae50d3e051834f298f206440a54c58e3e040c44054c3a1f6218aa60c79d0ce9494e92980eca1070a2c84180a4a10b42142c754bf904a2402a45c52b063a522c7c6937ca4cf011c9949266a97b02e49988286a2bb457414354bb8b561692a5cc28505ee0a1aa5bc177294152d60b680aea967071c48454b18076028aa57c79b0de952b60398034a95713ac30b82eaa953096ca4093310509528602794a0a94f1bd48c983c926d552962d9847ea94710e435a54a1848202ba9bec63126f9527e18382b4a2ab01248aa543389ce50caa4ec12f038146d68da8558a93710e401a5349a69211e2a4cc05b031a02d2a4bc71322392b6600c8ad8a92b009430383fca9271a54a48c873125d523e03683fca91b172430c50859202209405a48498a56061c0a6441fa10a029220ec41d0026107ca45831d10921ff411e548b863a053a059c187037e21444278475103602e405984170016052aa44c2af0405521e0b39320a90b08c40e78202a907035c09b810aa903096c05b547f8bee17c437a547da74a44aaa3dc5ad28f3114c23f547780960f7aa3ac2f5054d0e2e148838b108551ce10994718b821842a37c46f00e618541fe546d88aa1ae423f517d813a1524199917ca8d700c40b0538d88ba4e32a34c45508f9519e312862f0bd151964b287a8a8c7081c10281d105621bd2211c0950c560c742118827108e1ff40a78011272d51861d7828aa8bf011422391d2a8bb16bca2dc5250835516635f862b08fe515e8d9864ca8ab00f41e853b38b8218a48e2890ca5f71494461881b0b5e49b40c9805925f54e36459881b00be4ecc05a84d527194d969b2890ca8a7112421d86570ae551462ac944fa3f223daa26c0e1093141ee83d80a2921f0f14206890ea89701cca24c3c5121d511e3c98670a88b41ec05254438a724d062249340a88309fc0df543f8232241a258c5530e0612c2939c7430f4901d603a9272a87b111c1ed543b807250e6051911127a14d860b69360a86f)))) (q (q (ReplayFast.packedGroup 6 0x21da60ac3af063a3052aa8c0d902ca041aaa7c0d902ce4ce2aa6c4a523f5551e0b695458a7e057aa2bc4ef0ae548ee29285af2475514e225816d289f16f494c4c85812a32129c8ccf121ee4b12892c5452b0124be12e80970c4a1aec1dd845f224a1a54296852f125224bc884886b10fa4b14326890929720a142ef85d903964e4411754498bc61932a20c25d0d294ee60e182068b27164c23493b88b27164c9dc541f872e0eda9f6c39d02b206b29dcd2b9080a03146f7532183ae03146e88e0b27da4bcc9dc52b782ca545a2c9d2b7080601cc1fe860907f60eec06292b91ba2382c6238c4325e6025c35f862b1c0a51e499084530b622324463867b0c2a2034a2c93a3118614b429783cd0bbe1764700889f12c6507c9c385930b7a4dfc5e8541f980a13bc5fb53b98d7e18ac702945728f14d3e2d7945d1082462a9a6c44b2ac14c866fc8e0d1ba2382c97986bb08aa09743188e050d2a55d4a3c52b787764adc1a080c5257237447058c4718864bcc04b86bf0c56381422985b128f2516446485df0bb244249d188350c9e14b4297952ca57303146fc479ba53215b43cd8fb8a56f0314127529fa5321e347dc52998ae215bc2608fb8a51f14fc94f523f8136019c024913aa4673c649718ec8a463080494c520d803648ca8fec2970536082a8ccc1812b0205fa893c03d289e4eb288bc429087619d287ac72f0e6201cc20050c5889219c4a298676a0bb48648c693b09a4310147fe4d1b9ec2129474e4d19a66e11f2689c59b0b3a146a680c06f034a13a409cc0d7027204b267ec72f080133c60e3928e99db112491f459380e60fec2c9903a99cf1124337843b0ad5333e2248791269a4d0265cc4252ac932beaaf951c994b3e5480f8f1d0c624ae264ecef125c63e4a647c453190b14c44064c818a4a18c495b4c7d88aa11448004c798a56149478d4c238a62062c0a6484d8ab2157420b83cd08f5202e14b829906fd1b4614e829902c11b2e22a8ede80cb0194ab842c5880a11f215fc6232419019603282be833710149e8406583361e740328449052a0a4401e80a3101e415c1628c8f08321084311814f197205bc01e80a323362324409908d0f3a112429f95450ae2126c2d583d50bae19bc35b847f1ad90b1601e80a3101e415c14a8291051e33c41628c9d2aba4a540a78cfd082e1b2c20292f319d91b2e8cd88c9277211ec1b7835d06d206dc61142c5807a0eec0488293052a028c40787f300b214fc0b795450ae2126c9ea8403080a33b4277941e8337066c893884d007a0eec0488293052a028c40787f300b2466c464881510a6205c45087fd058a323c20c954705220a4c11b8c790b6652940c19440858b445c673419b9b0255343208d6d007a028c8cd88c9077602441498295101e1fcc1a082c50da20b0c365819b273e202c4ad877691d3126ca22406580ca55c23fac5ab21891b5605194c70695165606c816700a60abc086434f8a9248c2032c065057f00f415f8d1a80cb01941a782950522165484c880f20ae32e40a78421191e34022cac5d70f3a112401e954509360b0687a83d480cb0d3c16091272132205c450954700c90b061a78341058201946b091fd195d01962eb803d0146204c84683d50ff202441dd934f2a9a0b141618641080a202c032895b11b21654aa88d808b2b1b5436886cb095a1ddc0cd42c1869e175c14782c11ac2553caa88ccf190a0abc0b38b0e8583175caa686d5058a0a5436882c305820a44149803d0776024484c8817101e204c3fe88c30fe6423402c83d3080a202c3fa896511d213746808c8f121208dc20c84211b36095423780c3030606846c587a70b2931e61488293121208dc6408d20869f417463c834f0d6e00f463e82bf1f8131f601e8c7d057e0a54148803d07760244652955d01464d3c0c5880f2336016468c90571192053c20b847d0142100ca248d1298fb00f429f9321057e31f48cc849b26814c8601e816926420afc01e8d19266e51e62d89478a0bb31e482e91279f82445e84c94c72a8d417663c884d23fa5534ac59099102e228482e95471949417663c9099102e1ff4898834f0ece55fc35b8291052656340d0916304aa08dc14383af19cd35a61e88d09a22e1202640c255208931e61a78c8108921e7433b862318f2323c6784c798c6e188c35b8d6920ba323c63c8d09224e3272929c1b508fd449eaae9253225611540da93a4a0bb05d426194529ad31e7422495450936130c647919918f1323e1488293007a41740514c81869e32046b091fd2aa242646578c85102e20540b387fd10a641e49908d690b5e14948fd855909361d9c6478cb7885232ae21d8676991f03640b38291052642440c18cf1037a06fc11b812f04f6041c0428afe99031adc1dd80911b0247f4640958f21324d3c8cd805911924e7ca3d91271956564465b4c81aaa20eec048909923364d3c4648059273e51ec8938c81191e56462019448ab1f059c990958d85220a4c84c881723361ff446494a528f6106411e8cfc9a2f2324a3d434faa9a19c43b394471a2e562c7e08291051e00f41a7558b8336213268bc7910ce1213601e8d17057f551ca6380a2833755448fe82c5057e0b0c16083bb012242642d9881523364d3c4299079119215649cf8525101601944268837033604d40de558990e62342ac3d3a50145) (q (ReplayFast.packedGroup 6 0x1b2c78b84a117be549ea8987492a4d43ae2d58ffd21d615bc0b78f12a1d716ac229844f20063ff429c914b233e3b0c0c190ea8143051c01e96410142403499b941881435904ae481470122374c0505641a012051cb219641028d590e22884cb899640b2b20c46f007a1144b1f86b70f6616ec0519115101e16cc45990290a7222942cf80bd09aa1ab430483eeac7f114404880a0a3b714ac8ed563d85560422b1dd5af1f2158e622f8c84ac6f0c749be563589920acc08553a9ac564ea49d856338c4a1a52b18d2192c5f23ccb15562d89aa060caac562b8a5658a62528556ac4f0ab4084553ba37654eab12c7310e5a168ab11c1f30211588612e8631038e471ab0fc8c92a61587604b9308ac3746ec6e854678c5a519ab0cc431084a542c9b9856aac2f542c15c87190add4a2e395851ea34b0f4c8478650a2a3070c8a84c23ac0e469425640d3a52a308c19080d3251521ee2d7887b28b958569778ecca34f062c8d392e2ac27189422d880cac23189422d8834a0cf128c24e9066ac0712dcb0155b3898656ca89ac44b02da14fc89a85728a6f14dc46054a78f021e34a53560f812e18aca9053b5a43212949da88acac1b15acb05c4f30fcd582630b8400ac0f0c74611560581b206b2b01c0db24c957ae89a95eaac031afca3055ffa0fe40baafec1d10ba957ee26a95609903025c64055f9875e57a2afbc25d2ab957d61148208abe713848f555bdab7a462aaf8c31d1695509e2d884ac91bb120c46e9426abdf189432751578ee6455aaf6c5ab231557ae22581730ae557a612e8286a53b059494e55e7aa0e579648b894a9c1f1afc7074c8f812a323a485d039121a24444855315837a032498a4147818a051aaf1c8091285051e62480c5028d578635d901eabbf56bc457486990d24c82aeec5e32b5d24be09e892eabb7073c10455d986de08220a3c1471bf1575e21091e4abab563c23c52e985c24ba2ae9d08125e957461a48800ab9f037401a50638086178c83150bda17a08baae6c29705360822ae5c5b32045051e0628146ab931154228900c826f011c09b80d7020d501609e82ab2809571e00083f0828f051c7054257846608c4175411d84ae096440340cb8196018409884d9023957163158c84ab87059c0b055b9840e0824157824ea7db239c48353719116218c11751f38f421fa2497c2ad2671164e463800123e5051e49781470b261afc6e18def10e2114484688cb0589048e09193eca16f0abca4144ad8316462a0a3c6bf125e164c6f78451058a232446788c711a224b44598857216e09549b881470b5616c42d98e051c0211b429c88a50b4a38343d09180828f012412a8dd122620a1c1d78dd9050a08a443591091886311c0eb83bb012e18ac82f84ad25ea08ec41a85d703860c640a38523040e08246dc836f02bd4dc605e90b7925e37bc22886bf058a234442b88c71166233c49688c900ce164c1dd937122c641142368e0d1c0a18942d890b71ba2097491e85850d2d4dc66f784510d7e0b144688857118e22cc46488cf03ae4dc42d585b10b66381470081a10a7236e46e880951c0a114435f82c5118e22cc464886b2212233c6218c47077618ac82f95b92b52193c41a85df0bb247ac3a3853309aa227c1f7891326c94dc60c190b79886311c0eb8dd1095b24b4454886b08ea44241dd80970c56417c41a864f095a0974ad489090d2e00342c183f091b308a485b44ad8e8e17642ef84ad07a200041f883f3091312248e29364895b1d1c2a88485113e228c404891311c2225c46c9365095a0fcc1f7800d00c24bd49cb84db04b24b8c8c58328925f031449753218c564762707c8710086178c846937120c524be49793211b8524be062892e9c0f14ac2114dd38d7a40c26ddc39b04e124be497846900ce164c20892f307f60ff470384d50c12114c2d8951d119e231c49688c32ac236ecae08e0f0d7a374ca20c63128815706234806708220ff430b83fb09d60f1491f80492522023c11990472172568aadfc59d0fd5560602482332b0156f61438183231d56ee0178202ab73383422a95a8ab670abca0255a384da40ea497c92f119e568a497d5b31ba21044234806707fa1824979892eab6f56d481d8397074a1faaadac3a3072a1faa497cc47188638144978e0cab673744234806708220ff430b913122460f1491f804925e61afc1dd80970c56417c3278c4718863814ad185df0bb2114c46488c7190a20349d18db90a5a14bc9488809011e2554ad8c22928c21de287ac46921e956be891862b2b4e417aad6cf59258a407aad5c5af202156a635d8625125a44c4891825d0c9e1a5c34a8285050e52e4ab394c32711569e3fe885f03c209f48ec55a5880a37baad1d2f30d7e51e470254c98b5213ec2d2483b9076193a92ece7702ca112c29f935b29924972ad0c01101e1514ea2985bd0f021e348699360ab3f130c92e54b5889652d2acec26d04d64b02ab8c62b2ae1566ea9088ed28b956660b785bd27f9565e29285af094a4722acac5df2a59564e85c80bd2135564604a852b294a563e9e688c6ab1b16dc225853902ee15b2a5dc625119224a4a3686970f4252eaab8d5712891562e0b6853f0ae54a460a192c121724a42ac0c2ad04054e4612e9390aae343dc8ec5565863a4df47c68c22aac3062c298858eaabb0ebc18e828729ce) (ReplayFast.packedGroup 6 0x205c891880f01220eec0eb8c2f203e23e47fa8d711ada3b3483096131aba21942ef85d90a5a20240dd80f310fe0ec41d782a2985f04fc097803d0146205483c88531026423440790570af614de1ea849b1d9a4b8caa681bb1e3a40441d785368af711bc02481d7027e04bc01e80a3102620b440790570bae35cc6b78ecd25c6219478e80f325220a7c11895da81a715dc0a3803d014620544298817125a44c4891880f00ce028404883bb185e407cad688f91fea35cc6b78d711ada189435d90612c263574a909395190a177c2ec852d20223c7444f880912aa363c8b28ecd04c256c40694261832a063c2c2857b0d2e098440383b122b704cc0e04d8f80ce060c0ce819f04ae034a617c147007a028c409908d102e1ff440780670142027c04883bb1b1e012461790451fea35cc6b7825504da11647ca862b04765484642880d0632404478e852302c6057c06e816f04ae093c04791f52419363e0a3803d0146205c0508d8ea297178c7ac4c2f807a028c409908d101e019c1dd8049185e0f4c201808f046208cc8a58ff51f2a1164ae2514b9ade35cc85c8f1c985f060c01e80a3101e019c1dd8ff51ae635bc22c80d3046208cc85c8f1d190a240e3158f9481a735b46b885d90bbe175c02481d7007a028c40a9079102642344079057102e2284047840328aa126c4328ecd28220a7c1578fc1075e51741a5901101a60c649478f1c90cb126c6b68d710bb2177c01e80a3102a41e4429880f20ae205c450913125c655342508f1d202256647e083af10ca06ec14380eb0c920d42432c3af037604cc07583510c921dac145889f042221941174471828e132c05084711fea35cc80b8d6f08da458c12a8c2f203e09b413592c1120530be01e80a3102e24b489891230c4a1aec22d92c50d2e4e54a5c82870d2a0a14ab3860d298608ba481c25508da051c01e80a31026423440b87fd00ce028404f826d04d63e5499092f51eb2070c0248c2f011e100c1e985d72b72240c7664c2f9ade35cc12b893f89d216ec9a14903809235bc6b9809f011e100c44787f92022175c2db85390412081ca8a824f05530aa41754471828e00f426580a3102a214c409882d101e415c40b91230142060c49f812f027e405c76681a11e3a06f40dd91e52762033429a8533075e108407785b5120611c480f939511ae412a238d011007a028c40a885303760ebc7e0879508420e9c0de85ab1ada35c480b8813105a205c8918c2f08e21ecc35b87ec927f051c26580a1127e00f405188172246407c7fa845b258a56a47ca493f828e028449f803d0146205c6b990171ade06940d382571b1d24fe0a3803d0146204c84680670142027c1dd914b1ae6405c6b78ecd034a069c02390a1080621c449f87f91eb2126c2eb9411055a0bac0e795b8a297060c01e80a3101e415c40b8067202e068478e91e50a6614ac29a90110b6e30bc201808f0092363e7ac95dd1f2930be8088d6d1ae2405c33d803d0146205442983bb127e1fe425485d9113e20244b1890312aa363c1d783ab1f821eac3bc85b50f2a1ecc6174d8f8b6a06fa6aec62f0a5e20326adc4ed0a2d2f7e29f81628a6f56647e044cb81424072238c03d0c9a14dc32740a197be028420184710d7e4bcc816847308ee1adc0a3803d0796132c6e94c7d8e2a1812265c46900ce0fec27184d507fa43d4a3786171b2a132c051880f102a230c83c95611e5657049488c7d0b7a13bc81491fb0a4a1564787858d0ece011c85080d90f4208d408583030fd131f66ca8521093647ec81484c10dea1eb43c087e697bf11c435f8c7c95c7257c3d3493d88aa58ca238c14715c624f423892f3007a028c8cd88c9102e51e47b285e32b5e3e8a238c147007a2b8c051919b119251e449e81d725e6205c238902f08aa56a47d14471828e00f457180a323362324a3c80a1127a4bcc6c58d8f009211a4201806707f6135487a881520f2204c40b9131224602441dd95c11f463c94315909d20be1c042eb83cd0bb2356c7e28d5d082e11c42ab902321d62f7c76b50eb827e56ca5efc0cd17be22eca934d5da336232440794a5101a14d4299952c9ab7027c1a09461063a093c11493b924f514de3808747079a176407780cf019a14da49ec147007a2b8c05188170142101449e8f510bc656bc7c5493d880a00f4051919b119251e4801846d1aae354c0338813105a205c8988403009224f48b182551ab60a1422a8229201656740474d5b91921014a528d210a722294a5d900a927b01246ab8d5300ce100c01e8183034a06840d38f1304ae42840478ec3025e033405380ef08420f3449e4c7da86a0282571c0a1080a051c01e80a32336232480492f328f240b2265c4e309d611a403984fd0e7e1cec1fe91930c2e120649a82ea841b0c0c17540a181424bcc0a3803d013e083435f893901461fe49ea88172336177c24d91311192506423e848122b6114c2a9902f0ece16ac35f84690822019c1fd84eb25e643d47b28d8d20460124ae0856f099608a412b80892c020a2c1c187b503724fac57144cb88220ff430b90a1271e023c0bc92c107661ed43f5420d81424bcc0a3902d08a6132a050c147007a028435f80a30ff24f54407919b0bbe176424d9057119250649e8847d0902105c8ad820d0b561d9c2a9834121d622fc6ad8d5d18fa14e42b7914b02de))) (q (ReplayFast.packedGroup 6 0x570ab55c5b30b6237faa2bd4570ae1173e2e7861aad531c7437a56a79186213ab52c345047547ce8f9858cac9f138cb27561f906a587a6d9c09b1b655a8e06c817e9b6711b429c85b7174e14e422484c32c064b0c3cb8db290c321840f156a1928a1cd2b4fc49b2879593e070964ead3b1d9c3f35617860e585ab4dd1ff07b55a662d284ef0b515a5e0d080c2acdb59b440946938d261d9c3d087e6a67715140d0933aa6b316cca3e4ce78b7a1e442248ce726b219bab4ac4492cbd5a4e2eb8ce6ad23251c33c566f83164b8c298966ead1f062c2c8568d8a8a06840ae568b86325a260d09124ad0f0364ae156858ee6157241dc31d10755a0e19f837cad034914adc567fa33a06f2a49d49325c559f62eb81e0acf70f0c025913aa9275584425890099e318c4a498cf0acf3281c0ed8a14acbb05e4b2e40ed807e0a8407656778542078a74ac03b00723a52826c2a1209946ce8d9914aaceb4ab47ac4c999f1a052264bcc99192e0baab39c405201559c61e48427087219d4ab98672acdf11d447d8590acdb42341ea55a5ab4a37e2a95c6750ce218e43014785823e490a32ec7850f2e1974a95566b8e62146ab34c17524d1599e2de87910fd94446888939eaccb130c9a05663823e06b2b30c0cd0291597e3ce8c84a95f00440f147898f1252ba855c6e32155597684b8be2acb715bc2b5853f02f1596675484a51f39595e25d80db020d59560a4814d0022108411e5653a64e0582b28c36f0215593e2598498a37b14e48de4957830e255c970564d8986162a862c3d307a2175c24d90c4ac974bcc804564988a24deab23c1b901d9591624e9466ac87139424c564192322432b1dce7d25e639aa0a7c14f002208f2716c18b1c5958ce12a8236ac0b317463086f48ae710ec2b955dd88aa3a02aedc03d0146204c84683d32336232440788b310364f5493d95c1281157269799016ab8b04fc2e355c1aa4e56b2684cd0907a556e63ce84490ced56ce3ce90c48ed71dac32755b183264c1aaa9c06d2aa556b69df940b260e416c10a890d216a5432ad4c3990d6156761ce815c84c30a74130558f9f464bcc7c5509182ce4242aa7c2970536080aa9acf55111e3a62a97d2ed2223444484c5527a0b61a0c9df516f8a4615c2037c0532b9a0094037916e841b0a5c10654e78b7647aaa61d0fb0f5152ae06c80d2a8bb0c749cb8011029151566b784051aa550d62b4879ea823223c64953fd8a96110249ec93d125a233ca9153f38bc609429f5c46110194f4e2d591bca7731c74958539380da0ffa9c7c72d0d594d0e2928554a62b563ca91401d805e00740864919a7da2462984c86b04714ab62028f50a5231cac39687eea4f7115c68c51f588ce1fc43f6873f0f6a01d41fd94ab07f947161d287eea31f189435c864ea297189435c864ca27f0d3c0b150d38146205c40787fd103654d285cc74d238941a69c9847c9f7b114c2d691149b1f0c74a7391f68283050426485209adb1d9c2b58d5d8982434a6a7d29503164c52652c03d0ad6126c9e94c9d8e4a1c9c3494c858a7e05bc2b845c7855e553a0e6c1cd0b8d2f8687a8d4e95bf58e48fb48658b5e54ba2c5c17527f915ee06494de8a6f0e147de44cb81ae58120a3cecd202e41a478e40d380a644fa050d0b9207502160a380d308224bcc050803d010a132c09f901d0146205c89195ad007a028c409882d102e448caf0812f08d2019ca4a83c50136012401a80890a6e418482f8f988a6f00f42eb92ad1d99132e01e901d0146205c89195ad2bc200f40518817226211a403383fd0dd243d4024808f045208c41198285231e00f4051880f01220eec85c8ca5202d07d69f99294810b051c06980a1007a02140fa80a3102e203c82b84cb02861044234806707fa185c11a92f3202e43d41e2809b15be020c29b913b2521132e01e80a3102e448c234841100ce0fec27d850102860ff430b84eb25e643d41e2923f202e0bacace903b03060e941cb857b0fd61fbc3b386b70ca507d609f841108d2019c1fe861725e643d46bb90191d9e5674948903b1e3e060c8344085828e034c234841100ce0ff497980a1007a027c04883cb0776132c051880f03ea18048a59017010a40ec354824d181e2e942c5858526123e52042c1470996028406981f522960f2c300841108d2019c1fe861728de0fec27592f3013e026c4328be1035a10441e2824d03aa2b7c042803502a62c725f0c2d1046a2b7e8508ecc90cb028406992f30822051c265803d0146205c0fa9017102642348a583d5079618044079057013e22c429b849b049a219456f8b1d02de16f4075852129962f8229bd2e3229614da0fac03d01461044a37846900ce0fec27184eb25e643d41e2809b0092570491f808f04ae09b481d8397073a405c40790571f2a3c7494a92e32c0e03247668fc103ea0abc3c18378985f0f240e8803490cb58ec7aa45379dc656bc64e447189da1472130c2970215034e2388147007a132c051881510a6205c4969123101e028404883bb01a604fc29b818303163c747fa8d731ade35c46b68ecd08b2219480f86250d764184b098d5d0bbe1764296889f04c12196033846f208a09ac9484537899611c4069813f025e051c01e80a3102a41e44298813211a203c82b80a110ca452c29b4865827e04bc2bb803d014620544298813105a) (q (ReplayFast.packedGroup 6 0x347432c80c7078a48fc12446598176031c05d83af21c60a6c14c82970092019c91f967b147e29541a38a790cd208240468d3928aa29a232bcd1d01760b6416783b705360a6414b829d075e2f8c5ee90e31416031c0338035008e59740c096d70a7e11242b480bf0882196432b8cce901702ec62246ed8b6601042b184a5082e4e9a08bc057048634ca05dd6d318ea02ec6748cef022e031462a4117880a114416d82d90162017c1378117103e206c45a88c7277e0b14a8e94190c121adc67f8d0b0f661ab208bc299053a045a146c4051c1d045e93680b52db25afa05dcc7501760314b698045022e11341468cf9048e202c05781710dda349462c8ca91a5e31fc22886f380be5aca376c2db05b209bcb6986ed08ae096c5028ccd19aa45ec63b46ed8de21bb437086f32c0a319c626848788a245ea146c11705b60b6463a80bb018a09bcb6986f10dda1b8416786f3076e0a34596825b18a6581462b8245080a0ebc2434b2dada602645028ccd198e10141d78a272d76305a502d6d3008a026414d8297048a080c03d808d28aa28a489d428d85b60b641378cc91a1e316412283af2dc5045e63a80bb018a5b4c02282d9059e0a3408b83b7165a11445028d3f1a1e316435f83af04b62d8ca5e4b2d85b60b6413782991ab2317468a86bf08ae096ca9b8c15294a32b4b588d4c940b0a6c14b8451140a31c462b86bf058a232446791092262417cb0085d72be9281622892051036231c16286bf1b290a366648ccd19c6314c202805f18f5045e02286f10dc20a6c14b82412dbd02ee06282db05b209bc63a80bb022e5b4c04c82cf051a0edc5f6825b165a02a45e58a05075e5aec68a840517992cb616c82cf076e0b7436881a918260ebc5964c13994e061c5744bed85b20b3c05d8c75022e0a341db96d30de21bb437086f32c0a315c20283af090e02a414c86d12be23142243c09917da282cb5d428d85b60b64137844d2da6011404c86f10dda1b8437982dd19f2091c40581a9015e05c4146960518a2319c62684050b6658c2146c25b140a2e6cb5d8187179a10146564117ada60b6c16c82dd1a4a031462c826f04b62d8c82d88232262045c67c824703522e6a08bc2d9059e0a5c1db8d0f075e0a0c60981db183102eeb698c75022e34fc692862b08a202ec0628c588177071c12d8b6300be02ea08bc1c7012e0a341dd8043010a325c6188d5918e2017c202920504b6207440f881b10d622a400b88b5118e47641e883d3090e502ca8e86350c661c1c460811727d9325e35f8e0f2ae2101412d8c5c9917096cab84c7b8d7e096c9b74c7585360a5cb6e8051286a31d4120807b040531d6a1a80512dba0b6c16c82dd1916019c1378cf9035231ec63a8cc318a6326c12d8187190702a45744c7b852e0a740b88079020931d6a1a96dd00ce33e4b698c8b048e016464b8c9f000e00fc63d8c83189a31d4315845104b6061c05d4c9785b60b6416782dd1a0a325c6ac8c712d9e330267cc16b0da1327eb6e80672da6016464f8cef18ba115c12d9481196b414c9904c9fadba019cb698059196a33e436891b1193d33e6b6e80672da650d402c816b02ee327a65ac6bf2dba019c02c8cb50bae31ac495825b08064dba65ac4510d7e56bca2c8823119e16cca4096ca99173374a1a86a102e205ac0288beb2dba01641e1809905b60b6416e96d300ce5aec03c81a904de50f424d8c9f038e33e465a8c8b1a9a5b346334cf98b6633e463a8c4d030e096c5cd4cf9838e025c14b803f19f23144656825b077a481456e8bc7103a039c00b4cf98de21bb437086f30a5603342ab88ed1036415c3f99271077a581264fcc7b19f2327c6778c55019a11449405435a86a3472b71c25b17952b6e56d81b516bd50d61d796e305b20b3c1db96dd05b6019c13796e718e2341412d94352dd302a459656e7adba019cb6996e300b20f0c04c86f10dda1b8437986bf01d250d48d896bb015224ac36885d72dce5afc62a960518a2319c1de8e06adcf1afc40e910920be340ab5fd481016a061c64f543585b20b3c1db83c301321bb43708299052e1a845ee96bb286a5afab65d6cb08f95b96998891cadc7340c16c82cf076e34741d796dd0786026416d82d900ce09bcb7185d72d7624aab71cc1904b631aa60cc299052e2f2c60c8c13015219a45a556e18842156ab6fc5fd04151fee3fd9396ad975b2c63356d381325b4ab6ec0990786014489d56db898e50f29ccc8c92732231ab6cc18302c6151467f56d785320a745ef56d5838e59de01f9676ada701148e856d1a2e2115c04985b30a56529441a86450ab15b3e0e396cd807e478ab65c40523623162b64c445264f012c1ed46d185b20b7414c829d02b64c9c368532ba656203a699c29b052e17e41054b6385320a740c18187032632a45b18d32ad8f112492a56c58f6616ec3f651ef81360a6c14e942100e6135401a9559006e47bc47d51138072444a8e8c29b053a0f148e856b182da5ac2b61c3c505360a7402391d0ad83019cb3d4b638a8a058a5a5cb63068e2d2a0b7c16f2d615afeb3d943d00ce031ab5ec047027e0982b5dc07d010e44eab5cc7052a255ade0a2817aad6b091ca8c56b3819a4a02b58c53f0da1202e0bb879d048e202a8a5d05122954f362d88fe68013002400793ccad5f203c84c56ad909e06f2ae1c0d90666) (ReplayFast.packedGroup 6 0x4bcc7a88cc7273e3d82697c6b71166206c82d93bf2a4e09543048f6d08d61aba663ccdd20fe36cc063465d9d3a4bcc0208f590aea466c4648813211a31d41288ce119ba3d44b3a85b926f60b1490c83d107a638f42d586b71ec2126c2eb809b08da14e42b5865d0ce516e67ac8f5123362324409908d101e22cc40d8c75008259d49bd93e308fa57041e945679e72331c2b38f610b7238f469788a51ed934be79c8575101e206c40b87fd18ea18c413380b7001a08e22b3cf590b7238f479c857523362324407881b18ea4d1469785671ed934be2a2809d04a211ac31b925524724ab47a44c9b86ba06022dccf39198e326c7ac85b91ec215d48cd88c91a3a31c47b64d1d8a8a305a2dcc2510b72597a64dcc9b018a092264dcd1d193534968cc938299373d8464d85752336232412880c503023d644d58c7124be3db268ecf3f1e720ebc6638575102e44c462c8f5904aa0a1c35e8c191ed9331e2a2809d0aea203c40d8183034234bc71e4c9b8a8a02742ba880f1036326ca4390911c7a3ce40c18d2e9937151404e8575101e206c79c8d251c7a34bc0c1916526a63d846e18d1d198e326c7a44d2f98ea094405c930704ce3d4492a8f6c9a3b349471e8f390a8a15d440b87fd224a0c647fc85a51a3a188c31b93ab0475349679c85450aea205c3fe846d2d12068418c8ff90b4a34743118637047609747b64d1d8b56151404e85752336232463a82511a1648e47a88f4926f63d62685c545013a0f14a9c4cc7998e54bc7ac4c9b84a247c22bac575014a370a2bac57519363d84002800118ea342c773928119f1342e2ba803704a234740578c9b1ec2059474e8d0b1eb1347664d8f610aea0014000800718ea09440528dc301523ce468e8e3d2502096ca408ee7103a15144358909046e08e47b683190c4651ac8354d1d814a03146e14c9b8aea326c681c03d0082370c83f8e9c8aeb15d47b080a31a06370a68ac24717d5340e67f8f3f1a0602a43c89443075e126c60c8f6d04a2338466e84c1097e12cca958f49248a1adc33b85d707aa22bc89895e91e71340e3c8853904a2464267fc24719df01145f54575a7163d642ba82471e723cfc2d98c75018a38f4677825b1dce151467f8e9d26a6060c966918a99ff31d42d980c51c7a33bc6858ee68aeb31d46818cff02d605c47738e9d019a031471e8575250133fe6818f590a9a3cfc67f8e9d02fa342e0628e3d18ea09446708cdd25e63d448bd805f1e920f0ca2f920120d63db48378d058d7a206c46394a49a07094402280ae99ff094402680af02ca3b9c7ac85b318ea33bc67cc0c51c7933be0c38ce9a31621444278ce388ea206c4ab4cd5813a4a82667d131050d333624d92c2999300f41dd80910a5620348fb4cc788ca59d2661c6250d7645aa660c49b1a36517c7a44567a5d6159a65dc5b90a7247ac3d984e1294e5832656c1a10b4932a69028f38994f38f4a9b8f38993f14e47ac8c7508fe11f42d591eb09ce59d464dd1b11e91325e2d986bf294a23248b8910922ad31fe1238c7b8f264fe263bd54923aa4b2263acc7718ea3d4263bd2f31eca114c7ac4c7588a23d62638c4550d7a5292635d3bd2759319e35e845508fd31760b594a098b3019cac145d18442174430e4c57830e4c1a442c2a3110a08ba62ac7270b824d8a629c053055e082a2eac6390ba9314628493c088870f0c221936a989b012493f808e98631d3c1934c1988921e449fc4c1788d6467a439c495024a038a425c5bd29b9053e4258873029d30560438d2a982701cc23483fc829711d40a54beda8321af44648d1910d62d8e0038908940b130c084490b88d645da474c8cf28d10a6e14d8297009e0914101480b8952242a374c09b05360a741e294ac8caf18dc224936a88e716b4aa042db8b6614ac4744087810e2fb40b7c0851a7202ee04d96c0810f02ec063809b08e6466c46482db02de1ba45b18d53078a01cc234913b010e0ff216dc16f05b618dc3618bed0de230540d0847323362324a3c8d8c85bb02c4063416f8d6e202c16d865705b20b74502816f182618dc60a81a9114a31ac6818cbb1b1a096c9fb4c1585b20b7423786f10d621ecc0d64c138d7a36723dec7bd0fcd281635e8d9d0d6e0b6c31b8a05089e114c35887b31b19281631b84732336232435b880b05b6360c2d9934508062fb423786f10d62060c3d98a05078a47bc6c64bed8176031a596c95b128e4f6a378c067208911ce052880a85b7195c3c982db05b209c4361880b014a11cc16d865705b209c431b826f04aa0a6414b8817233644c43fe88c9050e0e9c1bc824316c6354c0398b2d0796340c66e86f123b21064a524b2d965a34e25b1c3e3140a4f42239c4731b06195c16d82d904e218dc35b84730f2609bc237809b01761124a60866f0486175c6228d030de233741e192392962071c9b5853f102a413c6c68cbb10a60a042d892a68de31bc43708d830f261124a60866f0486180a239c0bb08e62d8c464919b014a3112239c2db05b209bc04d8255017610642288473188a340c6a980a5078a01cc40b913b0ffa47645968cdd1a72014ca084b638b6611ec16d82d904de026c05d8c45014a205483c8a0500e62cb469c96c319264bccaa68d8c965b0b6c16c826f013659ea502c09b28aa5b0469c4659a6620a0a32bc2d9059e0edc05d86570492))))) (q (q (q (ReplayFast.packedGroup 6 0x42ec84c52dd89864972966c05f24e14ab612380a9299604228d9d1b328d94a9e24d926ea54313b428f529b8b5e4a32917c4c1258509b61369044a1af1134123922ea1131d243bb93d70651336e0ed95d098130c14a7a477b8432336a363c77b0d8e1df2600c6a921112ffe1cb81b0975b07cca654ba38dfe435c9ed4ba197422ffc5d1858918112e866008ba10afa2eb2600c57f0b02300293fd03d272549c6a8e934b24d94986936934b28f148f6025840f00da023a916c5e3003148a61a396b8a3f30f0cb3841418e7a05028fbc6bf2bc147be02996349ba71afc6e951d5813a4d32065c18f0195471e1de923c89171494245495388c6254a2eac5f10ba9468606c92de98630e346184c7f889a31fa8cfc5472c9d3a5601e8e94839b18cc0e6413980d204e28c8c2ff29f945ee08f922c9aef021c6bb51578c824c6a1fac46b07e9439e2ef93b2a1c7027494d432385220c8a869c097238d41f6ae694629edb10ec9724f6ba5f6421440793689ecb1eb43554d0588a234144b04f618a8a068460b4f59903622ccad64f5181b205942a2818302b9043e02f87b308d61ac435582550c12043a7a4c4610126206c406800f24d93cfe1de96129e730c64b1986f09dcf511440b919b0936448c46493ca9d3b1014aed4ce39192338c4634e3d830e2bca2eac1d10c2a17526e1c6ef0bfd36ce12286729b2b43441374d598c4a4e526a9d1210096175c1ed865109365b826a6c5f323fd34ce23192f89a37197c95d4cf9a0fa44aa670d0e72815337eaec820685e30bc44424cdd874209da66dc3a12af1330645c894c99530f347f042c1807a0b0232cc25b0cb2520263ac05f25a52f56407881b24d9006600c8f588d4f1a9c11185ce8d4b47ec96988f7000247e22dcc5492b8509461d794bc82eb42ec895401984a205d47738bd50a7e16e46e1816d00321afc7b585758f22468200cc0191eca16e46e180c51c7a31d466d8cdf28f2233c463913110364edc2ba45b982ea3b9c5ea926b1d3a00647b285b123623d2429f809d18ea09446708cdd19523dac0428e3d032644ac8899399102a16e4201947928da214c036964f0d6e3db40df907708ce46fc1d385bd0e760ff435287ee99532f548d88f49007a4cdc5ea91b11e9200f400c8f6502ea3b9c29f8ce119ba51e435b93412cca339c24d8e9d0bae59b48954bd584a22f548f88f491952370c01e8091077605d477380d9027e011c00c8f651ec216b4292809d18ea028c888880f102a466c7a8880d20f223241e2955300da188c2ab855928f600d424d87670c8a1adca1581071ed60c140b3957d0cdd32a65ea81751dce036409f80471ec200647b28c7502ca041c062849b1c7a31ae0c985ad0a4a155c47688f720f2206c42b88cd017206fc13f947a97ab00647b28f610b5a149463a8bd51b8633042ab88ed20f22334a3d86bd1eda54c42018c6b1e924ab423380c525f638f2635c0191eca16b4292855700323d94476907910362334a3d8c6b1ea232a47b5960f1e7132a66708cdd0d7a3db40ba8ee7013a4a842378ca91c7931ae00c8f6520f22334a3d88ed118616b40368c6b07f6119c35e8f6c98d700647b28c7509aa4f1caac4bd59d3a00647b28f610b5a31d412884732226126c68d8403264e3d220bac0191eca09445ea8dc302ea3d84635804b082647c41ed8e9d093611ca635c0191eca05d47b085ad17aa370c6358767028a31d41288f4921323324407919b0c4625644648e3d28f654c404d808518e21adc20192ad1eda19bc92a94212af6138c2a54ca789da146a0bacbd51b8646c47a4803d00323d942988c750b62062c0fa80a72132032474e880f102a466c9348047027e130c82b88c310a623240ba8d4f2ac25474a6584d5080614725eacbd51ed6011400c8f6504a2329c79f8d15048e3d8405781711d3a330406692be994f00647b285b1095a213c4ac8cf897ab00647b28bd511921afca3c4bd580323d942988c7504a211d49718e9d23e22f547a44c9f8bae50c25eac3bb25fd197625f8ce70bea17bc7dc93408b97012c89083db0e36172c2ff40198cba370c67c80191ed6327c7b686bb1e724cb448d909d0ece02c41398c752a6e096c6538f610a7219746e182511eb21b1423f8bd50b5602a42b84c9f9e7200647b58c752a6e329c7b08f590d7e327a681c46b0f661ad2653cca71eb1331e1328286994f19746e180191ed631d435f94a5018a329a32ec0191ed631d41288f590d7e19747a4804b014a466c464847d294a100c9308f608cbb31d496e4575a93202dc05c8285297201740c893708acf096c86944b9802a242200cc5671dce02542ba8813211a203c63a8f590032188c25c8f49077620342958f612786510c24d8d0307a112e600c8ce119ba19747b084b92885197600c843b0c46159c77380950aea205483c880f20ae105463a82510a5623141de80131ea24b840c193d30aae126c96440218d7a57da00ccf590cba3d246638f51081a331c7a8846504a2338466e890f078600640109228998f159c7738575102a41e4407905704a2338466e8cc70806012c89091f123620f6c98785f50bde3a747b0849b096a1bd4874852b0ab60c643b38d2f8f5e1d92663c575233623244078c75198e38f4697847c998f15d48cd88c918ea026c23692390a724d147b0465d9eb215d48cd88c90cba) (q (ReplayFast.packedGroup 6 0xe0cb2795ad2a5e542c04c815b08962b649b9911d01f61b7c37b87130e3a527c0eb85bd25864a4c0449619086e0204b1881ed0116145c276821b07c618241fb8b9908122efc5e989c91819102620488b712ce2fa45d594d1182122de45b8bf9177a2fca204c7351286252c87d8867116e2e7420483cd17722eec5e2c2ff042208ba5dccbc529da30725cec7351296219c5dc82ff045e08445e643f797322f9439a894b116e0fdc5ce8581181d2f965d5858118212e761f183f70b022ff45de8bf487ef0f8c5ce83f708112f1660d8c1f177b0f342044b9997a22ef46038c0304220bfc85e9506810301b40408d5a95b3056ca858b9915b21f5caf44b998fb61f942b74ad982b6593c05580f508962b649ad8bc52a16594c1c195ad2a5e16f42b78b51170630243a78b98978b056c04c950b060e16acb0b856f2c1e4d6ca7a81ed00f203fa5cfc2ff28052e665c18b3316da2dfc5be8b050dfa1a14571950482b704fc0ad4b67849602ba57dcb8115f616045cb415b8156056cb27949f01ea2b6418382b90e261bdc0eb80ad01122bfc591873505fe252c433822f04222c3256cc30705721c4c37b949f009e075c04c8089015e07b403c9631135a271c4d389c984221cd417f90bc82b703ec0be40abaca60e5ca97950b015610ac21d815f02c64dcc88e80fb0e3a527c9498089206e4832055d653072e593ca97815b084a10a40af81630046030c05580c682b7594c1cb964f2b5a54bca8583a702b64dcc88e80fb0dbe1c4c38e949f13921f9c36e95710112022c35b86dd223e04bc28b80c5206e483433b81630862151456c84ec87ef2e7c5d283cd07ed2b66b5c8ad916ce2e64811902920222f06b368f9c97332e648168f0f203a11846354b998ee62fec5ec825b2cb12d9e7418e7b10f639f256ccfc11caa597c72b49c9aa5e56b4b279653072e056c07d949f223a1c74a85911f00924dcc1d3812f09f61f9428885bd0b7619bcab889c901120314b5c903700f248341038ad902c6181c2e88fc71f8a395c21886b523ee064c5cc4ad98092081c56c86072d762d9c787943717892d9e3b98bc0939304bc06296b9139209f45b3965904b62dae71084a51cf52d9e81b8bf6939327245b383cd206e2f3a5b3d0371799272681b8bd28dbb14fc2b5415b93921f9404583072a5e594c1cb951705721c74389950b02b603840af854905c60a5ca4f8be50a7e431c9c195ad0dba2bc427683e301122dac6548b7f16da2dec5b394dd160932a62c08aef15da2bd457d855319512dae5ca8b7516d62e2c58594dd879a541c66084088dbb022ca979653072e057c218815b00460c1ca8b82b90e3a1b74a8580e10a920b8c14b949f17ca14fc86393832d5a086ca6e93dd0c3553761d3812f29b95b0639a96bf92be536aa6ecfc52d723b5c81194dd20595ab618382b90e26542c28b49c9ac9e54bcb29839702be10c40ad802301860c1ca8b82b90e3a1c4ca8580e10a920b8c14b949f17ca14fc29190c7270656b4358866f074e04bc3f3851109f60fecb5c96bb13925ab47e056bba0523ff48088e7b2046017ca2dc6bf24c1272647c89c91dba4074a1b856293930eec3b994dd13923b3476f945b1dad5ae67d98fe71fc221ec7f656ad9f763f246828e56ad3f1134337567183a21bd272acfc51caa3dcc7e38fc12cdb16c49fb565f9f8a51eca8f88c6acbb109421485a4aca70c1c1db564f860e58d61ca83b6ac672bc46c8563181fe00d4024949eaa830e5c0d640f5860e03d4aa0560980ee119cb045613839e081ab07c427086e15b2b02c13f218d15ce2158572abe31624a1f4607a7260fec2338606abd31f8c2b755e18e561cb43f355db827e0ae28b9d1730c3557661cb9538ab870f0cae0c65f0bf956b639683990419560e1ca872f04460832a9cd539035155c607d818097bf06045ef8178aa830ae436f80e2aa73594c0ad55338aa640aaa97c30707260edaa95c6750bf9549e3b98b2496ef0e4c19c4af195e2549c5bb85891705549e2c0857f16f12bc65798af10afa2bf2a63c34b298e0292a7ec6bf0d763f72a6ec773094a2dcaa57cb1b164a154c58b421b89fe0ff427640ff81fe54ca10bc21b042d337610c80bd19b930c63a7889321f630c412e937ea95b100cb4f5103a206167aa35c3fb2726119c81e5463830e2564b56545d8d4609c2a1ac63f088150be24d945ea823553447b885703794ff63b3918ea0b300f482c926ca7ef115ca9b8646a7db115c0c39281016a004c40e881b118e5b429ebc86b2376097400a92f4a7a7064c6994c0983e6302210bc21700694f2e2e68034a78f43ec3d553c3855e52129e0c4c7285d32061dd8c80a77b129494653b7a95e03c29d9c71f04154eae14982950ffd41d604d846f20e94e9e3c8856ea67b16cc99e9344a297452c05246938c4a1a4c32553998f6e0e842d2535f88564d7a96dc6ff27b6079696d894483bf079400381dea72b178c7f0538b88ea21aca2e537b9f020c7478353718b9a0752377c6ef0dd6152a9b4c6db0dd618122e9c03303aa1bbc37585d327f94d8e0c981871e494d363a787a6a66f220ca8750d782e2435a944c3c3261e4a2298cc54526a64a740d18c5d26314cc622b8ce325d94c9e2d592ffa60e4d2cb2452fb8c6e11ac91c52f9888a4b22972c4d51ed711847b552df80aa4b541ee50bb8316) (ReplayFast.packedGroup 6 0x1f941b18b2101020d9c1a9836506c61b9c3e88b1116462c9459386f90e920e3449b894321f61e9c8778681161a560c58f49378e6a2c8a471c6fd0e691d5e86b86a10c091b9e040850d0a2614043e5836506ce0d8c1a98341162e2c6c5928b1916222c9c3a1904b0afa24da03fc7570a1a01fa041c04911c501fe3ab810127e2126c03f808106c604bc04484f50a0e020cb0995ad0dce2bc457f8afb191a08341cb85a317423b4a57fd5ad187e08341cb85a3174237fa57dc29f01e52bc6373808106c61d5c080808927e2020cb0995ad241a022c28384f509360d941a98367025e2bc41cb95d9041a50843f386b71aae32546b98c4908a24d62578d5ad06ca0a7c2d18aff01e62bc46488afa95ff56b42d1836515e2310457d46e781020d8c3ab810101124fc404196130e3e01fc1b286a109a61b9c57dc3b304192bce12d80b295df3984573d3f71f011d5e09f875695b33f8c9ca8f448eaf02041b283630eae447c56c808b15cd2ba6814901d1e1e16cc5b64ad9860e020c88f808915d2022c03f808115de0d8c1b28367076616ec56c85170e620834b0994af15e63f8405793f316392b66395871315b20832577c0810766020c88f8ae900fe0d8c1b2835306ce04bc57980af018a10a40d8815f27be1f94a578aee95e738046d78de3094a2c5a577c3a720463c8c8d38ed495db538ca894937871a24da574c08b00fe02041b1836506ce0e9c097911f162a2c745928b17014a0f3440a8fe110a6154c0e04ae7962a2c74a0e8b1695cb021406340f3807203ca56cd613057510fe21f949a887b10f421b8034939314fc29d80e280ff16f403f49a9ab4a378a03fc08106ca0d9c2b793f106c6012403f88e38462584a03fc08106ca0d9c2b793f1009252dc08083630966238c21e84370a4614fc29e853901c601fc83e8c49192a364495e8cbe91c702041b283670ade040425984bf09ea56b49f894b706c60d4c2b884250856167c3b288e313520582471c04901020d8c09780e311c641f469e8c491ae6364465f85b12175238e213842d00ff012403f92488eaf02041b28363136a1d5c47149b5808a54623abc30701020d9c1a9836506c61d5c65b968702c2057c1cb820d0db20aec4d4c089241924de9f487a891c702041b383630eae56b449b8297060e55fc65b8365136a238c4d48395041a1cc4b1949b5872e55e42cf81ac9353031c03c80c2926f02041b383630fca19c245bc87301c6124428b4757811202041b180832c264fc4040836706c619c418382df06ca020ca8c80c70112584c04582e7052e01ac3f087cf0fca32dc1a98341074e04bcad983e1027e145c3ab887302be060c0d088b71d2a028c49b8814916f38046f18daf1c0a16bca08475785be0b9c4da89a90eae22da4dac42d087e19da4d4c427087219da1f0c44507c1238eabf965d19561692079d12b24a203ca27fc49109a50206183808105be0eda204c581072253b21c1c9c1213e00d20f4c9b5136e00d207ac42f29450206b02808081571a149bf408181560204a799653072e56b4a97950b060e03d498081e911c60e0c5a98af517162dbc5c38b7b0b020fdcb604383aa1602ac04094f311c60e0c37d870716e10e0ea85952f2b5a594c1c1839701560204a7980f503d2593c18393010812238c4e48ad92a1613fc57389a915d22be24d4d50b15ca2d3c4d48b7295cb2ba45ab8b930e9253442a98ae512c52ba639a96c112862d6487d94ec95cf2e545ba8b5b172e1cd42a98749128a2b9646b87750c82093a27fcafb15e213fc572821115ce16045ca8b5b0e461cd417f82911286063c4454ae7aa162bbc57c8aed0aa61cd41e6894b128a23ac86484b109560394369949f03ae17aa572cb0b0b022b924e4c30716da2d445c0870713922b660f9823493532dc44d48b0293932bcc5bf8b0513522e0a471c3070e26576a204cb2f15d22cac59e8b3b166a2ccc383858129da5b044b28b3911c654342808b3083d30c1c07a930101560204a799653072e0e0cb2795ad2a5e542c3f287e303d210245978ae9167a2ce459a870701122c04a82894321f653b42c484fb16611026183950b07064c040f4840917162dbc5c28b8721de0fdc4774409860e0e0c98081e90e0210245c68b5515ee2e444d48089160d26a6148872304220bfca82894321f6222c0c794ec88130c1c1c1930103d226a42048b5a93531c041c1829108122e5457e872301122c2c10882ff2a0a250c445811909f62de2204d0ef12ca251c13e867901122c220f4cb59172e2cec5c48b8f17261d3c34289a90f4d03d6204950b01560204a7995ad2c9e2c5c3838b0d2ca60e5c1c18b2515ce2c9c0f48b2301ea2c6c3f28b2121de26a6b48896481eb2c9c2c080f483d3532c1838713057226a44d58b0d13922bfc0f4807f01fd272613e87e116411026055808129e6593cad6952f08122724a658b1d03f21f845868aff04fa2c824e4d50b060e2c74abe81f9116f2c9458b8b2716222c345918aff0e0630c44a19504881302ac04094f3163a0c1cabe81f901560204a799653072e56b41d3829f08121f8c28085a315e238147928fa3063a531a204d50b01560204a798b172ca60e5c1c1964f2b5a0fdc58680f515ce2c9c57f858104fa318c58d43f78dfa1c0c5c9415ba1f6536a07acb25164e2c8c47794ec810302ac07a9653072e))) (q (ReplayFast.packedGroup 6 0x2e6422283dc9e8b0f249e54f3f82162e74a654f0f80da089430e4bd588c214948e6491597aa44aa161c5c1122a228c161890c84ef0b4416980bd175609dc2bb867b24e53b4e1ca915e8f3f1d643cf4069813a01a4ae74e9586024304a014cad8a8a11b46564e5d86ae0cea6adc2fd2ad5236e2418b1d11b612ba6a6c145065134ae1b2888099e34f641514cb58aa61b1a655c39d067f055419f4b2d965a48a2654c0bd018d327e3349174993b02a41264c918ad24252646c4552ba90d860aa839d06c130261b88c0898cb0d745904c6386060d8c1db4c418a7215c260fc4130f1d30769fd80a49837017c32c4c1180ea1002607c2f329f530364d389af03b62702442c70903b62212603d5e50c1d300e021906897fb43f4a0f4bfb8d56088c3584bf5888a17e433943c19c0a16bc0c183c11bb2462c428885317e90f0670284530a4a16bc0c183c10b2223ec47e8bf5a2e223348fd849b17e90f0670284530b5e060c3d083c110a223240df94790c8e2fd41d386b71c161e4c88d43c19c0a16bc8b885250ab21d0c8fd87030936114c1a08c43188e19ec0c18bf5118e234446188570b1e06fc241838726ee258c46b889f0eee0f04b0d4bf59c0a114c2d7934517ea191c2018de32d92382a5fcc44507b52fde2e8861d079200d25fac46f1bf2381422983cb0b66060c6228c49268a51e420189a90d6e508403b808509aa13ac31b875711f624048b88857126a55348c581ad05d636bc6ec80d902ce55a25f9cdb91bb2171c6d74beb88ae338c23f44cf823e550225dc4bb099e31925f4c3af2105159e12d85670c56001c000823920a652025f2c347161d2f4e398928a979b18dc224846f279222ac7dc9074977f070cafa4b9384865a023ccc7870f32482c2fc84bd2ce22e4a5dec4110c2a523a5ddd3a5296125464a880a29773206c312880d001e41ba3cdd2990f3612cc3c443f98e621cbc1fc4bab85aa0b440d84ba38aa648a25cfc2d105aa05540d64b9daca2041a5ccd30f25f52e5e0b894a0972b0c0c18582089727090c6294b9185ea2e8a5c7c513011d2e363bf878b11552e263c387991155192e210864a970f1afc22b953708f92e0e38c82b897030854347890c96ff0a3c08a83010e460844421894f27b5086e090821a9637432446b8b1b09551b5e38087450b861b5a5bdc457016a4d2c9764b798a4a1d2a5bac54502b92dce2d6852528452dc62c882550f421ac2434c0bd217d0cae1a3832b06521ddc151838910d12dbe8db86468297052c40e4617a1d2463489643fd92563534a1e407780ee185c1fe4b6d84ba33c25b1c5d72445002635f800896b718ac8b54b5796c6028a5a9c46b0d8645da3a5c09327d518b687d874b101218b43d34b5186022d3e37c94e491131bf4af888890e6d2cf6382834905452cee1848713235e532a59cc1d710012cd61b79036966716241c895f129da239c4b44b3182160154029860296571c4ca664b2782aa2c8e05e81aa964305548874b1f8e260c2415d412b82564fd258ec11502690d861b0931696371b3c3bc4b198936327a58ac10702160abc0bf4b0b812e18c422d88c4960b189423188c4937b30ecb698d46926f1494474c5ad28a122de28485030fe11ef63de918e86cf0d9c00c47bda24623a23abc5af2ab11bae828906080131154312891b11a63274492887d103609944a9906f01720a1ca5c838700121614a67874d28c91b9e2e0891311aa17aa349c91b210252ca32acf3f101d13fe0eb824a87b3417c885948086cf178c69c420d810e35ba100c86b23b103ce04280bb1a5502fe22b85668103096c65a920480ff17d49444079926e1b9c03f808106ca0d4c1b38b0500f203cc84f80be81e707e4157871d068200c421b8b07137a26e44e389cb1362269c1fb8b9f0aa62bb205fc081160a0abc27f89370dce04bc14f80bf0402126c62480f319290806398808b0a2d02fe582807f03e2080403c8035011602041d9830706ce0d4c1b2836300fe1b9c49b84ff160a0abc03c81f103f21c7414b88b701c202fc37585f1041a031c05e92a927061b143de40bf916e038409780c70dea15240af83a7017a564c05f81a10c120f643e787650caa464c36243d98a92057c0c18741028a175c1a087e70f5a1d6c8be83d90d2619043ab8afb0e6a251446b877716491d5e5b88b9316ae2ce41fb87568d2715bc349475787124222349c757163606ec4288855221224b4574902f202e1af422a869295d316c4ad547579c163b7480e902d0b6205d22e6c3c30792180a27fc07f0e3a02041b18365060e026402280af00f2109c27f90a70b9a1d5a27fc08106c60d9402280af084e01e45f586a1013201fc38e82af246213fc04082af06c60d9402280af06a601e403f8099084e48c4214808b17d6546406286a1076624dc37385d706ce0e9c28b84d510e6057c0c181b125e616743f386b715d252bc58a8b19161639c48f68f9096333df48f68e5c961710145854b159cce47b47c44b0b88a20b1446488c7115222ccae383d2841b1c7414b931104192c260208d08960f0f1c1e184270ae2134a4dec9bf137a48c221fc20103e21c7414b9231087e10f45814b0580fe0c1c09f90a6841b0a5c106806b044d2c0e3b288aa8b9b173407f4b018786109c33a860495ff01ac84d4afb87ee1be45b94af1a9e2250a49bc08106ca) (q (ReplayFast.packedGroup 6 0x8441098a32a8470f0c1e381030ac2508aa83c55301d63b52388c3c3078e1c4426954f38cc653c60fb8600a9cb0da44e354e3887210dc17183931605538654d83cd158153760dc89a0910b084c1a18884a9a32a3456183cd1539533633193ea971f007c0138b8ea99328541e68a0ea98f28c41e68a2aa98327841e689daa95f0f241e28a8521b227caa51c35d1ff1527e1e68aaca9372af41e68a96a86b0f0c1e394238e3e134aa0ecb1f29422caa9d7d3af09a550461068d5ca80f0f241e19556a7d70f241e193eaa7f70f9c56253f587863f829f9c71d0c094fae38785fca7d30f0c7f653df87920f0c2fe50d58066007c38a90d4a79710e421793b5872a56a29d8c64914294ebe00f8031020a141c08652bd87920f1495e53a587920f0c019801f0c0217f41588202a72b0f241e2869f207d4e0e7fc8a64a67710e421383c9078619d4337824324a54c4612e8f80a5c3485c7c052bd8d3a18628a2c3c9078a451453952b587920f1455c90d913f54abe396875311552cf61778b3ca5172924549899915420bcc944c0eb11b549962a989bea4a71c3c3015251878634e2927c3c31a7949263408feea41b3fbc7c082671cc1476e1e183c515922aa41f38fcea35f00f412d924ea31b0c74b2a517dac5649bc0da93b0866710dc1995177886e10bca644ccd999a277c0dc89d6a2eb1af468c505980be41628a2d0d913e1447610e8620a1ab1c6410450c18e3e0af285dca3f068e2952841d2af14d5411e5058345143d34be5058343140d33360da81b314dd27564ea8a5d036a2632622ca09068e287a5f9c72f05c60b9c396914496b326140dc89f89697579c4934b318b662faa57fc27314690b1635e82c4918300440ee48479326276c0d98a6a905f29e4528834314cd1ee638a85fc8cb711b404d8543286901fe222807e83fb07b40fe80348c2f045418090c10e6d172e5a5834306922d62270c42b0b95116604e853f2d8d10f60a480191bc6010c2eb84a5225a22b44179079087a36e4066962b23b606d4077443d8bae11646d38df908ae10f222cc5d71bc644b445787fd094a0524abd84e107aa38142a2846d034211646e881490032312462294b31c1a497c45585638e36283a270c5d71bc644b44569079223a37e42eb81a109c237bc228843c89c310a4212807309ce40ec2008c010b51116604e866b0cb61104199c03102ba0d740b14149866638142fc8de30bae000c6d781491c020f5689688ad20f255320a4c5f9079e17c462485f7188a3ee42eb8003029235749a04333989231142eb85f90bee17c400183cf029251fc1998db9053a0f548418e0087ab175c2fc80031b5e378c252912d115a41e422c841707a9116621e8dae87ab155c2d98df88667312462285d70bf217dc2f88003079e0524a3f85411b5e378c1998183030e369c23684e10b4216ac2db8e012c5e44b2199cc49188a175c2fc85f70be2000c1e7814928fe36bc6f191db1c021124a0384b3258505266f18daf0c761e1c0a483331c0244b445690792a9a38142a18d2e866705243c3863b048636bc6248c451f7253043b287af1c0a11646dc87cd2d2905263c3863b048636bc6f18319066636e430b8e010892530435b84591c0a33340668de3008237e41ea88a7115a423482b882f119643540a480ef082e494a22cc6b725c6211c46694791bf10f3e1e780031b5e17e42eb876708b21e4470044599bc6129421e841721750f3e0018daf0bf2378c2f885f70bae37e406383cf1c02129489685b3087a22b420b92b4879f026c6fc8c491bc631141e7840313520f14234942109c633b21e7cdaf008231246228caf1c0a16dc2368fb9089215ac1e78570887b37e46f1912d0ac622b44d4907925e644721e7c179013a4cec65681a1091a4294676803117bd0f069028139903a22a41ea411988b2017c0c980b501a749dc8c54003988a312400190471c020f04b01947f0bf2378c6fc92f31bde175c08c8da708ba04fc0298c49188a4bb42d988c9118e338c97f88a9103622cc6dc8183079e416ca0593bf01b2449424d825509aa182408580d3066a04e40fc8aff05d504662a1874125e637bc2bb813f01ca311c621846d1bf216cc228939f1192231c4688475115222cc42b83d3079e000400283f107e6135421e8183023216a483387b90c16383221ed2e123162fca001c5f91bc6175c70291751c020f04001849b079e423446595311bf1000e0638e0522ea38041e085f91bc617c42fb8067013604fc2eb8df9195e00140018453268a37bc464955308ea07e459840038bae32bc0028003000216bc292805301ca0eec6248c471886311422c939f1192231c468917108ea22a49d188b310ae0f3c1f883f30946127426a84d90b8a2cc415781f903e237641d7918b095a15640e081830b1236e43b680d9227e230421e80351006126409a90a505fa280a598cb3101b24a546dc5175988a31242fb85f11f725992823c4c30892580ca7092c2878317e41e092f313510f062fc805322ea07ac1198231018e100c622809b00ce37e44d483c52842304c0959047240e0f041365175aaa626a288ed54d1c090a7614e80e128fd446e16982b9290930fe61f93b51865443e5fd90b10d5542fe8088ecd11623f6285dd3af2259420e6ae9264a0fb017c48a4d838e56145a649cd83192631144478d38a0a7) (ReplayFast.packedGroup 6 0x327e3f096d884ef2a345458a81087210dc213842f0c1209dc3f084f3150e55c43558a7d0d0254ca13bca8b151a1d0c5408033003e009c0188a890df21cd44a190fb2bea102451489d92b6a04a413b83b70aee536c52b835703d12e3e5458a8d0e860c44540822906162e3c543820d0fc252bc54486f9193e3e344a190fb2bea1024514877b13b13e369ed9611148226440908078993f2a2437c8a7f0afa23bc3a195f52e1e49cc51489d90cf633725c7c3110872109c21786b70fce54bcaea86ab0cde5b5a188cb8f23225c345448311151a2e0417d830105ea29a44c88a410fba141c03c8a8b14fa048408f8a7f166627625c0ca89150e2a34019801f004e00c45c08a690fba0c2c54586f90e6e250c87d90ef14520e541db8a0d173f0da40f44b8195122a1c54683a70fd21ce44a189451222224c87d90af173e3e3452b875906822a3421c8033003e009c217803103d228342b2835f193e1ac45148a83223a2e045424f8d868629046048a0c973f0e1c13f8a29141a30241af8a4114ae1bfca7c82a50e9e536c19383290f4e52cc7c692e286234644b868a890066007c01380310f861f445458a690df20bec39b8943112640e416a82d1060a0c445208991069206cc4ec81e90b362e7c0d68a57028a1d241c28328a0734644044970d15122e3c8c887d114d20bec3e1971114fa2a2c37c8a870872109c1e483c30e6e250c4a5891111d640e4541871b2126180c0fb8674a0730f141e490d9150a1924a8490391452075c9c25711932229a424d81b30a3a56fc4ec570dae1a1f24546570dae1a1f54545570d971e10e48c887a1150e109c3b395d5150619bc324970ca3232e3c54389f323222a243f1828114d15c365438a8d2db25a04542868120615c2e38a820d255d46465c78a8713e65c2c53487dd0fa22a2c54686f923221d0c4a1894521f6235c877970d14515c3e1c8858929d95c361ca8a8b0066007c01380312e1e1ddc3208ae52e1a2832b87c01f004e0d048af808eae1b02a40f4570b93e62e3c8315709950e10e4217872f2792367c3408a84a0c70a045434b8fae1227cc5c78a8905fe1f943ec87cd14d22a2c54683870df21cdc4a18945122243ec46b956726ee5c2c8318a82ae1719ec3a18a890df227cc35b89772e162a1434794730d121b1432087750eee548443b891cae1719ec1e483c50c315c26b8487df15115c2611494af0fca1f643e68a6915162a3417d86f90e860e1c39b894321f6559c3d395f50cf628a466e89d90b1229fc27d81b31321418e35b87d915161be43f287cd14d22a343a18387141a198c9f98a412a0a0d2496d95d11286418c87d86250f4d5c1e33193f2ae0b2a64b81ca89079a2afab80c991079a2662ae1c3c92b855bfe14b87190de95bce3a7838d07920f1405587a72de6289ab35c72b2cd513fe177834309fe0a8a9a6cac3269a297a5b5c08516d55bf62be8aa4adf75bacb7cd3db0e6e1bf452156f7943a288450789d114225bd617d8888adbf040cb6f56f38cf61a0481f8a72ade329b42be8a7aa29b007c018914caddf041426956ed85ae0b8c1db56eb81fa5b9e38b96deadc71c5c95756df87860f1c2b484d2adbb293c0ed8abeadb30f241e296810c31570638a95c0ab5b5b64ad68ad0adb31a143478ac4aa730e5c08f9538adaf374c8fb901c85e327e45568a4714de084c0ed834905e15b462bb85810afa27940948aa8ad9f153c41a56cd8a9e2032b65ca9b0c922a5a9f9c1ff27e55b261c189caad8710e4213866f260219d2b5dc64125b5505e37f9416ad730d7452f56ad86d25aa621c84270cea4e92ac9d593140120be85d882ead235a440ed8a4d0c922942b4acac114920d245385691940219244fe56818872007c0168027085e00c41e28bfb17ee1aaab3cca4d10022b32b38ca07100228721c1c033003e009c01883830c9227129f9c3c907864fcab36c43907924ec40fc871d1601597e1e483c7052e5aa2b2cc385211158be4c78a3f14ee29b4b178a6a973f166c5cf56539ff242eaad5ca0b0692281a85dd5ab21755946395872d0fd1593e5668aa5133a2934b178a9695c70e343a78ae327b558ce0fc871d0b9958c6132825d1c8944761e483c5223958be0758616a82f0bd4a0b93daac4331145034129878e0f1409484ecac3310dc018941f02c5584e56a857d156558461808736ac1b0c0417c8a76ac0b1c1437c8a4eabeb1a3c9bf55e9ab7e278aaf3c0310066007c01381e8abb71d241c28345064d5766569956b158156fe1e383c5025213b42dd95beabab10e421383c90786494c38781f72a554ec650f93b11435573e1e483c30dee1c0437c8605157d571e5448a5714820d1c5c855b38afe2aaaad6c683159528ce3408a32ab570d241a28a3cab532e44526559393da0d244f8525387920f0c929504d807e4132a2ec3a328b9538e1cc94e2a1c30bcc8704b0b877a2c2a57dc73315f5549622695248c0f01b430353c188264f02ac8c03d07a52ef62338bbca37b16dc8de5551809a554203bc46700ed52ee35c94baa3eb4a448fa410f88ba043a56fc03915bd560e35c9590a53f10a494f55718b7a5832873c62521cd01c604b962080df01c40374cd5882633527b6c42b1ed9555eb39901ea8a75ac4a295541877a5842a97c3c9078a4362a8bc01f004e023aa4fd67913d12a46a4f8a90aa1b)))) (q (q (ReplayFast.packedGroup 6 0x154c39c8aed169d40e63488c9f0f8240e44ad894720964f6c820504baa02293a81cc69112ea327c707903f084e10dc3e0856b2c0a0f0c019801f0d8e544c3209039209628f47e1860106ba14840448202a0975744820cab30a2e06dcaf4503f8aa612945598b91148d40e60eb83c30c01383eb02820d0f821cb41e18a9914860bec39b8945215e235c59e81d71c1e18043318a0e9c1f58141e483c70e422a4c37a85e30e821dda64fc975043608343488c9f1c1e03ec548904115320bec37c8737128a235c81c8b4f0ebe40fa820c21b2e061bf417d8737128a235c81c904b169e1d0481fc35b067606dca6050398e921ddc32094c91f1b0dbca144b4f94b20f3452f40fb8e5a0f241e3871f02061bd4a1a87410a9a03ec17d8b4e81f71c7c07d4e0f8d221f0464f8e0f086e109c2b8821b020239764dc83cd1381327e4ba86910f821cb421b84272cbe1d0464f8571138e0bec70789bf0e72251446b904b1372040608094349c1f26fc0dc8980993f1a4438e8975193e03ee70780fb25620dbc50e4e0f956636360dc899e993f1cb4b2f874105f61be439b894511ae1ddc320940692eb1a443e089751396287c3318c6581522b924bac21b041a1f045698ab505f61ce44a290af1286224c39683c9078e0f1456083cd153625d4528871f214a1bd453387410f5e1ec463283412a16272c08182b905aa4a82632c385065205140db81b913ca598c4d049758f820ebca7c81db140206e404489a08d23083410d869114f25b8c13c90828d2329bc10d8a770ece1be46c68a71079a19e45358943128a42bc46b869114aa31947078c9f14151a464888a71079a29ac37c89750d6e0f241dc83c7078a1d7c852839f0e3e28fc5058c31144e3e34a7c81db0bc627c414587770d8e436443c874514e65b3c10a86911219363653786f90ece1cb41e483c70e6a251485788d71b1a1d7c852839f2cbe1c6c51f8a6b0aa626cc72e8f8d86820ce272ed4f90d8e075c3208a0b06ba40d26c6ca790df229546c68e0f2e0e411a707c7492096544c535854d286a040c4d94d8d94aa1d2451f90bb2d7628fc52a83c9078642ec5d194f914d6075c8ee4c9f80620d044d9950b020602a45ef95bf0a3d319651f8a5521761d24a7c85e325b530c63af8ff929d621a41994b9f844e4b02188d5bf09ea260a13cc715255d086e188821b04f207a45348a81173e10260db89d9011227cc13d840897a715dca164b9f95022f4c534440990d228a20f4ca6915022a342048a890fd62e7c0f48bd3837226420f4ca81151a00cc00f8027006207a45e98a7c83d30bec019801f004e00c4a01894303d243ec0db89d906c2295c61894db145215dc8bd4b9f95022a342048a8905f6083421b83c7085e0f145cf8c6514fa500c4a182752bce4dcc520834314ae0d842d289d9127657c453f4c658066007c013803117a75bac0f44b9f879200cc00f83c7004e00c4290871717a61bd43ac8a5706862904b6f81e8881300cc00f802700621f4c545840906820d241a28a0d03d2290452b9497132206d463289d888131f4c545840912c6235c3a1904b14fa06e428689908813559c20485770afa15fe4ec812914fd09e610d8a6906222a0421c842f150e09e4140827f13e628a4a9786ab19ba06dc4ec42798afe083410d831114d22a1c3f89291084e10e41e483c7050209fc4f98a292baa0e8c337808504f21eb4899457f841a086c53483110f7e2a2494883c9078e4abc5c687830e32290464f83431f8e3f0470788008437086c3e2821b0fb6086c1b5857f059e0b641db457f84362a3454387d7151210e4217857f14521ac4342827d13e6283488e8c09150a290410a93db1286244487d860f0d9a02aa2bfc21b06d615fc185963486d7109c00f836d06d61e4c5c7c0af15c915fe10d83c9003e0f1c01397090f063b4c047432b87920f1433d8681207e2a1210dc32b171e10bc1888a8107920f1c01383c50afe28a48208b9f0f6604a410d89d9036a26425cfcb8f084e1f3c195857f14522e7c5438399087209c410c96d70cde5ab4af34b9f878a0e641e383b705aa0b4c27687b304e115fe5c787cf150e0e642bf83b7061636322bfc57f14190cae5c787cf150e0c441e483c506562a148208a29173e02246c6c27d13e5327e7fc8a56973f1f2c28f432b971e1f2c188832b0112147a2bfc033003e009c0188b9e86572e3c3e5860906222a0453f83990066009c4f98c9f0aee15fc4ec851f061a047c195917b044e42aa64fcb8f0f9627cc188842f086e327c2d087af0a3e0cae5458b8f0f962a2417f86f90e6a251446b90af1286224c019801f004e00c408f807906561d246c68a568657060c5458b8f0f9600cc00f802700620cac6c6ce5d03d10cae5208a890df2295cae3922920ba0caa64fca8b0f962a2437c8a810e6a251446b84270e5a10dc1e48d8d202e145c2d990230ae23574a6287410ebe29043bc834714ad2e3e5458311086e007c013842f151a1d0c5c789f304ee167c53f8c9f150a3e3454486f90e6a250c87d95f52e1e28a44ec917b011d3e365428a8d150215f421c842f0fc22a1c3558681205d327e13b8c9f151a2a0453f857d15161d0c54487e705fe4e5439c8a2912860e3ca61427795162a343a18a8104ee2a1464f8a890fce0bfc9ca87391452250c1c790fb0f5210242bb812913b1) (q (ReplayFast.packedGroup 6 0x555c1e6897492df039ca68821b29360f144b783cd12e65b64aab89758d022a524b9c0e72d0125be17780e729a2086ca4d87dd085e10e42b086b106d61d2676985208ac3039c10d83c52db2555c3408ab885df039c10d949b0872109c217866f05de1aacb6b42ef81ce5b62151d7011325039e10d80e705460bbc21c84270cde0f142b089cb070650da2b0c21b01ce0a8c1778439084e19bc1e28ae501524ec4a1b439f87860f1c2de93ae85df1f0c1cf82a301ce1cb410d83c9078e158417796e30f06526c54884771f820d0c7fc8b4e8ac31cb43a983eb0546086c1e28a49079a290ca2a96e287d70f241e396fe873f0a8c10d820d2dc61f1484142ef84360f14a2a42a3ae16039c21b83c907860f1c1f5829f05461f441cf82ef0e922b3453b8a990e3642941bd85070ac2267c2dd84d3036609fcb4389e3164628da3a4c2ef073e0d041f582a307860f1c5c8874901ca2a6c38d85bd09a51d2607383eb073e0d049ed8801172225140eb88d70682175c21c8427078618043208675048e1b1c458843c87ab02f486e42ef873e0d0407383eb05461f4438583d505de29dc9ed8b91128a129446b9513136629541ae8a0a85df039c1f582a30fa20e7c1ea870b06820bbc3a48acd27b6251485788d7054a12944e2951314c60d7450d474981ce0fac15187d1073e0f54140874913fe022424d899f0366278cadf851c8e931c2c1a093db1722251425280eb11ae544c3a48089130e26041ae898c8e9327a44d3835d13dd0f561a08acf15a629e45c880eb13420a040448a00873f086c1f582a30fa2175c1cf874915a629e41ea83431ff2299a3a4c7d1053e1d2453b8349078a175c1e1801f078e00c47e084050b7a3edc4b78a990582141c38d8dd709a602a4082496f803e00c41e2849b094a433c7574749853e175cb2983d5878a3f042028b910b7a16ec7db83d51f890e7e1f582a30fa2287c3a4839f14391d2614f95aa873f039c1f5839f143d1a461018600873f10e41e493db10022e444a281d711ae2c0438d8705141e1294a898ff914110a8e07387f105461d2450f836913950a8e07387f10732007c01382a312de26fc1b48a1285470fac38280e70fe20e7c56682f50e72251485788d712e60d0415181d70d220da44e246918872109c1e4801f0cea2c04572871b015e2a5c1ab8ba314c50e7e07383eb043611dc1cf86911f820d1c9c146918fe2539450e439f81ce1fc42138439003e25cc348835506ae0e7a348c3eb0e0a039c9ed8945215e0bd44b98341054a039415188d70fe21a4404496a906d20cfc4dc8ba313611a460eb87f1068210e41e4897506d21a44580497581ca0cfc4dc90e113010cfe21b833e92e7039c3f88749873225ca348c71b0a410fae3a4839907d61a444b9c01f004e25be8af8be7011d1a465038369135d0fae07384270e9210e400f83eb06061c741e483c30d211d26073874912de28fa446c71d07920f0c446474992ea1d2407387f1140e0f241e1801f006225cc4f681f70c061c6c044810b135e16f481b4973850229323a4c0e712e625d45268a3f149e1d2414089ec8e93291c3a48a3d140e0d744d74a47868207943208a0703ee32744d7497581ce25ba0f2c6f905f6079439b497381ce29444b7c71d07920f0c441888d83fe180a441c71d0fff10e421383c9078654aa348d6c30bf90fae1b18365073f19d45c740e78f9e1f3434883af01cd0cee39683c32cbe1d7cabd81ff1411039e073833b137d0cfe38d8b068677327c07389af0d2225d464f80e7138e0bec39c8945215e10dc3e09605167a0a94072833b0aa626e4583871b181a06e404489808677075c39c894511ae58143e0820d0d6e1cb41e483c3078e1de436387410e8a190437a8c250936180439040e792ea327cb0286910e5a2bb40738ab3149e0cec532875f073e06dc19f89e286770e143a4833b157e0fac3ff87772a26178c2a68a1d167a02a443f88932d6e0ca23ffc95b11062cf40dc81db133e02244ff43eb81fa363219dc20d07920f0c1e3871b0dea55ec0eb8b3d100a25740dc9513133e153407e84d281cf25d464f96050d220bec39b8aed12ea327cb02820d0d221cb41e483c3078e251485788d701ce1c6c37a87412af61de40eb854d167a134c52380fd0372262a073c94511ae1a44576849b12ea327cb02821b1c1e2ab40738a4907d61ddc3a48a3d0676281a1f5c54d1286224c3b485e32ce202a419d8a3d070a0ca40dc8145220e262a19dc75f06ba0cec0db89d281cf153c2a6894511ae42bc4a1889305f62cf415281d700860394073912d115e0fac32095af142a576c05496b904a50fae3bb874914be326c50a40e7928a42bc17d82a501ca2cf402188d70f820f241dc83c519b6178c0ec87770d9e1d143a4888d193625cc4f790d914c225bc1f383e507d6296c46284f50ffe039c4c6496f928609d44889471059606e426e898d09ea296a446c1d90bc6010c21c842707920f1433b949f21b2285c804896f07720f9c1f283eb142222343fb84f501ce261a64dc0a919352ab646b90af155a291c59e8a130bc602a43bb87490e8e2974a22835d1bb1383e46b90af2c0a1adc3bc86c72a261d043a28c25167a28f4b38835d0676274c0db8a46984b4c2c847944895db25d464f960504361a443e083c9078e383c1e690390e422a44b818c25214a) (ReplayFast.packedGroup 6 0xf0c1e287150bfa221ca2a8b8c910f086c1e2940090ff501c1e18033003e1a423d2c10107920f0c3d287150cd217f2402c80513e91eae53b8a6b14da29ec3d589d6900b27fc4fb8a03139e1eae5e1888887ab10dc01883d502b91e9607387e9073e040421c8437003e009c44687ab011e3b4c8af83930ffe0b64a7187650e361e923ffcacd13fe09f451b47ab86162f9c0fb90cc8f4b00c421b87e9003e009c047915f072e0e4c0b184272526428481b8749adb24de44e289cd138626c44d7868115c50e7e08080e707920f0c3a487e907660e7c3d281f706d2318c3d586028c0b0da41e483c30f5618123d2c3410872109c1e186750ffe18043a7c71d03ae59c21cfc0e70e921f9c3f4810108720f2400f88050e9e1b841cf954f16010e7e14b8369073e271c3d286f90dfa2a6a1cfc6e1052e0e7a402c3c907861b6430185fd04865aa23a7c0e70e921fa41d98101087210dc1e483c70e9e0da463183550eca1bd43d5c6f70e36271c3d2c369135e0da41aa834117224f6c4a288d7136226e44e584a52a251d3e3a496a902011d2608083c907861c543c985fc8e131c54ae1468da93e00621afc9890d1e266a177c5a509d90b2637d86168557253408a88030269040617781010e2e086c07383c907860f1c01383c528aa500437a87410eb20aac52f8ac3157e0e343c084d301ca428409f822913324ad418087391286253487d88030f4e57d409a867b1462044c66e89e085570bbc0808717078a086ca2a83c9078e500437a878104360bbc0808717078e0f0c00f80270062134c850813f0556041460489aa85570f0c38b83c709a60f14a0094550066007c08182ab041648b45c6943685570f141559455171a50a2155c3c528aa1c5c1e483c30066007c1e380310f122e242699437027e48b4157820b06ea4ce2080c35f01ce0bbc24d821b0872109c1e2868d0596040414f870905560b243a488010bc6076ca1b866f0d86091c35b95572b4a421c12e8f95080a3e2a3a4c29f05921c244e38ad306d202a41ae87eb14ee29942de817b15ca05143209658859310e42138033003e0f1433b820b245a50da155c29f078a0b2c00f803101ca04fc0828b91133e05c45698ad505e656943a18c0f213221fc4438805102a43ec401895d20f204d43bc91fb059253b2080c3c504360d7c16580e705de04045298749286a040c4e64101878a086c1af82cb01ce0bbc3468439084e0f240138101149e1d24a1a90a1055e0aac86c922d158e50dc33786c3270a555c3478a3682030f1410d835f0596039c177810114a21d24a1a810313951d2621b84270b7a212ca6287ea85973f042028fba8203039c1e282ef06be1a3437d8735128a235c4a190fb12220f2400f80270e861de43bb854d0c82192491685e30202023c16590d901ca50d4b3c8a4b0d8a19ec48682c70f4d0406019801f0112040410442cb8df61cd44a68803128624441e4801f004e0f1404790d90e9259e44c58a4b0d8a0c0433d8135059624323a4c54d286a07cc08189aa8d1b126c5618abf15821be439a87431286251487d88d70ef21ddc2a6868d149250d408189c08d1b20045c8930b115e22b489190792a9a4b143d245898b122adcad989e68b1316244ef857d13b916262c08589153d19e655b89a3036a279a2b0c357015d0e469fb8f7086bf1a3412a821b01ce0e443f485612a2e0f1411486b706be0bbc27785bd0b7619e41d78a7914ee4514536898f05121c041f3861710f2400c7fe91712a991a3607383910ac2545c1e483c521b208a410d80f52aae0ebc8a28a7b0d1e289a33cd695284627022b0c35f0a0e0bba1c8c35f06820bbc21c84270fca19bc28380e704360f2400f8027078a023c18583b705be0e549e586212aae5b5cad68a3486bf0d0407382ef086e007c1e38027085e0f143f5820d07220d7c07ec30d22be03f41c994e32c3213040be43918436039c1a082ef086e109c019801f078a15c41c88101011208246069674872310dc3f5801f078e009c21783c506bf023c18583b705c20e5c2d292a085df086c073970529a20bbc1af83910ac20f344bc94e10df21d0c1e483b9078a18643629557152a190434786890cf2531c4a1894521f6235c3ba877706821a342d587e52106559c292896b23911a363a487ea8ac35c1410d8a9312f60e44a7086f901ce53443a1835f0872109c1e483b9078a158432086770c32555c55c868d0d121cd44a288d70eea15444068e5d101e02a484c95a48ac30bbc1af86c487235c1410d82ef0fb6420c17d87d901ce534421b83c7085e0f142908517127615dc2d28e5d26e60d84b7d96bf169d0d7e1c8970504360d7c54986fd0cf60bbc07394d1078e0f143ec87db21060bec1c385170e6e24ec4a18577278d0e46b82835f15261bf447782ef01ce086ca6894e10e860d7c33d87a726fe1e941c38391146215dc53894c10fca45ec290435f8cf60bbc07394d12e0a086c1e6835f29c21d0c33c8943122243ec3d3937f058e28ac486939515290d7e10d82ef01ce5344b82835f0fb6420a1afc6fb0cf60f1c1e282fb070e1cdc4a187d921f62f4c3d542ef81ce5344b82821b087210bc177896f21060bec1c385610cf61ac44b983cd2ad6250c87d87a70e9e2d3c1af8a0e92e70e1c54988e3128643ec9a6835f1429158607396d90436526ca6883c50ac2))) (q (q (ReplayFast.packedGroup 6 0x140c27b87dd03b628fc5218a4f13da1bf43ec82812c9d076e18b8031003e042c14782a7128625144a690af1006076c41c80eb131e26143ec8281133920e654e899314d627d45478725070e583408a888b0fb2084cb6c8a9483b715940ed960d026a20e408a8a8e83b7267c4c2947503b625744cc48398e1658348708b1d068240dc50842a78062007c085856507920f0c4c4870b12ea5834075896f107242bc15382a503ae0d0481b9573293d26269ed8a9892df25bc53b898f14da0bd458e496f95c225bc58e8975a7b6267a4b7d3db154d13fe08085110fba25bc3ac8503137226bc4d989810e1613fc87090af128a143c9ed89c692df04044b785110a0625d24bcc087190d25d6018801f020a26e44d78981010e03ac64349738066007c1048871293e3a4a4b7c8890fba040400f803101160234082831711de257638a83c9078600cc00f85fd0c061e4c334924091df007c01988af841222b6606801891131cac38688aa9107144408548719a5e2822402c3c9078631f2348c375285117164d784ff868626c221fd5351b7d0cd60438cd084f300c4396875307d604041e2808b003e100c04687bf041a5b8c08588ab21aa09e43b3801909fe021421f922d10e20cd454989991492229c30480eb11663b0c9df8e2089ff09e4396875307d622ac86a8019293e00c400f96e302161e5c5c49037181910fea4f83c5010a402480e8e831d3a30340548e0a866b0064021922d234a2a4c55f89fb13322ae431285c52a06084c60342f3886e10bc3d7859e85472b3c53c8281140104061e2821b01ce5154080872b086e109c1e4801f078e009c39d873f0dea1d041518b8d066a494c179808f21421434949839f048640da1cfc72b0872109c019801f005a009c01886752482080c3e3835b087d0bce073925303ae19041e2821b084e54bc0fb81f9011257549fc87c70fc2555c1ab82f315ae2b2453c89a10d1e06cc51c8cdd13c90bce179839f14a6292c4c5868f0366288c66e89d2873f1c1459e93d90eed0bce51f898f0e0a0bcc678877686af56ac50f4335878a086c07394550e560a8c5c683c9078e1cec37a8101087210dc21386770cde02a43e386c3018e1d941ae8357066a05e4b32817e866b009c2178155066a39940614357854610e41e2821b01ce51543958b8d084e19dc08083c9078e1cec37a84370cde1f1c3b2835d004e545c850850d252640da151c0e7078a086c1e4873b02020f0ca1b85fd06ae0a8c3e3839e85470d5c1e480e704360f1439d83c30bfa1caca2a83c70dea1cfc0808439086e00cc00f842f0eca13fc3ef87e115ca1b1405486912a5e022435a938504160d6c15c810321062a440dc82a28d230f1410d80e70066007c0138207214259d458f949e89ff0d5c1e480e704360f1439d83c30bfa50dc080839f98ca4ec21abc3c50436021407387d30f7e5a04b6c95572b5a09cc0efd6d714690406073872b04360f241e183c7078a04040ef870d28aa1bd45c6878106ad077e08080e70e56086c21383c9003e00c41e2873b28aa513c0ef810d073e569472e85d707860f1485f93ef080a22c47fe439f8202039c39d872b084e0f241e2821b28aa513c0ef839f24ae494c72e439f8202039c395821b084e0f241e183c528aa1ceca2783578bfa39740efc3c3003e0f1c018850d2ddd04060808ae51356039c395829707920f1c38986f5087210dc0ef8b8906b21d943e3933a83bf009c5958bad214104060738427003e02bc0809257048e532a080c01f084e02bc073941d053e086c0138031078a04040478107045207cc24d94372cea48b40ef90732615040621380e7027e5072073c3c9078604041cf95c106ae0e7c08080e70436109c1e483c30066007c01383c5110613fc33193f9011e500410186190c061c6c34887eb0b7613ec402917b22012016b7b87aa8d23007c013808f0276083421b8033078e10bc1e287e50a2e24ec2d2839722be4b0411380bd018e06a4302c16b2d6913fe4418357084e007c0138ae5011e13fc302839322be15861aa85608c0b181405489b3138e0d5c4d389af13960bdc39c8945215e04041e18b3d03ae1802302c357003e04041e180330d2113fe080888306ae007c013808f21422b9404283c30066181434880e702020e7c21b80310152058444487eb0b76141c27d81ab100a1eac4e382f70e72251485789af13622bec27f4889878e00c41e287e52a720cfc8bb942c8c0b220c080888915ca02a4120860506f522261ab93a50201220e080940702021c741ab839f01ce086c1e483c3003e00b40138031078a198ca008603011e428421f93b906b626aa1abc10104360f0c1e2940106ae597c0fc957a86af086c1cf8101078a500404483c329e6083407383c711120d5c28e85210fca16ec27682d505ca08d40eb888286af10e421b842707920f0c1e3871b09a6173437a944f0b7a08cc3b283570fd522261e29401011210e421b83c9003e0f1c018810b020a1c6c2e681d704661bd43b2888306af0d5c443d4e3076d220e50f95ab2ce11e965108a1f142227445998a0e8e9f269c4d9828113890b6616c94e2873f1e941cf810101ce10e421383c9078600cc00f83c7078a221c3f487e70cea220c2fe86012126080c3a7830b076e0b841cb83930b7631142768a53148a290c4e98b3314a1221e080821b0792) (ReplayFast.packedGroup 6 0xf1c2178031078a042c1b983030d210e2e0168427061e10e400f838b0e3a0c0c371836506c602bc33b8ae48dc710dc1e3842f078a1a461db82e1072e19962d28ca687171b6c0168437084e15ac18787e7011a0f0c1e3842f00620f14390851b0716158406286650c0256146328b7702c22ff42d284ed0cf30b548d64665805a1c842eb86db0d6e100c33186c316ee281c01683c5188a3f0475880412ac61154228900a8ac32b940c0866313550e2e0168437061e0f143f387210a361b64046820d078e10bc1da838b15ca031c361948d0ac202f432fc5a525d213b22b0c033004e10bc0618227254a04a21c5c3b507660f1401687210a36175c36c808d041a1adc20184370066007c013842f018a0dd42b096b518fe198c0b5948d04e6089c50e82eb2af21c8c088951513a223e44f482ff2a1a197cb7c9563129e0104021838b282e28f232fd3631ce915861e1860104824e92187c73b005a1f84187872b087210dc16c83b726762b941ba876509ff08344554375884e007c2b0436d8e5610e421b82970e2622ac3b2835306da2caa1b9c01f0062453a1b6c30f003e00c4130810b0e26221a15ec2bd0066007c1048019293e1a443a7436181d6505a177c9a5137e06d44c042bd87920f0c3dc42798372266a0edc437085e167cb408fc71f8a076c35d8fc883b72ac4b7e8ad0805b0bbc15e81db04f20404201802d0fde4a441b0837106da1e443bf8b8d07d6021c7e08d6310e21424b5e80a9190e223c61d436d83b609e4177802d0fde040438682bd06da4f7c046801f00663194103436d83b609e4177802d0fde0dc4080808d06c20af42018805299640d4438949f1e5e0db481a887086e30a643ac888886db3f1c7e08085170e38da1b0c2ef03b600b494883c9078e08343c1402d857a076c0808403086e0f241dc8033003e0f1c21786b7041a0234384802d06ea0dcc66f87930f2a1e0ca4f8ba719ca335c66c8cd3198a149422985ad2a7500b608081db05ae2b94080808d0e12007c01982bd03b60b5c21b842f04f20dc42d28c65040e167c27883610fa6022c042836d041a0bbc2018427078e00b401884ff0d8a042c438949f294e25cc7e086ed1e790dc608081db05ae1f4c1e383c506e2197c27682d502021c2404682bd0066007c57280a90cc9197e080808501160af40ed82790a361624b7381ab02ca2b921b8c10103b60b5c3e98fc50202022c38482ef057a076c1e383c506e2146c27682d5010a040404686b7057a100c019801f0cbe199610394f50d19197e0549017078a381401e963f24f639a21b8c7172dbe32443ac942910e10db639886e31922146a16bc08d041a100c21b8033003e10bc3c88b8d0cca197c16b8ba7040e022ca7a966b293e126c66b8cd916e6334a177c2ef06d7023408042ef857a0db4b768565057a0f241e18ae501520bbc3dc8033003e081c00c42ef83ae2014a7b949e8593584c55342bd83b609e415e82c90fde040404682ef072a27144d3827d13590bbe0808371011a022c0ed8279057a0b243f7836b010a0edc16989bf138a26044d3827d135a0f540da8bfd13490b263eb81db020226fc4d981b90116260215ec7d3041a0dc40ed8279020210dc1e4801f078e00c416487830116021433c871907d6570c3ac878102c20bbc072810709e20af2177c437078e10bc1e294351706146c16a90fd05dd19e6164820d03b60f2433c960f0f02357233cc10101160f1c10683c905921e0c3ed81db04f210dc21783c50cf20b843d583a107364e6427685891f8a171456d89d68f5719e416f82790062007c1b8802d004e0f145fb80f50d8919e608081db04f202343ed803106e202141e3820d07920b243c18437085e1eac33c85a509d2496c0d44679820209e40ed84f1011600c421b812902ba25744e38bc32df2250c87d867929b64c5c4ea495d95d226fa3d5c1010116076c13c803106e202141e3820d07920b243c187db011a10dc217859f0f5625742c447ab886e10bc2cf80311f8a1eac4aec1ab02c21d6484a851a8f5700c400f8105086e05743d586f70db61c5cb178e790b891eae1e183c70f3e134c2e287aa8593076c1b88279086e10bc5d382e305d21cc404281b105910dc60808033003e0dc4106808d0cca197c1038793171a0b5ca7a88ac86e30dc43958565841a2e321b8c1db04f21fbc18bc793041a5bb45c642c98b12364215ec981138e26ec16489c083b700c418b81db02020af41b887190a06144400f810705720b5c3ec8297171a0b441698279087210bc042826f0d625b5c4e2431783b60af40548565052e0f1418b8b8d15c90c5e6c38d731aae444462442bd8202076c18b87d90062144400f8503020e431c38c82bd05720c143a742bd83b600c418b81010a22007c2818107057a109c05782970b56100c3b383c9078e1e543c1895d0bae1fe461f495d8066007c41c42bd8e320a5c1e483c7057a0aec16b878290730234103431783b61c64080851104f25b7c3ec87dd0faa0c5c53d8a6b14ee263c53a9503128643ec13a96f314aa0d843ac89d707d657c43988a6c89ff0dcc38c82bd29ea059487e431783b60dcc38c87d5062e5b7c08084f70b7600cc38c827902020f241e1801f011a02142fe820729ea2eacb7b4317852e2e341d78d1e854f29dc4c78a6d022a3a520edc101011a13fc28882790a1e)) (q (ReplayFast.packedGroup 6 0x1adc21b84272526175c1e494d30b6a02bc06294a124ae4fcc72a85fd13661b6c2e283392b3a0cf22dacdf5161236b2177c02d05921fac1a982ee80070404201802d020610dc21392930bae007c2178031078a1cec9ef851509fa143c2da86b70f8e1b0c2cf88f90006041c1ea92570ff237d46d6839f8082558a001c02d086e16d43e3873b02024f7c361808d299a143c27e842f0b3e1adc28a873f0806040c2139293073e000c0629551035616243468749202e408c6828e7c8e930f147fd8f111cd22cc47f9468da036409c74093311e51000e2eb87f9000516d6080808d0a2a00b439f873b27be040c21b8427252610e400f8031267619d49808245021606042b0c2c90e9d040e1e183c92126190438d802d059200cc00f83c70202142c04685030a121fac3f88663040626ac08184d30a9a0c3c19d802d0592411c363895b128e137c5598d8d14ed137e16486f92c221cdc17d898e861f00b41648a7929ba2ad2164c02d07920f0c019801f061e1a342b087e101ce0234164871b2126180c16c866304060c0ca6285b5067d0b2626f80330ac21f84073808d003e0c3c16494c504121a3421b87cf085e0f14278859f08061adc24d9003202e00642288c0289bf00cc2b087e101ce023400f830f05925314104849b08064f5400c949f01521eac6fc42c989be15843f080e7061e13c4346850b08061f3c0168437084e15c43a482c90df21eac80892ef0b5e2a7c30b89968f57137c2b087cf0d1a1f84073830f09e20b2437c850b08061adc24d84530b6241a454f89970082185a3a4c68d086e00b421385710e9215843f080e70d1a10dc3e7842f061e13c42cf90228e931a3421b85610f9e10bc3f080e7061e13c42cf901709be15843f080e7061e13c428584030d1a1bb42d98ab3153e265c38cc6f90c2d1586187802d0872109c0808719298a1d243378691011a15823a4c30f09360404201871927aa00b41e483c30e361d2405487ab06d20f3c30147ab861e0f241e190928e9310e421383c9078619d48494719861e1a34080850b005a0f241e1801f00621c6438d833f020a45343a496c321251d2621c83c906c60abc5804719884e10e4016866f0e321a3421b8571205226fc2d9901c8e330e0c26f469186d250a226fc30f005a137c56986218a12040226fc02d061e1ccc0738621011a142c50089a105fe137c3488ac11ab62534401850b134210e421384f11552045409a80e5139650d433286770ac11a4604683c9078600cc1e390930cc61c6c30182d909a656042dad489076d137e016868d061e10dc2138571298a29449ed830f0e66039c278802d15522534482894b10ce250c87d830f086e1a342138571298a29442a68ab50e66039c310850b1342023450086b70806126c21787cf15ae167cb6881b509be536c2da89e514ce11446018b27178a28e2310c73301ce1c8c346830f005a10dc21383c9078e00c41e287e70e5a0e64278850b1552268418081150e72253c3a4857109861304a6290a514a2299c147869114021c641b480a9041a0edc5ef8d5d05a61ebc3d686211ce62b2405e821314720e244214749805a0c3c3a48a51298a272a3a4c02d0e66039c18784f11552142c4d0829f0dfe272c34887190cca039430b4719805a10e421386e38cea1582348c733011a039a346c30f0a0a140c073466586d240da21ed6cb15250d864ce864913310d4e28d8d1302510c3e21e8353061e0e640168437084e1f2c8af83b70fa20dcc181830b0ad6158481b866503ae26e44e3898106c226ba332c3c30c0222b22b0c3c32b0a1804346443d861e1f441a08353061e00b43e5843d06d20d942b08a1f06ca0da43e587cf143a0d0450383c327b6251485788d729f21b1c0eb8601276115862b0903f141d15860168a1e887b00b421e83d587aa272a21ec02d13960c3c1a987cb0f9e00b421b84270ad6271c21e8383205110f61a083c3280e180459c89ae87ab49944dc438f8d7640aa1bad02b0d7640a21a9c30f005a10e421387cb01ce02341a983750f9e19d21bac399086e109c00f803118c61f4412380a90ad6457c0868355939626bc4c089b92a0e26fa1a9c30f0f9e0c3c3e580e708060e640168439086e109c00f80310cde19d463187d10ad60d4c085810d2d5a457a1a9c5d707861fe47008daf094a10f40c089b8861f00b421c8427061e1f8c3f280e70806144404685bd0b7613dc1aa866f0cea175c1ba80c706a60e541b9838b8ff238046fc86ed1b5d0d4e3f187e5004e10bc061839706e6318c1a996ad206d0dd621c84270cea19bcb408437078600c40628247048a02a4b768e732af609cc0ae965f0e921ffa1aac30f005a1f8c07380850fca5b64b4085112dae2b34567835515fd0dce00f803102160dcc8c3435595a22a5c4ce8ac50e8657d44af950286a7271c4d38981139a26bc4d689bb071e2dfa187c101011600b421b830f0d2259ac046820d08720e2c1ea88ab0eca0d4c0168439084e00cc00f835506ea080c57285cd0ced0f560168437084e15ac187869107160b643f3808d041a10e421783c511025bb41db88ab05aa0b4c3b286e30e321584062866507aa2504362866311dd199621b83c7085e0f145fe86648ac300cc00f8561115d1c660168439084e007c0578ae50ac219da371c437078e10bc1e2817d02aa1992348c437003e) (ReplayFast.packedGroup 6 0xf1c8528b2b02060bc2080c3c9059200b407387ed078e1fc439d90a501f6086c27e8515086e109c45b92930872000c33796510066007c01883c501ca041c13088ab0e821ebc3d6810103ae081c66f80a9054e0bc41518e051c1638046f78e0d0ee618944bf959a854703ec01e87f90146203c3838091005a0b2421b842701ce03ec10d88b7252610e4001866f07720a8c6cb9031205a40a46c9964512d50a8e383802d059210dc21380e701f6086c45b92930872000c33785d905460dd46c28d8111ba2a92151c02d01ce0b243b982a285e30f1401682c9086e109c07380fb043622dc9498439000619bc7e38fc51f863eec6ec8fc90a4a024401e865501450a9e01682c901ce03ec10d88b7153629ac52c93d5068a3762080c02d0592039c3f687ad0062007c3f88f3f020105562a990288203109c21c8003005a039c3378a0f143e286c509855306e903ee201810081cf039c31082c901f6055415382b5837226ca153c0e70fbe26fc0aac02d087210dc16480e70f8e083439581010e7622ac3b287df085e13f42cf84270ad603ec0018ccd02aa06ac062808502fe0d7433b42758aa629e20f2c35f134503ee01680e70fbe1f1c21b8427085e040428a84fd0a1226844cb89a30b3e265494989930aa615f481140e7841a000c01682c907920f1c073808d011609d43f5872d257a0a9c18780fb1326267c4c78999130a266c17d84df19b6252c4c588670e3e4e2485288ab0bc626343a081e481f7039c046808b04ea1adc164802d0fd64af4153830f0806000cb0680fb14ee29c453589f114e6137c2788943129629b4488886728e64e241f68c0314164f544d980a91bf103ee073808d011609d4164802d0fd64af4187820d000633340dc8353156626fc55786f905e20ebc07d42a781ce022c164802d0fd6126c1a98ccd01ce022c164802d0fd6126c1a9898f132e06dc4c1427581ce022c01682c90f9a140c13a8993133e263c4d089a30e06137c1c387431286251487d88d726ee19ec3628641075e1dda13ac0e7005a0b242de84f70a061f342d5808b08061adc1dc960d04ea25fc53c8a9b15a62aa456b872307021bf424181150c2e0e1c46f8943094a160c2c390111b0218b49a4427581ce0b242de84f70a060234001827514d62a4c54c89f5151e1bec66d86171486283c0728b35137109d6164960d01ce02341e2808b005a1f3428184f70b7a0cec0c185ab000610e42138033003e09d453b8abf15aa2a9c4e382a7163a039425280eb149e2cd433b8207010a48b41c58ffe854f1d0c1c383c9078a20dc87d93770cf6287430c80a9158e32a4afa8a3684eb039c27b850301160b241c08943128a09d446b833d14da0a9c241811509ba039425280eb056a26ca19ec0e7078a022c2818381128643ec04687cd09ee16f419d83c9067a2aac4dd83870e864ddc33d8a110c3202a45518ca92bea28b219ec0e70116140c1c08945215e4dd446b894304ea43ec38185bd0f9a16ac20186b70772120c08a8617120e137407284a5056a27344b683870e864ddc2c18775191a404215ac0e7011a022c01687cd0a0613dc2de833b030616ec2d584030d6e000c21c84270066007c19e8677040e02145d581ab07161fe452485b502d60ad21c5c3c317e248b497f9012867b319481b864106821b1a19dc003005a0b2419d833d13b627844eb89e513c627744e786fd0c2e336c3d289a501ca2cd44e9433d83660cf21c0c02d2a06137c54d433d805a0b245358a6d14f22ccc53d433b8592264c4cf898f13462654b7a898285df2a5c1408a6a83cb0d140f24103859200b441740038bae0f241e1800324a6180c30086f70e361c7408182c9005a039c3f884f70a2258bcb278437084e4a4c018801f021602348fc8403071602a419e41038006494c073840307920f0c301871d0e361bdcabd86010bae00b4164801f00620f1435b86c30cc60d5c045810b020623e41778379070248243f584f72c5e32acb7b42ef9f820e7c75841038006494c07384030bae00b416483c30c020f24301871b011616ec38e87eb06a600c400f810b0d8610dc21392930d6e0e2c018801f021610dc21783c5018a0bbc76686cb020611f402188c71c264e3474b42ef8082040c80882c9094a211a081c3c52ac6115422884571cdd000e01682c9078e040c08080030676083417785bb011659ac3f587b30f5e51fc362433b8006040401682c9020610dc213929307920f0c00f80310fe2144427b808d067607fc085868d0bfa090c81b85608d1b07fc16486f70bee58bcb278c65067b0a044d3433b8872109c33a887e85df000c0808403005a0b2408185d70066007c35b808d01160bbc19e80a9018a21fc101868d208e1eacaa881ab06761fac01687cd09ee1e923d5c341005a10dc21392930066007c1e383c524820b54276851b0b561eac0208d0920224bbc80b47ab9d863b5c08c8e208d1b04041e2802d011a0bbc19e80a910fe1b0c47c80c50d6e100c0818437084e4a4c2eb868d0f5640447e0901702e258523d5d56308fa000402088c7103641bc3a4ce5702e23882346d01f20163a14817805f24c10fde02f9084867b040420185d70ff2052457242ef8202022c001810305de13dc19e802d13720fdc4dd89c71302129430b433d805a0b2408181010806000c1e1808b05de16ac018801f020e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac28b82f112764abc3ac8577151a5b0452b40ab81fa29f41538a890dfa2a1c13081010e6a03ec4a188ab21f61d0419e92af0eb22a3452b80ab071a28a419587a6867b03f453e82a715121bf454380030e6a252c47585bd0b7625dc21c842707860ee41e28a8b067a19bc54186490bce3f447ed8fe91fc6170c22885252c3d0cf613085bd0b760cee0018439084e0f241e18fd91fce3f842fe86032a6219d4122824329aa0f3a153c01f004e0cec1788513054e5754047433b950e03ec001826107864abc54696812db2492454242f1950203f453e8437084e2a2c949855305e10a9e00187d515162a1c21c842707860a9a130c73b15121bdc39a89452192252c4758a870dee040407e8a7d0006007c018826101ca12bc369848314fe0cec54584b1150213ec085871d150619242f3433b8db61bdc37080030792007c1e380310e2a2e343c183eb150604342f581d7206a2832130c101067625148648a890dee03f453e8003078e0f145458261095e12c42418a8114fe16ec27d84ed1322044474a433b8dc20f241e3878d0f060cea130c0fd086e109c949826106820cee4db903714190a9e3378a830c923fb2130c00301fa10dc21392931516251446b86f7150e29f421c8b1b136e098438e8b350cde2a0c9d88fc72a220d6c52b4261951603f453e89b70aa62a044a18893148203ac4c882610e862a343e88a6920c602244f94261941a40dc33280a906ba29a40bd8a57070a353207ec0030872109c1e180fd150e098437b87170e761c6c38f84c915162a243378a8314820bd439b86491296251475e88eb11ae17b42f382a10d9a1dda130c0fd01f609841e183c711560a9c2a684d301ca0cec28285071512264419e830107920f1c3a987d1214a2a2c5348a570df20d1439b8945136e42bca1194fb14810cf607e833b0a0e26442828a890602007c0138b81011d0cee13080fd01f622ac00183c315020cecb718759151a295c19e835f1fae15f42c0857e86bf15dc17994db09e613d44b28a891322251c1af433d81fa098407d88ab06761d6452b96e3151a2a0415385ad29b625944a3833d05e613cc27a8a8913220d7e1808738867b000c1e18fe6867703f4540826101f622ac153800307860cec19e83538b5a3f9a19ec26101fa03ec455833b07860a9c54080030b5e3f5a19dc2f30f5e582a153c00307860a9c2de8fe0854f0a9c178c00327e90a9e07e8a81150e0f241e284c30f020aac153850d09e618644c88a7f05e62a141788a8d0f9606e453442f180060f0c2be86811fd50a9e07e8a8b086e2c1c1e483c715121fc43f38d2b214a29045968a568547000c1e183c51f9d03f600183c5078603f47e74155959a11dc55940fd84c2000c21b83c907860f1c01883c502aa143428384f5027e305415387f10fce1e8415186db05e60aac3af84d3160e23e430c80fd0436058c7ec8ebb1fce3c1c23b966e8547098400183c3084e05542838c15027e0a9c21c83c91156357438d866f1fda0a8c7f040fd884e133c64280fc82ab0554130801f004e023c16480030872109c1e182f10e2e1cec38d87f10cde3fb49d886bf0d220e0c56742f18786000c69c88ab05de3fb417896e30f025a047f08fef061f1ae42d98ab085e30f141e490d900060f0c1558fef0d722ac410d84f30fce1ebc9e642ef8872109c1e483c30efe19d433781f70c050b2600183c31fb10a9e1e183c70e2e134c3c088aa85474ec42a687110fe21994b6441558936000c21c842707860f1c2d585050b7616f415184d30e2e1c6c33782a71d6e3f547eb8fdb081614940aa93b111724a34099894d1bba1ce405489c6854f109c21c83c3078e134c38b871b0cde000c7f68451078650d400182c91d721afc64b82a685930f0c1e384d30e2e1c6c9d880031fc2114424d800307860b2435f947d138a02a46f042c988a214945b742ab8f5a5a02153d5a915990a8e00183c3182a098426488ab01ca13bc28283c9004e0f1485090d9087210bc10d82a3154e265455183010e7225344018135022627747b280030786337451686831fdd0a8e1f38ac713360c04155873884c3000c927421ba7f62a920aac36113410406543800308720f0c217872f0e5a4f245428a8d0d02350a07dd25100070dac00140e787920f1c1c3838515a24294531402d88a2592499f83f28007109c21c8003005a039c33783c501f604042dd8085018e040c9d880a92d91040e8048e83205a4b3480e4101805a0b2407387f10e761fb4b28810302021eb427f4103805a0b2421b842701ce03ec10d88b7252610e4001866f13fa28044fc89fb13ea19240aa410187920f1430c82c901ce0404562828114e5040608080fb0436039c01682c9086e109c45b92930872000c3378213020609841519029276202a40738003005a5b22151c0e7059212941774261884e10e4001802d01ce19bc76e8ed5276202a41ea410382020b2401680e70fe21cec07d821b086e109c45b92930872000c3379651078600cc00f8c9311561d04081834104c23b7476a8daf12720f5466f801884c309842138439000600b4073866f1c163804252843c84c3010439384270872000c01680e70cde1fe49ea888f0e0e170425090291b02439c1c7952d2271040e164802d01ce1fb43f8873b2ca20f0c21b842701f6086c45b92930202324c45587af0792) (q (ReplayFast.packedGroup 6 0x640f493b1004e0234019801f0412337c1b1874e83d300640198027011a18240f48641003e082415886c5041a000c21c83c3085e1ad43d68d3d115507a6013808d041a000c21c8437078600cc00f803104aa0064103820919be0abc12082b106b205840f4821b0d4634f4581421b804e1adc201800307860f147e98ebf1bce50ec7ee41e9804e1adc2018625043611540f49468843708340018439086e0f0c1dc8d2d1d6e377478188ab15be1d943d78fd683d30f0c10686b7000610e421b88c9119e466c49691810f421d9445580a51869079600193e88373000c21c8427078606e433b41df804e023443f41b99a7206de69e8b8c82ab000c3c983c31a1e34445c640ab87aa3f82013c0ab004e05520bac1771095055635b800307863f9c7ec8129878a000c1e18fcf28f22324463919b103656c473080c5022302946f1410184f629da07ac62500121932013c3c500060f0c7e78d3d0156083435b84370792007c013842f0b760554047822921b2440c27481750b4a04043ed87e1072e0c2c1db82570ef60d0400c80f51fde116c0f2811102522db47c04129878a000c1e18fcf08b60e9c1dc8129146e0a2451c8971147621e43a186892d9e2d42094c00307864c42088cab7155e1a3c5174101886e10bc00185bb02aa02ac00f8027011e440c0ba85a507860f241e290d91a7a08341e38101156e29bc55783af1f661e0c3f5873f0ef628bc07a8110820310dc21780030b760554055801f004e023c88181750b4a0f0c1e483c521b204a47e78d3d041a0f1c0db898f14e60ad41f2810109e656fc5c687830ad23fb47d98fe1192e3f62080c0030b760f0c69e80ab041a14840808a6b0fa609d47f041b7800616ec1e18d3d07920f1c0dc83af1f661e0c3f589a109e60404859899282eb16ec05587cf0f8e1f042ce8521199a0c444cb81b7131d05560aa8003078604bc2dd83c51f9e34f4055820d0d6e10dc21785a50b3e060c27a81011fc23f6422885b32cfe5292080c42702024b0a0aac003078604fc75d85bb078a3f3c05586b7086e109c3d987c11fde116c0aa856b1fc205d473080c51fb24d646f14175878a000c1e18fcf1a0a3f620aac3c3000634f4055820d0f6e4af415385bb086e10bc27a88690b4104a62dd80ab150204a404489f302aa1f3c2048a6882ab16ec0558437085e167c0f487db04ed04a600185bb150202ac1068439086e0f241e1801f004e10bc1e28991011e06e40da822921b2440c53489d9295e1f3c185877b151a28a435a81118d1e3fba080c7810f1a22aa07ec8e30e720c044c940ab81fa040405584fb0b7605d409485bd003e00c4088898102aa042c0ef821b0152261a10dd0df130d077e018801f173a261a0aac981130e02a481b833302f5044607e810101560f1c1e285bb09da04440aa81290b7a0c0439c894d100604d407281df13b606cc4dc8a6b0cca283a0efc0e502aa040405585bb025216f437e80eb03be26944e98b3513a1077e08085bd078e0f142dd80ab09da05d40aa83010e72251446b81df036626cc51f8b351415077e17087dd0fa219e41a081df135e272c4e68c632cda1d0c3bb41df8cca0d945034155878e0f1408085bb02aa02ac276812909f616f407e89e3133e0b840d989c714ee0dcc3328a1c82eb040405584fb2a2d02ae001810103be1f0c3d0815501fa14742dd85ab086e0f0c01883c51fb23f3c7f38089027e114475d966f1e0e02ac0b18ff9086e00c40ae81630872109c199835b0dc502ae00183c302aa03f428e83c5015604fc75d813b0202077c09785bb0b56060c1d281b102ea03144d441df8156000c1e183c52db25a041868fd91f9e1af410d415581f6040421c8437003e009c018872b0e761cfc28984f90f921f5445596d92d021d94047830d05e2086466e839b107d040607e815501f60404113873b1156077c3d894e30fd9077e1e483c501fa055421780fb0006089c39d88ab0556186418683c3003e009c13082f10f5e0a9c28c808f02520bbc061920d03bd0c3e9d88fec854f00cc0138089173d09861e483c501fa055407d8101044e1cec45582ab0c3202ac13087ed061e0a9c769430f803e009c187426181fa055407d82270e7622ac155801f004e0984960830f9cca023a130c42701f603f40aa8003044e1cec45587af07920f1c85287cb078a04041558619015610dc949801f004e00c4172821909da023c85091db22f6058c1308b2b054f4cec153426180060f0c85d826106f60f547d8426182fa05ec0548378844f0f141e18427000603f421b815501f6040494983c900660f1c01385170a421fc43f3893b0242050c04480790f6e1ecc3d782eb0c323f84455822707aa1c84b568ed282ab1cc46c1410181fa000c1e483c3078e0f145c6878302aa22ac444878d0a2e148449d81010f660c347ec8fe1061e3fb2080c437085e1fbc08085a482ab0f1c1e48783171a10bc05580fd086e007c01383c50ea609840aa96812db20a9c28c808f061a0bc466e865e85e356b41788a34861b000c1e18fee85e356b45198a3a854f0f141e180030a023f647e78fed1fde1ae410d4155885e02ac07e800308720f0c29087ef159a055456a8ed30d6228dc3428fdc84c303f41e383c50e66145c29087ef127645dc080c30d283d02ae07e83c7078a29f40808261054e2a2437e80ab01f6) (ReplayFast.packedGroup 6 0xf241e183c51a72089ca9786190f5a22ac10d856b1fc20f54080d6ad22be0402113c0fd03721f3c13d8439084e19d41cc87d101d20f241e38ac91496089c1a0834722be270c53090a504360402113c0e9158e000c07e81b90f9e09ec52593db128a235c85782f515921be43e88aaf084e10e433786750c820f0c65a8fb3054a2a541b480e5067d06e6013808b01fa0f241e281b90c321b0cb6c41b98372039407e864101d22b1c5648acb13361be43a19611128a270c46b87770eea0d042a69037142d06e607e80e900060f241e281b904f61b0c3f28619044e2b1c564899b152a2abc37c9611219612c213dc3030872109c33a83632d8506e60dc822781fa03a401383c9078a140c27887e70d8618645638ac913361c6455141b980060f0c00f803102163aea0dbc0a91bc503f616480fd03ca03a4013840300060f0c15184511bc61afc9e88593287103f60f2800307860f147e7845101d2009c20180030786031473086bf28264efa074c003078603a47f681b701fa0f241e18227143a287c0dc96330df21c744f4860304260bfca8281d72179089e0db80030786089c35b86c30cc63fbc7ec80270806000c21c83c328d209ec4648019233621aca928de316ae3e0213dc0270806000c1e19469119221aca598f80844f03f42138439036e223433741b781fa0a5c00183c3036e089a07ec22704f603f41588793054e03ec5c696ed25210ac6013801f0062140c44142a78f26009c3ec82d681fb03f4013840300060f0c1e282a701520ac435b8fd91f9e535c6f142b181fa0a9c113827b004e100c0018439084e0f241e1801f006219bc69c8d3d0116042c38d82b10c0622ac3f3824329463e043d687af1f663fbc7f395651e0e4a3c19d42b18a06009a153c27b01ca03a40018a1d140e287c37f82a727b62e444a58945068256acb1088eb215e51d40eb82b121b62852158c3c326d22dda153c027003e00c40dc808d2b0a022c2e6871b021509ee07e802700060f0c11382a70d6e023413d8ebb0152022c50381b92b0a261c2e680eb0ac50a9e00183c31d76089c07e80e9000610e421b842707920f0c1e382a70cde19d415887f10fce0da4332872d073215ac1db871b059e0b4c45590a505563e047d98fef04e209745128a39068e288a158c0270a06009c288800305622944527898b14865814a8189452192235c15a854d0eea1b3c25542b5815240dc332817b06820d7451f81452cb228f2158c0a905622a6454d86ff27b6251446b82b5206e19940bd834106ba29ac0a2965914b10ad62a6877d0eea0d243a18a6b0fa22a72158c0270a2210dc38580eb13424d040138511015240dc332817b06820d744c781452cb22632153c0fd2dce089c3c98791030202a45038a0f01d607a44c3422781d2079207ec0fd004e007c018810d821a142c082421b8872109c38b871b0cdd07a6045802681fb000c1e18ebb01d20f0c0018fed138e0f0c0018d391a7a2e341e28fcf004e100c21383c9003e02347ec944f08a23f844d3821305fe1ce44a58867045e03f47d996b51bc6077e2d9911281fb0a844d740e98c12009c1e483c30c8203a40f4808d0e121804a03909303ae022c113821b2b26084c0ef89b3138e0bdc85e80fc83bf07a407480270c82077c1e183c9212600c4a03801f0116042c35b82a6843707a407480270c82077c1e183c9212600c4a03801f0116042c35b821b054f02a413dc0270806000c1e183c51fb23f3c75d943b1bc5086e07486410786501c30081d7138e20044d741e98c8203a410d8acd14364fcc0f489fd042629349ed894b10ce27f417a83c30c02075c11741e9878653c2094c9f7050229b2080c437084e15ac1b9866481d300cc00f81e901d2040435b93b104ee04a43f387f1073209ec631820884f70f0c0018fb30c8210dc2138253015215c413d8fe08203000c0808acd157a1bec2e082a70bd62354b5042a781d2040456793b103d219040018437084e0f0c0eb825301523ecc09487730ae23f8213dc773143e02a44e54101804e02340f486410c12100c00183c3078a3ecc1138fd90d8a19ec08083af263503a60f4800307863ecc153827b0ece07a4320802708060f1416482b1011a1f043ed810101d2455c23e83ad0752232446791092262193c32982850c52249c48889171286259cab587a715a90ac60138acd157a1bec39a89431222249c04689fc854f09ec3b382c9004e100c3de427b8d761adc3208003078609d47f796810f5a1f141f582bd04ef0234013421b80060f0c35f8fd883d3086c0f44275800610e41e1842f2792350a130c003078634b210dc00307920f0c1e3820d1a7a1e0a0f4c341004e07a410d808d04c209d4080827b054e009c04681d70c820bec13b8943128a244444990fb11ae0ac44fd8a0113d6243410782c728ba4ddc50142b18d6e084c493860f0c2625ec5608a31142a1b2436686270ef2193448d90812a424c8493995db158630c452f427b83d2009c04689ff143a5b741b789c6820309ec08089fe84f709ec153ca71169627c213dc21504f60bec4fd956b2bca243213bd5d92b9e1cda13ac21b0c8219ec36242618c12086c113c0030f9e0e9c01386b70c82100c21c83c3085e0f147e786c51fb21ad4228825522ba11f210dd3b102521fc41b496c88253000c1e18fd90b763f9c35f812883d3))) (q (ReplayFast.packedGroup 6 0x74438f86f4841f3fe43f741ff85260a543f941e98e3e0c1415d41e5843a42c20edc82d2b4106e63c88449194a1fe421d8b62836f46c472f4169a3ae44820aac71f110104a604e854920ed049e249849524aa45ca08fc71b04d1045629580a681f705cc9ad80990a7e03ea080c2a12b4259da07ed47d082e4a3207dc00301b2013494e815d234206c45d5811f024e491c15b810481d7017c22e9281000a498a074d34b27a5039e00181690a7e036492d91a122ca112c02690e30ae24c7c2cc8bab0f0a06c2055c5b12b0d00ce18281f92af900c68b180c6804f000c11082250069007e20794208007007c01983c3084e10dc21c8003004e03a439580310dee039c106808d0a1e1f4c3e388ab0eca14242b580fb299a494c055820281cf00c437b80030786039c32093df01fa5b64b4080eb157a2b0c9248ab881d703f4001968101ce0f0c7f786bb01d503f601886f7004e03a4073864127be1f2c3df88b701f700c407d8ac10e0e2a6a07dc0310e061c0454940eb806203a401387070a122a5a073c02701d2022c04680310dee10e421380e703ca4cec33a866f24a607fc284850f022a04a416c810081cf0f0c0018c1501d21cac5c68fec806303a400183c301ce00c43df87d70fa629ec53a96d92d024924539403181ce03a40138003087210dc21383c3003e00c40f480eb01f61f8c3e585090ad60db408581150cca03f207dc0e714f203a40138003086e109c1e185090a1e15ac53590b314dd03ae0748027000610dc21383c3085e143c3f087c714de29e428484fd0ad629acb78859f0aa63f7a073c0e705ee0be4074802704ee14544c240e780060f0c69c80eb074e03ec07487d506e21f4c3df872b004e0f241e38b8d0f0613f40738c0903b650a42e240e781d2000c3df84370faa10bc2cf87d32d025b641d383c3078a34ec7e78d371fda3fbc7f382bd0d76039a07dc0fb01d21f4c3958439084e0f241e3867302aa1e0c07d80270066007c41c80e900060dc41e194cb10e23eca0aac0030786007c69f91fd06ce285207dc0e90e1a0dc439593df0efe055433483eb10e103ae074872b004e000c21c8437084e0f0c21783c501d60a5c38988ab01f61adc28787c70eca142428a84fd0ad6167c0db8fed0d8623e40dc94cd0157083c1ad80aa841f10dc074802709fa142428a8439052e1cac38988ab0eca007c0188b2b020e2c843d241b9886e10bc2cf8439052e03a4395871311561d9418480270806000c21383c3003e00c433b83591656428c0839525164206e20dbc0e9004e1454284808d003e00c432093eb036e0d645958f8d020d06e62c48fd7183a37820dbc0e90066007c0188b3b040e0d6c0838b1e81f703ec07540e7852e03a4395871311561d0456280e7154a183430584d7255503ee14b80e90e561c4c4558741074e009c0018437084e0f241e183c7078a142428784fd0ad61fb417982ab214a186407d87291f9e34dc7f78fe11fce135c26c85af155e2974306860b0a6d03ee21b84270ad6000c1e18aa9151e42cc54f40eb81d603ea07ec67527d60c3a07dc0e9004e03ec27e80fc81f70e9c074802701f61c3c9ef933b0a12143c28a812881f7009c0468427087219bc074802701f613f455041298872109c094867506ae4f7c9d88fc682530454018801f021610dc213856b206d03ae26a80eb01fb03f401380e90a1e000c04583c30a12045421c84370f8e0834395873b11561d94213856b085e167c046835d2b0a494c9458677293e2b647a18f470b5a284a08ac031003e042c21b84270ad60d5207ec02701d21f1c21b842f0a1e167c35b83a70062009c07480030116007c1e183c50a12042c21b84270ad63f647f38fcf1fc23aec7d984510b5a51f41ea81b706ad03ae26a80e9004e10e421380eb0cde5754284850f0a2a2d641408003133a29349448a9681d703ac01380e90db64f7c00185090a2a4a2c04680fb80060f0c019801f04123fb4b48801881d703a4395800307861cec69c88aa81d3009c0018439084e0f1407e81b9022a03ec074872f01d6144410d866f0fd2523427b87ad1156597c28186f72c5e2b84094820f133e293c9448a98841f03a43978427087203f408a821b0cde06e43f483c5004e52343d6965f01d6144428184f701f622ac37b962f15c21cdc4a181290e5203a43978427087203f408a821b0cde000c0dc87e9078a009ca4687ad2cbe03ac28883c30a0613dc07d88ab0dee58bc57087b32162083c7f38fcf1a6e13641d5888a8253009c07581150372086c3f484f7078a03a4213843901fa19bc28180fb0e5e52343d688ab0dee1444b2f964f2a5e04a210dc0e901fa0f241e286c30c3103ae074811503721fc495e87ea81d306e4074802714e603ac557808b04f103ae0748ac7022a2b2437c80270a22266c28185bd09ee2a545518617138603940758a4b166a285a08ac1b901fa03a40aa821b14e6045414b829914960d0c530411581d2086c08a8aaf01fa000c3c58437078610bc5c692af0e622e9c5658aa30afa34d208ac0e904362b1c0dc8a7305f625f407e80030f22009c20183c3078a16ac3ec85110a061f0c562899b182a2a545658b8d0e6234a413a82611a622a8c22d867d022a237ca90939c843703f43978564837306e418b80fc837306e4213843901fa000c3e7866f0cea0e643e8872d086e) (q (ReplayFast.packedGroup 6 0xdcc021802d1ad2502c2ee81ff0e4e0854483906711ca14a448b838726910f1e02f85b31e96101424392ff24e24cc40c183c687c3031474143d5879e006481480811f390bbe62b818705dd040601f8100879f031473d43c388a20ef435f8647078623221e4d22d06e50f1e74f8ee926aa3d9a1e2c86b22120ef40e3905f272e175c148892b0786100c393872907dd0f0e4359109038e18ac82f909d264246ec9cb836b0bb617843b482590a4e4a5a1dcc49b26a10ea64b082652dc90e7e1d781c0871f097497a438b8c6a20d21c3c62f0c1d0626097818886e3012c222841323e22fe46d7849b2d664b4c1b84383918e206c1c1438580364ca21c1d2eb1ba10afe24d8403057d0dce202939f0086557a1b7c46b066e0dba1b8ce0506ae36e21b0c44506b6148c04d8b9921f250320c4c49b2aa104f609b82eb027a58f2083c451010e041c0c4863700320dcc7008de3088a012c20991f117f236bc24d83611b4e017cb598c6b1b720c4470243619892012c2098bf9088a44842f791ff23e236bc01f849b0b661144237836119aa37447028db9012e071c1b88b7286e731fc1b94381903656c21bdcfe11d7639843798f0686e7011422680990032114404383730826517c8f891210936131425a85d70bde0dec062838108a2021c1c18c6b23f6395c71088f511e200fc150885f105a4eda1c1c6371f8a39f476b8d91075e017cb5982a10dea3c942a487ad0efe1d9418c834b1f46226c0e3825b28290e06829835718de32543798cbe86f7011404c8d871f8603148298e7b20460dd62d8811886e7113431b8fe11f6616cc1d786c3018a398408c8fe706ae242c783825501650dc61de92e3019a524c42283e90fed0dbe23593c920e20c0215fc767267906260838451010e06247068e011892378c68286bd0b66012c2098da7294a2fe4464849b22e24d448fd8db91c0a11b466a4189803206242d98019057e341463388c910d652cc1b6c0c51c950afe2268019010e3fbc6cf841328be47c489084b52402175c96a8fab1dbe113422881c706da529435b877f0cea091c7e49677057e21621b6c8c7057f206c90282bd818a3a120c4d02b1f3a52cc3fe8823018a258473d41078c8211441de8405031219ec31b801900860afc7008c471886121c9cf8daf1192011c09f917108ea22a41e983d10bae17942ee82bd093612746d386c306da38142928dd1012e20d431a880912aa0dbc06c810702ce2194124956c86df38046dc88652c0e1dda1b6d1711b5e38042d98c49010e34042dd8f610f66242c6dc92a90a561cfcb4e8558857f006402186370cf6101422686c306da121c2d9939f119245c445483d307a2175c24d969f0ce6091c06282bd057d0db620280c51cf6017c087d271021e408a179c0871a020bca15fc76701320c1c18882bf10ca387a183c5590a4614ac180846b10ca38ba15fd5511cee0c1ca7a41898312010c00c418980320db4202939f119222a41e983d1057e062443594b31ba106260c4939f119221ac24394b31d510626202939f119222a41e8849d09360f4c09f955121ae4e7c4688857119e44c4464889d0b6611441de82a30d7a03146368e571c6231a40c442bf9c1a121c76f849b027e554486b844d093a4e7c4688857119e44c446482bd018a175c8b885b308a20ef471a836f0a560dac35b82bf0ab10af69cf88c71166206c202805f24e22dec82d93bf057a502a1b7cd9b113a16cc22883bd1cb231cc71a8189875e462ca30891d06d606240c2822d0422506c42186d686db006481584052832232443594b31f390dae04a933486d3104c3d98c172cba150c2a0928286cf18fcb4d432f865e058a1b2c2430f3219da1b1c18304aa0fd2179d2a905e507f635880bd2cb9000e00181fc80d3000c03443618006196a1afc00323d104ae001812a86bb000c98c42178006085a07fc00301fd0d6e001907486af000c92f43558006195a1a4c00324610cfe001923e867b000c676433b800644ea19bc0030ea90cce001936a8657000c98e4317800649f2188c00320d50c3e001924a861b000c19b41fb800607ea180c003088100d6001803485ff126c1f042fba976095462c42f78826487217ac05f29510bce04392a50de10bc635f8d1885df4e2c40e407985ca01e4a4242d988a258fc9ea91150ff21adc24d85ab2d250b5e35e804308a20ef4a59807110da1ff4291908d119e0f443fa8478804b0094ac042cfa38643dc8c741998d7a0662164c9332455054612d81508547115c15142c7a89e4a7c3c08d5d0ad90a9e975934b2a450666132936e82a30c742988199249a207423a886b054e05420cbc63104ca024cb1b87fd210221ac411882710ee24a4699906f249a14d4a5c8697032e533ca3242bda87e097c85a890c857720cc07842b7827e554215ac8c9118e21ac40d8909001a41ba087c6370d86043a158c451080a010c989956307a609f487842ab8c620974a45852b083a004486942a7802208da152d1e722cd0a8e4b0934b05890a6620e8e06852f52ccac482c4852b21aca59427b84ba189435e941922ae2324884886b2d4a463a13cc49728fd09de3b3969e829f18c4295831d029e2c2a13ac72f271d09a64958503286109863d9910e844f14e465d846b174d089629c935c84434d6c2668173264a422a10ec521023e147a10dc207040a) (ReplayFast.packedGroup 6 0x48742018383268911de04a805704d238047068de31b4e0e0c9cf4269810e11dc24184ab0b66114412285f9243a482c201849b16e64cf489793450ece20944639525196e55fc45984af0962017c5bd92eb2816060c7d184d504d21a6a258cc6f240112be8178e8504d24e32241c47705ee40a223bc477090612ae8188d051d05120e92b8479090634147304483890e4e7c46791311a0a495c3a486bd2bf2392a23ccfef1d0a101424393311dbe059479644779cf640ac1518fe080af086c2d98057018a3834702852518ce23248e38dd0888302146f2405788a20ef40628057043616cc70695831b72325c0d08dd9290e36bc62c82551ba21ae4a3688cf125a189434a9131119221ac415910928b24f5c1c7909d26fa0a1c14294b9000e00442a8888501e1086e0628e0080af0254062846d013611441de80871c02110402b8e0b189238342fc921d2416100c6e893450d7a025c318825d1192233c1b58835226224b46dc85232bf21a5c0d092391bb21e84046863b048616a4246821a888303146f180c51c0211441de8487273e232446791311c1a36bc6e886bd0c6257e41b58dd9290e36e220dc1cf1b750f4618c913e844f1dcc325841a831b1af4785410785d20b8c0d49158812b041c010818d012908561268c04831b0a5c10a80871c160064224818d0b5616c470287b3114a1b0c1128227220a599a0c6c0430892310c62384050cf6153422883bd2c92063446488c71b4e11d445488c306b610e41e983d10a4614fc70285e50bba36e40c592e3191e5584a9485908873026c1aa808485f711b417d4095812a041c0108296812b008400c80951c190a5e8d88de2812b0a5c6e84021820e0254010420184024812217c62302e6133484591e10ae5107623a886b2ca9102e2358539174e112c04c83330c7e05cc25d935e85af12ecaf542b18c6e488204ac0870562085416b805f003202548d8945b1fcd025602f8641089602641de8539066611ac83f85b7174e18f431f8d5d2b1a4b0c9b092bb28623aec01f809485af0ac410a82d687d316c4323919d09590f960628e50812b3aec7838f811f664dec04a80cd038e1fea158c08707d2107415883e51dba00648d8840b1fd216c4ad8881d08ea4b8c795853f02ea04647e3440b9a8200fc2258099066616dc31e863f1f0635740e3936123c63c221f2c099010e0d5400c83ed2b62207442d8c7f0d861e442de95e119ce19742eb8ebb1f665b541f242b180be19ec2258099010e101493882b1085e06342d5840b0d6e10e4816443d849652d221cc44b0132089a217c05f080a49c47b3853908d616dc9c688c703361adc11342b180be1014938867b0132021c1aa8019031a102c35b8d9119ce175c7d181c7056110761f4867b085e1074261925d20fe4d6c0b9804d21ae46c409f81372cae4ab4276851b0b561022217d07f00be1014938902d20fe4d6c0b9804d098604fc09b9657255a13b428d85ab031a00621f4c2d707d2101400c842f086f0214741442f8086112c04c8355008a34540628e7d1c42395ca8e83af0542232423a889d11524b8c1a883d11c621d9c24d958a87d3130c83f925d018a3a0c73e8e3121ae16c472b8c231c950086083802105ae0f0c1f48018851b031471440218042085614680188043041c0108215085e40c400c91b112c2207443594b31f0510be01082a3206105d62258174881710142288c030336102c7ac88c6842b041c0108019042a0f0c1f4c96107d2207210ac2a3003206342d5840500be49c4021844b2bfe3eac76f902f038e1e448f18c4102da3cb20c6c40500be49c402192ff2c9200b40c688c9118e22a440d88b307a20f4c82d940b0bba085448390b50c1d109e3c895e119cd10768d88fec87c305cc933429788a20a5a010c02107c1102e22884050086558a204cfe71f023ecc6118f0687eb16c46114387a41a390472883871c5100de72594b31d09008600c8021006e0b5a1f6d1b11fcd0b5e06283d4806f010c202879108960af401b85b105ae3e8a01bc4050b7a1e44225964911922344454885707a200dc24d929326c2148c8e38f751dee12b47d143eb8b6240ba1f4c86b29660f968d88f80878746c47f7402188960f142db83c30a7202640438791288615d424d84b3097e05b41f28f811f663fbc0108f0687cb1144202804318060f4435b908d2bc2232c922830108da0b1474243d5a36239821e2c797245d00de3ce82471a2a05dc01b90c48787112c3ce817718810e1e35e955c83ff04fc06c81672285041e08381ff08a20e1c1e285b30032311c6218c97078637421e2c10703fe38021c3c1071c1607fe1ea81ff070e0f141f2805f0b66114468286bf0c8e4fdc1f3d261118e206c98381831f5634747d143e586e60f262d993f71ded0f161c381ff07aa00642d984510d7e325c32388c9118e22cc1e2836c870f07fc1ea8019079234dc69d85b308a2325c1e18f8083ff0f541f081ff070e00621e3c31725a640b21c3c373088e017c2288d0520623cac1c3902d2b622074a2f917125450e1e1888fa90c465204100c25b040220721b9c5b3266252b462b92cf26a107fe1f083d5078e3fb40ff805f0b6610141b98043273e4bfc01692711192231c0c688a9103622cc1e8905b28162464a8441ff88a25294463881b2932416c459805f24c2024c2d983bd080a)))) (q (q (ReplayFast.packedGroup 6 0xf241c18e831cc20db4a5b84510082392c1e7819b20d2232424d847510d64b8c1f294431d0258dc7e243e581320d5473e43cf8d7a3a141228c18879300b401080c51c410f1e0628e14805b0f8c1b68099013e1144058805f18ae061c40e881f103611d445a88c7281613541e380cd25c6479404a8523296e066423d85ab0792017c62b881d08ea066497180cd10d60d740168fc71f6a0d547e243c9879e3e0c1e491eb1f490f3e04c8fa306aa3eaa1e3c3e318ae206c463881d10d611d402f836d0042026404f8095296e0f3c1ae83c6879f3f1ca8e81991f8a0d54759437b86f638a21e4cfad005a3a1a17ac45105e90f1e0108ea8877345c4a179350873f481477642c98c8200840428e11170e3a22146c05f059108860108e20805b0104151805f01260ef4902881d103e22a400b88b527c60f4c0e381cb10164efa010c36d005a100c1f1809f00424d6c0b984c3027e588c1f0402d86da4b7401641b78c460cca016c02d06da112c1468383172e031411081b71c810a36016836d0132114402f828d0d7e2e1c9b7847d04ca23244639109103649c462b837b1dea3bec2178442851b0e7c1b6844b013e0a34902881d08ea21ac16b8b971f8e3cac1aec18723190b5e1f18094851b00b41cf836d08960a3416b8f830443410c045822085af47c47a5402d873e0db40428173089602641c18b97005a14fc07d80d922ca0d7492d85990ae100b61b6844b07062e5c1cf817308a20ef416b83b9078e1afc315819b1192231c884886b237622cc82f909d0a461d1c2ec85df0ece57ac2b8849b0b5641a40038001071e4e5c01683f105221c9c24443c786da02147e38e3307ea41fc73f43b986da0e7c02f9271170e41fc81642d786da112c1c18b97073e02141e5845105ae06147268e2507d241fc72442d786da112c043839f0132017c151927107721afc0cd88c9118e442440d8c5719463bec77a833308d60a9c29c862305ad0ee61b68ef91f5a3e940c3932708150a360eb8382836f46c483f83e5051a0fd40db439f86da05cc1c4d2570707027c1f1802086f72e1c7764373a40a3eaa1b8c171055e0224084436d813e015e1f1805685fb589c8a9426188d60982153c46b054d09ee23585a884bf150c180422f88da5a5a109cfb51f0a0bbc78541039c4609ec70a4057812a015c081825f042616cc228822f0bae052470594591ba108be228822f1b4e017c2d983711c16191ca9b8dd0845f11442d98413223e487424d8e0b16de14ac2928db91ec23812109c25f012a015c08189a91bc64e7c463881b0426369c9028dd0842702140a48067273e23248b884871b5e16cc0eb813f0426376412182af0b8e3bfc1dc8db884274e7c4688857119e44c424385b323160ebc0e081830226411412a828305fa04d441e8867045e018c109802c860f1cb406c913f1ff242942ca848f2121097e04a80570206380208cc2550de1040e08c810304be16cc9fb805f27da16cc33d84510d7e0f241f3864685871aa43f4425f823216cc081845104be0b0c201892b0bae51641b642c3888e11441de934511920db4315836b192e031472b8c5d1c61097e12f840504d1097e08c81030cf60db412f8269818a398212fc3bd08a24d1446491bb0a4e14a4315836b118e22cc43591090b661afc64b905f213a177c2a88d69000e00049cb823907e60e24a7787270586225a0c2cf6f010a38fa08cc10308a20f3c02f8119030a100c49585d70d7e120a0c2c103079e2e1c7ce41199fc2101435f8b8702321afc02f92710cf611449b7847d1192231c454881b11663df4752949928164efc12f804127c65904ab1411980be49c4228847d118e206c7cd8c57260e3d44779410f8d7e066c46388b3119221ac8848451077a18ac8dd909d20be323c29985350e02176444f891311c24d941f983ef00c2136a081c451010e061402f810f0206111c1b982691b323cac08c8403125650f42fd849b096a0f1a08cc45104d24d14463881b240a3ea2081c185021e16cc05881191fda1014243810325fe4cc476e818326aa3caa08cc185021e16cc0588451089a0c1c202838306f60d5c62e8fe702323eca1c1d25721ae05947d98f811e0e0ebc5794307a4ae113402f8451268a4cc493888c710360c1c1ab81651dae121c7f34307a40a3bda15fc54529cd043e814810f05ee3f82087c05f080a043a153c5430c7e0c020c2c451079e03140c28e8304d318dc2fc921d24160afca924185818a0f3c2d9809903ae3a0c730844d0c6e495c243939f0e92388446488d102ca45c444e88571c9638c4183831d073e462c0c28771075e06bc1a54057812a015c13482a71b4e380470685b3070651b2153c2a7088e11dc02f84790b664fb425586b928da232446391712212206c9758ef718ba089c7ba44ab888e11447968c5d192e3f2223cc2a708ee017c228902b0d7211e47918c571036231ca9184031256175c241c3d91f3911e635c844718ba0ea47e14477888e11441de8e851cf61ae4ac185b3294a38c44648c5d22e2442472b8227844e2c64b4242a788ee017c15393ed1a0a16cc02f8fef08f23cb4202848725fe49c476f818322c240ba153cfe1205610141538f9c88ef3a1473d8e61273e2324725840510d6442435c8451077a0e3c8dd909d000e1544834426980ae0254228826908ee382c7008e0d1b4e) (q (ReplayFast.packedGroup 6 0x47c45fc91211dbe126c90084b525aa11cc3bf902f0b764c3c3d78765063243a47968cad06e63a12081c4512962203c40b912300760ef435f895102063eaa17ac5b32b0d0bce90a896084430084706416781ae4aa208ec04b2a62100c9518bf8819700e4178402d805a11441f182d704420064730803b2962026c40b880f2336019c89888c31192032c7f0811d1fce16dc1aa8fed0d7e0bc42018f61114a060c0b38ebb0986162c164d0a11f6608a4b0041679e0e3fb4a58880f20ae205c891803b1a7634dc8f29661084214d429991390c9a176c2f0937b2a59047623785b128f2254435b8fed0c6e1124911835b221e148c29f87a12d1e3c1a065c2d704420064a58881520f2205c3fe885f005a3984237803b1a7a34ec69b84510b6609a4a9e8fed0d6e18dc0658fe70f663d842dd818d17f63c1c12a8f81275a0a046c787671d763ecc3f683b505e5032e16b8221003252c48cd88c908a200b4730880f20ae205483c9345080654f435b82691fda16cc429881710be019c01d8d3b1a6e00848fd886509361d9c7c081c701963aec023813f04f6413c0ee85d7053e19c40848d4f0492059c78340cb812252c440795210c66205483c88650e8a47ec3818853102e1ff442f84151026122c0658281113e09fc8ad811c8503071c01d823723b21d44210863328a2155c381849f114622f44ad88eb0eee179cb6a42698d7e54f2110c2d7005a46c400c845107c652c4407881520ae41e411080870096104c134809b08de0a0431b8bf9250e48e424d85232a96361c76a905319aa408c9718f228503019c237841300960064a58881520f2214c40b885f205213842d9953d0d6e09ec140902d0f6616ec485910f017a59748904281807647ec24d8fa92cfa51da13dc2290502527404742699d0639ec5fc92870b66126c710855726a211cc2918e311cfa027497d4221803252c4409882d101e415c40b9131224600ec228864112a20bc435f85ab0806012c27085b30b6239ec81180670f663d84791913704263b5426393c1214251dc89493811a05084e953804b28ee0f6c2eb965d0c9a060caeb4103812218acb66909c805b0b5c08180192962203c40d92051f02114400c94b1101e206c902881b00be02dc12a8fa3005a063631b8b52805b104c27085bb0f6600b2081c2d7003252c41c0880e805b017c40d88b3016e0d8c9834021805a10141b6809f07c609ec0818095296e00840c6822102da0314109418d80420db401683e3013e0254a5b810304f61014058822102da483418b881d104611d4435913104d21af40c68fb506ba3e12134d4b704d23eccafc8f8084d33ed47c2955d1e15088692b8fec804300b40818405004209a2109c3871cc50086110802d080a09ec08183e306da027c04a94b70d7e017c058802108a205b49068213062e0ea440e88231d5a3dbc77e882b10d644c4496906d27ee0bd41c7944107b2033414394b9000e2214b2342218d7e017c1f1836d24c202c4016809f012a52dc081827b080a11449068221016e208c898891d1a1a3ed41b6844b012600244b0918f103a1d9c8b7954084f700b4202836d0132027c1f18095296e46c4062827b06aa39847d983751fcd09ee1b6802d236210147f684051cc21afc1b683e3013e0254a5b8087080a112c04c845100be498413d82c90a720ccc23582a70c4618f418b881d1036442446386470c9e041c2d58d6c862f315c1cf42c99e0a3f141778f7e84f71afc02f9261080a0db40b6853f0d7e112c11093610ae21c5c259876704f64814885909c84f733ac18b8f7e844316ac2db810fa7ee3dfa016c36d005a03140b6838324ae040c087845104423a0c06286bf08fa23248848e6127c2126c89a862b1c95043e1b6802d02da0e241b6827b005a05b4058810f04e640c46e986c504ca2cda087c27b05920db401683c7021e48121e3c09908960ccc31e8d0728a50dee411825b199d043e40f88b5021e502a164d2cd205909ee1b6805f24e200b40b68383296e14fc22886bf170e066423e88c7103622cc05a940b030613540af8ff904f63e9c2db85a284f709ec7d142118c4644d20dbcf8100be18ac22886bf239a4fdc902854f2219061629285ad236a51ea087c4d5044900b60168103a3620db2016c36d070652dc01686410206043c0c28efd010a389c5c38eea830b0314016837b005a1afc228847d119e44c448e960104222324454804127c612a42508e3108a21afc23e88c911520f4c46388b3221223441de809300be2e1c15193bf27563284873876b18a9043e081836d005a114435f847d11924424463881b070652dc454847525c6315c0878fc5018a52dc35f8641089639449f1849b25861d9c84e8184821f114401686bf08fa231c40d8c57119211d408192e306da4424435889d119e44c41c188a9075e580411480c50d7e3984027844b013201049f183d30936175c0878e4925861d9caf7864f036e393a087c31d0791040e016802102060b24745410386da00b422886bf08fa231c40d8383296e008462b8103018a385a081c0c5005a1afc228847d07c6231c40d8c5706da0e0ca5b80210206008422886bf08fa231c40d8c571896313c70c867b021e0f1a1e4d39722a20d2a016c36d236200b479580c51c620db41e48f2d05463c1a1e4c09906aa38c49668f24805b0db48d880c5005a) (ReplayFast.packedGroup 6 0xb220f2c45100ae09a40a441df86621d92065c05702920294407881b03be4c1c0c182f308a2466c46486470d7e032c02f85ab010e16cc93091b1005a361c81583692045077e065814908a2015c052919b1192191c01681df014a466c464864702b6100c35f80490b6651e48d881e5014a466c46486bf28f216cc01c85ab102620b44079057102e44c48918e7b20463c8c033913724de084c24d87b3223e40ac2eb914a83cb39ec8118f610342151417d902a83bf46c42d98ed4836f466c4358b5682b71afc60e40cb80ae032c74e92e08197056c0a4802d00ae075c22883bd07c6032c20184051a7234f475d8e61007225442d88fe7036e0b647f741b780ce026c0248f61114a08940d280bd034e21cc12b8381011e426c96040cb80ae11440db80cb1d7506de01e82f082b7052402b815b1d3a06dc7f0415b8292015c228815b080a3f8475d86bf26b1056e320805708a2056c5b593d482b73f840ef8eba829307940a48057005a075c22883bd02b63ea20f2c149058a088401681e524b2015c0eb8451077a0b660ad8f80858b0b64162415b8d7a0244318825d014a205c407919b226224b43fe880d11920a14a5c94410d2e4df463393890af2056c43142c582920b142028fe10d7a015c228953c858b052402b845104420b120f2c1e506ce015c016921d0806052435e943a86cf00b40f2921d0806052402b845117da3aa2162cbed1f010796162805703ca00e402b80a323362324407881b0292088422480871a7a1af44b08e61013651e47f38365a88614e41e2846d0966491418041e58292015c0f28eba858b00b417b814900ae0d94895919b11920b146388fe0858b1144162436580ae11441108eb90d7a54f2110c05703cb1af4b1f401d803a52220a4c1e502920b6402b92171f5107960f2814905b240c20f2c1492362052416c81e51f8e015c016804908a2029440b8815233644c442988c920523a0c03393450b665294201827b023107960a482d903ca021c02b802d08a20f8c20190291b323a0c03380a5101e2054a9e9057118641e435b82211dba0abc8f884c721424554a41842b04621202110c0870b6611bc0248221223e126c2399351205a3d8479542219b3217ec2f98221221e10ac1b342219b321e843d987ad205a1bd48ff852525c60f6c2c68f2b085208820f2c14905b20d9476e802d055e021c0a4804907c647c420984c7027e1094215911f0216520c2f9838503ca0f0c35b93c921a2095a1e1d4d700ad0d9602b845100724d9c81442d985ee00b2151d20b09a212f492284450bf20d920a4c2a31fda0a8c0a480871fde00b416c83c71cc10b6631b8d3d0892026c1ad83550a7a14ec29f8fe728fe16c41f484088547052402b82a305b246bc7d442a382920a8c16cc40500ae1e4416c414982920f0c1e3d2e100ad0f0e74e805687131e4cabf4149810e015c1518149205644447f742a3886e3fb20a4c02d0092015c22883e30c6e05247f08d3d1cc216cc04d846f00ce029440b880f102a466ca9e913120ae230c42988c90d6e4d14201893504f604647d9824305460c9475d90a104ae035c0fd4119a3160ebc0c1811905050a8e2d98d3d0c6e090c3c98325222e17dc2f8910f0f421ecc3d68fe70dea11cc29292e3093616341108f068293015c0168451080a00f48888e7b1f3a44543fc85b10bae408c0c68f6104aa3c8c6c783c91f85015e0a491b100ad088626a944c829308840a480b105450db63c092928293015c8d880211b4e05241e38641010905261e38389004211041b680210292066e35e8e0c8293015c016802103362324468885704420524875926b2cca148c8e38db11b8a509c6e741498292114420280570892021c01680210f2216f41e183ef27c2126cb2d43ef804236ba1e1c79104860fa465b863b0c724d0424d83c31ab905260168021029108861b68220871300841f786410712369a1f7c02100ae021c6d385b70a72026c220846d08920f145d38301248a12cca21436d80ae00841b683cb052d0db601083e313520db401083ef00be49c4702436d80420f8c4d483ef06da015a1f7c0211b4e0fbc010838887df015c016802102920ac21f4c2432b710f9e2a292fa87cb18dc36186aa87a7131c88f43cf901225543bb438b812e14bc1c543c984860c921e3c0211bc50ac622486c305610f0e9f08c32873f16b49a14389810a378a0f2c1e51e1e307a151c0211b4e0a8c6f143878036503a12fc63b04bd0e0e31c95fc8703009c5fb4375a966373a1b9c44523090db6452822503061354670930686c7380c8d88de6819f033c45d43258d86511a16bc5bd274d052e1d2826c812b052c983402d87c600b404a41b9819a0a3208dc7a1264500b601682d7037200642288405007a0bc4a588817101e466c88a93d51a323a743fc87fd1166232435b85dd0bca10dc03285b32a3a40ac73d8d85204618dc23787b3031a3d8435582551e463e7430481c7046e0fcc1f78325023642b20dcc451005a101401e82f1222a346474e85ab0d6e06e421b42d788a200b4202803d22e9040e9d18d16805b0b5c00c94b1102e1ff401694b302063e02016c02d02063fba18bc77f0fd1040e16b8019020646c422886bd2962205c3fe94b32a7a3e72081c2d7003200b408183c32055040ea58880f20ae206c0819031088a012c6ce8d9f0826))) (q (ReplayFast.packedGroup 6 0x55c5a242d98b6604dc06383d507de119c036819305b24bb4201948f2a3e213c476918b2a9a102c75842d98916231a123c24705b112a623d84d509431044824448b826e119c241c4112a3d0f5609b80c709060f5404384771cc1120e09b80c70132011424184591a2a0d548d88f071f663f9c9b184898b62121e4ac884f2315120e22b80c7010e04dc23b8fe10b66120c783818718fe33a47d944838b6634f4226808708ce18dc0a283ef06ae10247d981932316213c429951f119a100c97642d98c6e46fc23382c90cee0cdc16c448191a2215c46381930b6225640df83af1df911ee22b81930b62163a23bc637089a02648df804508ce11cc23b847988ce103c1fc905288ef18dc2268099237e0114233806d081e412403b96db09d60892239d549081e0fe496c445188a616c4a8e95610806110e26a9048888316f48fa40cb8d6e4b1c2178ed70492032a217c0470589102e023840a88133f9c2048f2488174b1c1624409888a03dcaa4427b84f60a0a15dc0430542553425282ba880b16cc0c393a8826f00b47fa802d026e39ac00c8f8b04b6101463f8dee880b52c4407881b27ca060c0c381931e2634748014137805a39ac01686371f763e2c12d80c7013211341f98ffd06aa400c1fa8f130a7e04da1f9c3af0b6602cc78983112006064c8c5927727c9032e25280cb11610f9e04e8ffb07ce3f321f8c25b27ce231a1f7c0450c090f1e12d819329790b6616c854b092658221e2d12d11e658a21e1c52527790ec670096291b5d0dee124867084270a84109436fa1621ab21b4c5ad0a4a46dca3d4367805a37ba19dc04b082612d45fc432580d6037c01a41db854252c482681db10250c1e10b8234853714ac83d428d889214fc1ad4213918203c2065d56f0ab9018e22e805f00c501be01d80391d3100b603780cb048a3064016414d809e026414d807b0675032e183821280df00b40378307019501be183806f0a7e1124109813782da15d2037c449060e008431b806f066602646fc406f860e008409b8f1b1bee01140378d15103a3f0423a886b06ba3e4a09bc307026e33fc109413780420c1c7e08df9008a064c983882110a60f8c14689b5029a130c09f9657255a04dc27695ed0a3505360c9814c851b05cc0a6c0211e3a4c1c40e84750a620a340a680cd063a3aa2183c02d060e00848d88fd8860f027c063802d060e006419f832388920d6c29e82b10d8617c42fb8bcc860f0c1ca58880f20ae075c01e802d0892027c01090591cea0d6c29f8f1d03ea4b8c0648ecd2cd2092460c4307805a008480b809f0872031a17ed09921da581a159d0dd2d310a9611683b1050509a625084a9113d046e2378183017a046c2c8406f80be00849368c571e35018e0c382a4805b00848088063005a008413482fd00323e54010845d00be014403782b31f810bf617b806284d300b40108213242e3e52031c02d0042018c10982691fb10bee0108269a35e3e52031c02d00be11740108063202200641348fc11f2a0ace226948104b6071c40e882110d6214c11b831d1e3a0d5c80b81930b5e462a134c02100be1174022806fa1ae181476696b31e39018e2268099005a017c31b8021048a1b0c339936d0bee17c43b390111ade0dbc80b92d110c901861bd9480805b1b0c01083e3005a018c73a402d80c2100c3618641019618dc33d802107c6404473a8fd900ce00f401680192962205c4078813102a44c442f9057105a214c83c82691d9a428402382f30452095417d8283210e3e541d886c1038e0784498933703b900b601e806708de008431b80490146205c4078813102a44c482b882d10a641e40168fc104d201bc7664269894a45f4aa68f1d1ec2405a016c049004235bc6b9863707c60f242eb910f11620b043d68ecd093651fc09f82af005901be850822905f50186361802107c639d403080638096104c1b98bf9096a0c1a030c021019640447ec888f1cea1b0c037801929624f54409849b094612748469591003217742eb94b1102a214c40b88a122620084766804700ce027c31b8f9500c23f0412486710ece0ebca0d82fa80c3071ca5888170ffa0084766813f008e019c6b78d731ae218dc1de83e305e60c9412a8b9d046e032406b80d924224aa478e806300c20bb4191406f8042032c8088fd9111e3b3409f80471cea019c01e846f1ade35cc361809f0c6e0f8c7ca87f901464f542eb8817102a126c178913110a63f0449a82f305f6095413582291b1e01bc13480bd1e3a187415982fc860f111431b846f06b602ec9e4910f0eba4c3c96c854a85fb0c1c35542f3926a11bc04d82f285f724d4237809b00420f8c08c83af0b5e0a0c12a86af1216030c1c084cb1d950bce357890b0186132c1c042f184860abc77f42c9aaf60b2216cc54b0ba6125c01a42c98dde152c36f8602858b027406c803481f3365435740f7813a4b64180406f83a2014c04d806f185e082407f80f701f20bf2134c05302165a8c17e42258ba600d424b80e2842700846fc41e597320dca0adc2df216243420a4c44d0c6e495c36193f90efe31fc9e4867328fe151c0be40cb804239d401092b880af1254276402d81b6042a010c0cb00ae052435f963f03ca11440ad8403005a008416e80a50d7e205c89891230426131c8d8911f0bae088682f8f9c84273f8473090eb00ce) (q (ReplayFast.packedGroup 6 0x9548ec84210c6a033c2c7858d1d1e06543d3955312c608a4857811903c2543c0ee41cd826e02d408d90f50196021c033846f0c6e4bcc208904900ee135427594b1101e230c0e683ed1fce1024811844505b64b220e6c06708de026c31b84530b6255847838445009648e48d892870449063e03386f104da4aa4960873d0a41063616186f0826f046c9798137016a046c87a80cb010e019c04d818d1c0a36e470084530b62062cb63853d08222ef482480771aba1354ab09493120236bc42b9553231608d4a028dd8831b019c04d85b31c0a36e4229818b275236bc2088bbd008e412403b84d52ac223ec23a81d5252a032401a413782364bcc08d80cb016a04dc14b8dff1bbe36dc22985b1081e007c26a9287292636b209bc5b31bc638146dc840f003e114c26a9287292636ba08ec04b08f1046e05a802d0236047421c8ffd02360d9c065811d2962205483c88170ffa16cc0328043005a19047898d55224e4d44251849d031a3e2c0e38255046e363c11c87510c660f3a08ec0b506ce046c02180cb005a52c4407881520ae214c12390031ffa3c4c2d881f525c612b40648ec32cd23eea08dc0b5010e026c016811b06aa04747e68be103c904760168def2962205483c80870b663f3c6ab8360823700b405a80cb1bde52c48cd88c9101e415c043846f013618dc08d8fcf1e26355c8018ffd088a48e4971951d0a7a14ec761840325bd046ea588815233641e44648fcf023a400a065c0b51ec204dc05a828d028a021c033863704ee43d406590231b02361470084530b6252c488a8817101e204c40a919b082a100c42f87fd118620b442988c9209201dca37947909aa13ac35b8f9d03aa24d421782eb1daa0bb4067842123b2095413f91832075033e0e3809100860eec33d88c50236163c2c686350c6609540c781950f4e08dc4b18965112a09a416683290456084a065c04300ce11bc2d980cf00ca52c440b880f102a466c83c88c9039a10445de948f00ee52c48cd88c9102a41e440b87fd028a19040ea8fa3085e071c76b88b1094a58a42f2884d01fa108406591d9047a0d0412c9088839b230c04885b30776019c237867b08a6149449b954d23f654744068745094612741e68403291e412403b946f0c1213540ea87570b1a10bc0ca87250f4e3aa44b181cd113d033e14680670cf638142088bbd209201dc26a852508a6311c62185b3077637440ea8097085e36bc1d884a5078a23b447885e50bba230c40687570b1a18d40ca87a712c6033c44f4277816a0a3409b8367005a091c7fe411b82361bc2123d4b12336232440a9079005a019c8018f8b2a9a54748fd81c71d86100c1e69555209d04de05a802d026e0684378825525e618dc18884450aee0a3432083e71ef2376c6938d230b6602940e38817102a217c3fe9079050208dcb458eb4826f02d414681450c82021c033846f0c6e04dc87a81891bc610247f08d371a7600eca5884530b62149440b880f102a4d9ca9e885f0ffa230c83c84030d6e523c08d8f81258e1bc4217825505023aea09bc28d08de00b431b80871aae37bc7fe90031f9e16cc2928445009603dc17f9444816b02d40638247026e116478e809906aa011468a8fc11cea405c0a88f94848f02d48088137081601141ea83cb016a01b473a827725e63c7431b8099089a46fc2919017048e0b647e04277889a119c1f783571f82405c0c985af04ed11ce9798f56881702d480883d5016a04dc23380191cea37e402180a3101e120cae443d5816a04dc06396d308ee3f6216cc18708c216bc16484ac83774bcc7eb4189813a01b4222967b08e648e20abc0a9174902d609b80c70132011405a815708b234541aa8e311cae39f41fa8e4a82af02d41ea83cb026e18dc063844d013246fc291804500da39ec2d981571c624bcc20882471cfa412472b84530316135425696a70b1d055e31b844d013246fc022808708ce01b41f78e5708222ef4a47904918de151c2a486f5089a0d5c73e801901321e2c9ee811f0e3a4b1c73b80351c42032415d40b587aa04dc31b80c7089a02648df8523008a021c233845702ae116468a83550a7a00649b180b51f8a364479283af0312100ca4786151aba3ee4164918b037616ac097873b0a410b26428884f08ea206c981418981320d546c880451a2a3f142268087031216ac60c8791177a02a494c4189a84a462a05ac04308ae021c233806d0c6e0624201948f20920fe430a84d508f623ec48088fd10b6209446693e5016a51e400686b704fa473c8ca4189995e175c158415787aa031c09b815725e60f2c31b844d013246fc291804508ce01b41649363048e06247e1902309123c8a123c44d0132091a0c4c5b326c606247e28f25075e02cc12d8fa2831316cc0c48f0104ef462c208951f109d06262d9895917d623b435b82770ab1055e09b8637018e113404c91bf0a4601b41ab81572046064c2d881892812100c82484d508f6240441293e504b63e720c4c0c7089a0d5c09b8157204618dc04c91bf0a4601b446388c30951055e09b80c70c6e113404c91bf0a460f541f7835708ae0114233806d0b660b647e283af08222ef4a47904902ae2324468917110ae58a4aa581c103123b5a0abc44d06ae364404385470a921bd400c80990c6e529435b878b0cde047c38e8e77258e3b5c01a82a1094a) (ReplayFast.packedGroup 6 0x30bc9594127816a012401886c3005618dc2f885f703de19ac096809b08de019c191835b006a4f24093910e853b0b7c1cc839506dd04b605a82c30061049e3ae834f092e152a018c6c3005602d40168637183219c49fc8bf5222e32e42eb842d089a0bfc9e4815b0f5a51fc18a812d00620edc16983032162049c14e86af16ee02f41829199125d00c609680b50d8619c49fc842d0c6e32e49e4802b02b60bfc3d6947f062a11342eb911717ea30640168031116e0c243f884f7246a0c12184c315061213f40938498853b521418b412d816a1b0c33893f9085a18dc65c93c90056056c17f87ad28fe0c54024844d053a1f2c3e883b500f2031c096802f0626124428d412da792056c024806b06920e04a4286af05d602f4272812c80f301e49604315809208cc0f5832504ad0a7605a86c30c6e32e49e4867100564fe417f87ad28fe056c2269117183200c445b829d09ee13f43f8429da46a126414e817b2d0500c605a80490d8618dc65c93c90ce200ac9fc82ff0f5a51fc0ad844d222e031c033808f062a1fc428384fb028600c218ac0c7016a51fc18a850d0a0200c624c813b053a4aa40d6803086873fe45ee430996560c2406d806b06910cf620192c10e7e190a18bd0b1062d0cc60248643011e0c0c49143298e5a1d7437a8493091e147218bc637084a198407c4313892a0b6a182cdef1ffa3f3c4588ec285ff18dc2128661221d0bb61e18ec285b704ac276402b841a00aa161c245018d00ae84f802a852f1044220402b8c6e02d4233802b089201b40f091bf0a7a14eca3f82b083e34ed40e6402b816a00ac1e480b503e200ac1218c7a851b064c71642818502397c0c38f048503064c0c58e2884ff119c03681e1082201dca9f42798f0e0cc41bc423980da0784208807483e302d401581f1009201b489e86670852119c0f08637082201dc03a904909c651fc3dd81de83e302d40c6c2d105a60124036913d085a119c0f0841104710526233807707f201d2045c39d2b4501d603a930505d500ae01580b52da6113404c9255048a119c0a480b52da6113404c824504fe4fe4233806d03c2495419b827928fe07c40c684930116412213fc245089a18dc361867284f3119c03681e10092474401a827924a90776070829d0f5a0772015c6c308ce01b40f080b5005618dc063809b067e091c208807704734b04233806d03c20124047904903d604ac12b418d809206320ddcbe31f81049e00d95ba805708e40dd80b50baa119c31b86c327920a0413f878b0efe4ac4024806d0112022cae68209040a523c82486f5005619b4093427f88ce18dc36193c9016a19bc216804900da474404580772092048427d827e8503457c49a80c684ff1fb43f887b5234508e63618239018e01b4046904908ce523c05a82330c6e0cfc12393c484ef2d845aa8343168d09664398034847302d4024806d0471091e23381952b4508e6208808e844b2da45a683471685084e2e58b3f16920d145a041e5833e09b20f0c73119f906ee36181ba83bb0c5c91287e8837701b431b846703ba06540dd41dd816a119c31b93c900da554c1188233011a4124275820d05d5000e3378671085a000a0e6cbfb04de1ac20ddc26d018d06561d283a10d61063e38b90a8831b036c25b810a83132c945f28b10828f50aca4190f282830dfc1be8303214d04763b183388237129463541198c6e1b0c49a91a8819f01340b295188197115c40d88c316e24f9205ac0b5018a02d404d811906aa032c80b811b016a026c08c8355051a033c87a80cb08de35bc78e818b028e5b1c29d8411177a554c09f8077067a08d418281410abe281208cc0cf0196046408d818d023a063c7aa8ee32132203c40a905720f24bcc0c48f56831f032c80880cb019e572408d80cb019e0634a58881520f2203c82b811d1e3a06260c480c92529063608d8119019e032c05a811d01b206347aa9099102a41e40c48472831b019c21781c301b252c440b88150ffa41e48088189202e0684b448f391f29062602391fb09361044aa9813f021601dc09bc3050469047608d8119019e032c05a8067023a3d5474c843f2132100c40a904920f2139caa68f56823b4044ae494b1102a41e4aa68ecc8237032c6fc4119819e032c05a809b0232046c09b83351eaa3b8c7a1852b023a4be49428f5709364a6c74c41378232046c06780cb026e4a147ea81bb0aee31e42d7944509364be47ec4137823200ec08d80cf0196028c407881520ae41e409b92f30196405a09bd23323f6126c97c8f0325c63ada08dc0cf019602d431b846f03123f6208cc0b5019e43d4065806708de026c31b8c3b1bba11149649549081e48e400f84f518a212d427792d500ee1e3c19b875d046a0c2c3f540cf805a3fd4065c0cb003101fe03f8372819702d40628087016a019c237809b0196046c87a8137039a4bcc2088bbd209201dc27184eb2962203c40a919b118641e446480cf08a20464811833d098218dc36189350b7a06b40c7411980ce104482484eb00ee11bca4792f321ea021c31b85b3275a58ac3b38ed70d8624d4aa982eb035a0c4c185818c819f00ec97980670822412426a94b11026466c464881510a620b440788c3102e1ff442f9131082a13ac03b806521ea021c31b867b1e4a32f422985b128f21adc77b8935038e0bac0d682ed0de2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c20040579bf2015c8d8840f00da012c05680db23ee404423390490a4a01bc2d780a509aa126c40b88151ed60f7c83c8e750ab219142eb8d6f00ea006401d95a71f29036e06d849b015a01bc80840db80ae103c02583df0bae029440b912320be3e5206bc53108463e5202bc057093646c405690111bf201be29285af2889015e063841300960f6c2158429085a109488f91b101e6019c03785fb0be6015c06b815b2792443c09186af04d64b04047831501b5048e858838118020b9437881ad01c2036e3d686f481af175c0914057a14204fc8aa823103f607e40f58147023e035c02b80db0a3a1cac3ea87c90dea077c1754123a3ee0c8c18b406f80ce03cc209804b07b610ac2168425223e01bc0ad93c9221e0ca437886af0ba242c41c0912906be0b4c08f8123035a145c19287d1049a06ec17990a683770ddc0dd432980ce09ac9609371011e00d49c0811f0a390c961c08c0102a61bc2037d11f00ce104c2eb806f214208a41918dfd1eba44647cc4323a0c224949dd8df880df47dc03783179bfa3b448dc8f9880df418449284151bf201bc0514313875e21ea184c0970c5656bc413430597aa372a181c84123f50bfe6168c2b184e101c66093da85db064c1d78bb285cf38ec70e91fb007e23d4ad78e44852f012c96483df084a44a48a341e98e0a1be4614418da7e207a404740bf805e047a056d02d017e0a5c80b86bf1fce021473e8457015a0634ae594b71f8a3e8c158c3af0c56096c030891d001a4c2443c40ad8042400c6c58d911fce1afc043922d0c0200641588c0b205e02b40548bbd031a16ac16395ca85bf4504036871b209204a416cc06d09ea21cc0fd923c852f02fc80b80212006103c0628e7d2a3609f6ae5818da7ee3e8a05fd02d1c0a405c0c680be84df10443ca8297076a0ecc0a440bf9fce021401e8e7d017e3e8a0c6d0172362063413742758ece56da137c6bf205e381414e9022831b031c80b804b236209f4043807504de09d203ac06d0826412427584e308ce0fe403a84c509ea464c91e824704ad01d6209846707f201dc964911f08560634123807484eb1afc6e082751ebd09be35f8e05204652c42d9826e8587477c9d984d28527178c02182b1258a0a3c149886085631afc2f180f4855b0cdc27787e70eb60ca418042a38b7a593214ec4552a7909f635f80211ff637b413ac5b3014a09bea9e88172336105c20c912311924f3ca22402d904a00b2134c3af16b6249443e94e8844b0cec96a8372836f09740db887484273204b5741f3a1ea357a0f8d06509b907be04f80c6831f09740c741ed836e24a20f3cdc9296636f20eec0430542033413480f0831f18c40c794b2839b09cc59b418fa9221a5a0c2c449087614f429d947f0cdd05f608e9097013a0c020b3c5bb2be5028687a80a0825b14ac16c41278b7a109a08fc01b06250466396818e822f14f41b640ff822e0a8a05ac731023d01f6224857480f717c41c14079808245f2034c093177100c60298b14805b024c582402b85ce0b8c1378274800702d417b8069005a00ac018800300f61f143c986c3016a18dc2378935221e1aac2e88049172a0eda034c02d005600c4001807b0f8a1e443618767016a18dc03c806901fe11ac0f84079805a00ac018800300f61f143bf87930f221b0c05a86370bae19a40248261053a443c21a8be71fea355c7e78ffd200616b4a3f80790a4a0f141988ec300fa051a06dd42b021210bc0bf40578a32520c02b810a80f701ec06d8373016a1b0c31b802d005600c400180690f221d9c7fa8fcf1bde3ff42d980ff224e3d8478940db816a1b0c03d863700d2031a03dc02d005600c4001877f0f261e4405a81190132495c09681271aae01ec0fd85f10d8651fc0ee80db02f9049e015812d016a00b401880030e56049a096c119018a04b20a3c0db096e0d24085412d805a00ac01880030d861e443c9863704c2199c33487671fea400c7358ffd1f7606141d783f304fa2eda093c77f28fe07ac31b86c304c201243ea87bf221e10d4044807b011a07ec18984910a31046631b802b0d8609840168031000602d42fc87910ece03fe7fa90031f9e37bc7fe8525007a23a2034c44d1b6500c60438d46800700ac05a8637000611ac01886c30f664ed488783c9039a16ec08c403180061b0cb624003805602d401686370d8600c41228243024e19bc1588425088a000c9da8be700d23fd46f790031f9e3ff42018fbc80d302d41218c6322be3132001c069011a1b0c31b81270cde11140158069116e100c05a82b1006204b40338425279210b49ee80490486091401681470fd21fc43d684f702ce000c0f382ad01fd079e6f78fcf1ffa223c7614167870e1c840f741478d8618dc3378425279210b49ee84fd0e761cfc28781190f5a07bc1c38b2b01ff059c1794069816a049c1588031025a1b0c31b893500ce00b401582430cde3eec21293c9085a012407f81e703e6095c1958069206e425c10940ff825a1b0c31b81270cde02d4158803100ce1114122802b005a03fc3f885ab1bde400c7e78ffd21420bb207fc067016a012404786c30c6e049c337842d0062090c0a381ed01fe2caa0a3c067016a0124047850d0d8618dc093866f084a4f241588031126a00b401582431f7610b41c382090702073c0a383e5067a40dc7fc822483df) (q (ReplayFast.packedGroup 6 0x551c5ff91c5036105465bb820e804714fc92d8fc10b7a118401182291fea3e541d78c1a8047008c24d8049011e585c1c385d71d9a3fd47ca8041078103ce0428601245a2b94079815702a107de03685bd177a119c0f082c682af05b40d5828d02ad03ce0ba852301e50546022844b16cd04f67cc81511e4101a61ec891b001a574a02bc05100ae3fb402b902900ae10dc09e80ad00d2015c03a841100da07dc8b88ae5042a104403685ad0a4a064c1188c67206241247d484d504b611eca5f93e48463064c46388d12a3e215c212918b172e3f1a09ec057027a10da074c0e918cd04f605680571aee01a45728075082201b40fb9171027a0856aa68edc827b16b42298d99027a374c81880e908fd04f60c99553082201b423380772092547c11a884f05a20c2c8c58fc702e20854277813c83ef149446488fb28f6374c221847a80d3407402bc05104623f8411881f700a2015c056806908a61afca3d88c9192e14947d982411f0228648dd42479cb64fdc7bc4069815a07dc118805100ae149435f845300d2031411c40698d7e51ec46380210a4a16b422993f700d23de47c281931e92119c31180ca847318047208bf115764c32118c1f7015a02141188bc11cf508c60fb80ad00ae08c404282390a4a0eec22986bf28f623248dd847522e2231c20882472a9a392c40d852500d2547c4ab842508ce31745cb8e90848f104422986bf28f6232464b8525077646ec71f86bf28f6231c292845300d2547c2338fc8847300842d68314846307dc02880570d7e18049168c0b01522e120fbc0511fb2404404280ad03ee39d2016c3bb005907de2308525032607dc7ca402d805a4f4a079c461003203cc7ca41f7a396096c0f4c81d017103ce2f1804307760c2202bc0f300ae014405681e903ee00846ed41f78d7e114c010953d1f9907a607980ad00ae02140fb83bb004237ac6d185ad012607a46e441f788a600f4010830512a103ce02b80ad03ee0214079901103ee02b484c805707760214048880f082a240c11841f780ae01440568fd51bba3f2c04881f7014908c62929521235623120fbc80f2a4218ac7bd40578462380411881f7010a015c05685ad05cd08c60fb8057015a114c01e89510b5a021473d85671f3907de02b86bf015a01440fb8ddf28f6231c1188da1055a371a118c6bf1bbe51ec46388c3119216b42298dc710d614948dd801525ea095420882d283ef0bcc02b40f585fe01a202bc051015a3f6404281f71bf1014602880f500ae01d6010900880a301d402892cb00ea0144223809901ea02b402b8453081a24aca1e871b093640a41188c6b1d0501d68d880f51c1603d48148057081e01b407a8d77015a08746e98467209213547b58e83081e01b482484d500ee119c29285ad0096114c03a801909c252c401d8247101e514411c827f11861d9c39f830b23e50876a6a947a842b01b48248bbd09c6087207ad1b101e9048e71c93f71e6103d607a821500ae048c05641e980421afc31593f70206399a091c6bf08a6104ca2f892b0936175c2d8945900420da47c440f5842a0144965821500ae02b422985b10c8e231c46188c922e2111caa485d728b24b2438d849b018a103c036805101321afc09185ff0b7e2ef42e48f4525fa03d49c980c9031a14941cf84d509de13cc61381e90ed216341df8c2d051e4f6c39295e2824716c42298647118e206c22395490bae5164964849b0d7e4bf41918325192e46cc67d81231f410c961b48f728647111c964849b2a920314207806d0132317416c83692092391c9e98fa0862f00847c543159cd60c4e9fb8f8a860b16b47fe42ff92a6161469940f58d7e391c67b80f51f41085602b82ff042a088e0108dee842b012c965821505fe380210ac0c7015a015c2d68223081e1afc229947b119e231c89888c305a6007c12a8285045248f427d821484470bfc02b80ad0446031c02592cb08a616c432388cf125a103c6098609010e1afc1e5807506c651046e64223818e16b420780870d7e114c609947b119e231c89888c305a60954111840f1826007c1428229247a13d42d38075240d0bfe02b82f38d7e02b4175d4d528f10b9e6d382dfa7ee3742169d4212c5a40ea158c06d09221234303803480af015c80e42ad8a4a18ac5ea800f0e9508c687a86e901c508763c191f483f35084a3784e30f0507de73a84610ace3e520adc6df1b8503ce6d28de900be37d41828da481c711a403994211826314427784f50b920ab410e405780ae02b407191f71ae646c4a2f8123018a126c0794123888e4b2425a840f2db65524b69805101322ef416f816881c7015c223815b259212d420796db2a921c6c0368051013202b409186a103ee48f409d84f50c0e4e4c82480350b92481c071816902d6446a0fbc057088e056caa4840f00da51ac02b844702b6552420796db29b24b248d883e3079602b427784f303f1048e22392c9096a103cb6d91b12a9203140368051013202a40fb923d025e04ec27a860727260fec01a85c9089e038c0b48c5d1f820c4c09141f7881e5b6c8d884472592126caa485d7018a08a40fb8c77177a17249c9914709de113c11881932666099480a85af16f908c61738e7083f340442d782fe82b702b402b945f093646c406280f2828f064c9a741239ce20ac47c840f39fea404463a8e7481b7) (ReplayFast.packedGroup 6 0x845988f12820316cc0398021020239bc80693f71f1d040601085b300e611540808e6d0d7a319c074826519c6232446788c7200a3c548cd882b2262206c699906f03060164000800b014637c49aa8ec50826517c24d80ef025e06cc3c78229051104060108073020239ac35c85b328da23248849171044e111c22a802119c6048c1c88c5d0361048e2d9946d119221ac010812323863e2a0d8d3f71ddd040635c845500e654f411140f7842e01ce0258087020201cc07b902b25e603dc81180e91cf504061d080f7810e012c1d8807325f2126c979810101ee06c41168c6b205d040635e85b325f2126c97981b108fe23248b8935110d6103c22291210096031c1d483b30bae487c1da866306d2040406783be8203233c89888c910d60efc302837702020ad475343bf9dca52cc77a4101919e44c4464885b10563f141bb8101056a3cda1dac55d16fa1d9c0548cb88767103c222912125f201b428384ef24fe1e3a1d8d2f306bd0ea6207943d125601b48a383fb207a0ea21d6cc53207a52221d0c3a120510e7e052919b119216cc23f841708320e7a1d4c4f50f1d0e86979864106bd0e7e0258ee7014903d640d80f480d3096c034905e862b16cc18a4211a3aa467c10884c123250e56a3c8fe68397417c84e8701071e51040e586e728e107b67f2947b1fd502b60f680ac858f0b1c132838784b63eaa1c1ce0b205a3b74229947c81ef0da48174073881a50842719285088a01cc234809b01ee0f721c0d4b702da0e02056c4550d7a2fb4056944087033ed41fa8f0a86ff4d6ca5a887286fb1e24a2b4211842247521bcc6bd08aa0664000906886ef3f14afc8e4886eb099404986bd004211541dd941903324c5449e88cf00020174496956320d2254c2ef85d928e2121485c40e782da495c0734371aaea51021aac35520010dbe86b8ede86db0ebcade436786ce519c41a86970d2a1d342e085e886cf1c94393869886c7000c817423d863a061c20e881d268e00340058c9904790d86640959686bf1b1401140db88da01cc27380db20750d6e0018e0c86af3e7c0018fa086ab00843768ec68353071c901909881ef03dc0fb41078352041a1a4c44b01320ccc15385b70c7a35749b041a982da14fc8cf844b08ca139c2db8d0b11fe2e9c9738f6c820f112c04c846509ce14e408391bd06920c0487e83a5182206a417285ce869f0154263927501b20d3c1ef810b0e3a17fa1a7c4c729550d262db943280a31cc4028433d8d6e008a195c81b03260cac34593e481ef0fe407b4339a1ca0cf207bc4450bea03da0bec3390ec205f21a2cf2b2d663b7207bd24501ed0cee010833a867b114c2d695588677000c80443379cde000c736432b8a4a3d22194d17f01e10c96962910b1a650076157817106e20072191c241008a05c41578c53040a00bc0448104864348b4300832101522bd2190c601245a2e9218dd6e917950c3e35d8cc304ca249443e891c8613019c0d09689085e106c62c40d38b5e034a182c6bb07510bfe1c9839722490bce2a28d2481a7064c06993d285df38241ba8dc085db00846f542e78ee6205c40a912320f25b848b541db8072076a0d8c45303610b1e725825d1d090ab6001900a832f065c789428f8172096c1328dd4851b00847fe42818bae0b0213bd149014900de01b8018838b00840e28df284df099412d8f8e83cf232443581e684b300846de4239970e3e22118c25b04ca3e82116c6bd1d09085e010900a842b1af4805420fa5e6088a0fbc3fb292a096206ec04301b907761d6822d0505059e21d8167232507260108df2838b535423f41b188ae57720abc6bd1fdd05462528890826f00847e74133a6560292088c06d008a0264aa9813f02ca036410b8105061e04da07dc4d5019701b42504057a7fa15c2028c72f07fd008e028802300ae3fb2056c4030c12304a02bc111018a032c02b8111296e03ec35f80ad00460144099828128f2234442b85b10902462c728413381f6008402b8111010e112c35f80ad004601440b685b1048e16f40fb8273241a3082098c25704fd032e06580c5022303ec0118051015a1afca3c88c923360442065c0c700ae03ec35f802300a202b4098813d03560a04065920d04e62ec2065c133086210ec29185b10d7e114c32388c7019608e209ec53f02e904ce225809908a616c401086bf0c8e091c46491bf2212188c3268ae717e104c607d86bf0046014409881ab0502092c5d44131818e011421e805681f701447ec802381f610dc0568057004603ec6bb808515ca01d409985bd00ea112c09e81f7026104f60b68193035616c45da41339ba616c40c98d9904de2ef47e39453090e3caa098d03101d316c407440fb80462b9402b80ad0b6216f435f8c0501522df2011d01d00ae014401180ac81e703342f182a12cee03b41a581c5039204cc09883210636077440340238046021473a40dd8bc6577c98540d78c4a3092011c0f315ca52dc7e08461010a0eec01180dd02da035c78e40ddada652dc7e0844b0b7a07dc8fb827301ba06ac146813d04ca2ec206ed1f71f82112c29f80fb0ae21e0492d80dd02a22eac5ff8159170609da0a8cfc12a8a2ddc1764023804605cc0b68ecd1fea06e478e4023a96e3f040118ff51f2a0bbc78e4023889652dc2de853f01f64d842b8878124b60374011850902a2))) (q (ReplayFast.packedGroup 6 0x51e446480fd020239ec29291bb1c9504060108e6b18de51e44688857119e44c446491090b62021ca5b8e57123a12b47188211058d03f6004807301160cf402b80210b62064c07e80e927ee3e2c7ce81e709aa032c7d540fd867a015ca3c88d110ae16c407994b727ee3dd40c9918a803b090400e405781e6021473e827d1cfa52dc7e280571f4503ce19e8085245a03f4a3c88c92212417c7258019067a03f4a3c88c911524c2c46388c3103616c422980210776024c0c9949927ca03cc292832b0206079c24e85910c521374473896926fd03ce07e922d067a51e407988c922120882079c019010a0cf407e9479119222a4985849b118e230c88485b10042114c916844b2366194c3b3958b035603cc7358e851c6257ec06540fd867a021400c8e7d19163e8a079c03103260c82045c073010a00247028da70b620b7a039c009014201cc06280f30b62022a079c0311cbe03cc7ef8353021d03ce0188e5f296e3f1402b8f7e80e7031401880f300e616c407e8bf128b2390207ec5b100622b9a079c0311fcd02860188de2811700c457740738062114c22b8e5e80130024050808525e601cc010831480e7348401082391ccd0026043800908d6083c04c844b066618f403981770a7216dc5d3879a80e7022c042808700e64bcc35f80210132112c199863d0c460a9c7298c611c860ebc6ae8349258638ac3b3883a80e7021c97986bf0132112c199863d0a7211ac15385b7174e35749618767062e096c84e80731235022e04c844b066618f40458177018a008404392f3006234a412385ab0f35022e979802100623ebc7bc8057018a396a02bc6bf04b603f2004c08b25e6002402b808500421afc07994b71f7e39bc1378f8f01fb2474039887681e7002402b808525e61afc02b80211ea639bc6458f8e80af00c401092f31fa5002697980090142021401094b70d72112c29c85b701e6394c72195f92bee21e4715910900ad03ce01086b91f163eecafc932d10ed015e0b680568013112c0798177018a03f4979844b02ee031401086b90b6e5634620849b0ece035c8c78ccb001238e207ec02125e600c47a082471ef2396c2d582cf0ece3102079c0a1010a4bcc01086b90c4a14e42db907f01fa394c71c8c5b18be386c1d7944901ae247c490849b105a217440c936101e638aa07ec29304ca008435c845508963cec66583af001252f48c781870ece3b84063c16d0ae10286979805081174bcc01881c90042376c61b8c39010a368cad2837480e7206c840919727fd014609b8031806201cc0018129018e052c19e821c806305a4091840f0202019c028915500e6000c09480c7013e052ca37846f228e01dc2a6833d0116021c05288152a7a41e401184172a964e1c24d903b014204fc0c180310af63c9a028c073000604a4063814b067a08740398003020204a40638169029616cc2378123228e019c207805120920cf4045808700963b64895947d01fa205c40a8417093633e48988853259251dc27584e300461d9c1b6842908564504098869d03be3f1a0b4c14b0b6601cc0018129067a031c04f808b070604040338123081e01cc8248003025213aca37846f228e014403b80872aa608d4168834f035a40ec34f8022829701cc0018129067a031c04591b105d64092080c1ef018f022c0398003018e031470540c7804204040634129a5e6048e03980030042022c8044101811604a40438073000619ec6d480b5066d031e045812900e619ec0b48336811706cc09180730006072c0d9833d05d601cc00180c7039604040e281b3067a021c8d88467228e1854036840f00a241240258f9b09d604c40a5808b014a205c891905f213a175c3b39549223e10a4215876523fd07160d981230389079e19c947a838b072c0d991b1038a3d7c22985b11e6a2544a2c80390bae0f4c74d41c5836601cc00181cb067a46c4a58919b119251e481141b38d7e040406380c500e6119c8a38615081e000c0e281cb0b6638142299479118e230c0d9802283974bcc08041c5818e46c410d41b3a70e0b4a063c0c7020306cc09181008367088c06280211cd604a60588129018f05a40398087018e02d623391470c2a01b420780512092012c05a412982520cec039412980e6071423391470c2a02c40b4806d081e0144824808700960b7405ac099088e24aca1e85fb056202d409481b2838b04042d98021062506ceb6d82d882d301cc23391470c2a103c001804b02d2111c0634101804246c47fe40f7a3623802039d1b1004201cc7fe802101ee031403981b3020203dc0f984450176026c0e2844f117e097c11241c580e6040410a85b3038906ce010810100e603dc8068123018a37ca091c6bf073d040601081010d7a0a72080c0f700e6048c0d980c5020106ce06284550b6637c435e8c671192233c884886b125a0f2c0e58dc8824701cc07b81d7018a03fe2d981e718cd03de039828d01fe03da080c2f71b7903fe080807301fe048c01085b31ca61af463388cf226257e4721412388aa008435e94a5119e44c407f81b305ee048c79d41b388aa008435e94a5119e44c4464886b01fe06c68e18f710247099448e40ff8b661154091802118c21af40d88bbb26b238e407f8e1a8363368c63383ef11920ee4715412388aa1af4a5288c71036048c11182f5000241ba091c6bd07de) (q (ReplayFast.packedGroup 6 0x115417a8ffc80eb014401b8047007a008435e845500ea02b4055958e80eb00dc023803d00421af422a80750156400a03ac0211aae002422480510136021c1b2405183de00da023c037001a00c47308051015a3e0201bc047018a1af401b807508aa003473d94a50042231c73592f31cfa320472540478d7a00dc03a84550012000c04580671c0216cc01094a51bde232446392f3082211a48b888c31c0a5084a4a954d09aa36bcab08047058a36e201bc037018a1af401b8455004237446f792f30822381460994790c120dc201bc00d00121af404580451a2a008401b925702da05cc0798e531c5657dc721403780121af4006800301424bcc73e9479119221ac01b40a180420034735408b801a369a03ac075018a028203ac0c7001b01cc010800d011600240018075048a039c9ad90d7019e03b407492f3205e40ac7e4812d1e5903a60068009000659cc07440e780ea00340458009000603b407392f301e63b7c817811b205503ce03684110012091404c8049000633bca5a81f7086210cc91b85f70be2446c30d939306fe07ec04784f52681039e004808b048a0084006804908ae000c081967301ce11f467794b511923efc78b847510d60d747c740ed8012022c03a92570042003400180311fa6055c9798feb021e0e047c24075801a01d2074d00126623c5a073c0210012000c1aa400d816207bc010845701ce1af4074958f001a4bcc0799022801b03b401080e701d2563c00686bd08ae3484079c2b52949039e004808b01e6091407680210092115c0588cef296a099435e80e901fe003408092f301ce3c92080c3bb1aa235540cb82ca81ff002404380031f16041c7d1400d8c621af413283bb0116075c22b809300121904a0c837903322324467800d000221ac41a892d047e558c24282910e0e0d9a076c03100a24bcc0748fe681cf55747e2408b816207bc07f80e70116046c00482dd01da000c1b780ed0296002400180ed01ce022c08082dd02460444aa98229032616cc1d7812d231621548988efb04b60a0a091c0ff01ce022c08d80ed0012000c09b81231d65046e22b811a8247022c0c980e70b6603fc07680090006048c8c5884f10363aac12d93e4826f022c07380ff01da115c004800302363a82045c2dd01ce022c07f80ed0012000c09b90d707de3b6c2028f28826f002400180ed01163da4080806d01ce0b742088fab04b602c413980450b6603fc7e283af01660c6c79481111db61294150813701522f3c0c68bc6826f2ca40aa8b2e8253320c5cd4123894a0aec00592d282030b7407385b3011603fc076802108ae00240019007032609bc05c881d104245c4429954d23163b1c86b8fbe81cf0024073808b01fe0eec00180ed1b36008422b80930c82040c03684110202380c0918f631b12409c04c80450086064c1ab8231038e02e440e8823104221ac1c5913111fa476411b842108f6164426a838d07fe1e9c9638965006a032400b82a5299d040605880e701da022c0048003033640bc08087910b7a064c13982c700ae06ac5d741038012000c10a408b81da022a07fc0ed0012000c0188fee81db1af4073c07301ce040c076812308ae0024001810f01fe11fc46488c711a245c442b8129166204dc0c9954d2316052c86b83ef1d21052e00480031f9104de1b180088253206c22b80090006409c0c982310171048e00480030b6616c4813410f8012000c0188fe50b66002400180311fca379c7f581ed166201140c988d11e16215c302918b1f69040e05881ef01da039c22b8009000603fc0228d15020211fc46788c711a244c440d88570206064c05c825b23163dda081c009008a34540018fc5070e2472080c00900060faa07fc0e708ae00240018e09032651e4463881b051d03b6073808ba5e6022a073c0b103de039c22b800901da03a407f810102060fbcae5847f1192231c435881b296634cc0c38ef4820703a413284571f8a247443c913110d6233ca5994a51f35040607380e901fe115c00480032d5611fc464886b05dd03fe076802108ae002497980ff02020fbc081847f1192231c435881b296634cc0c38eee82074bcc07385b305190406979826501da039c01084570202040c23f4101a5e600842d98fb7123a21e414a8f8881ff039c01080ff05d903b6073845700120404022826501d203b403692f308223d7c2d98b31294a3b9446788d10c0a44c442b8fc5075e0a2446c81c081db0114073802108ae00247a78b31294a3b84467860522623cecafc8f3081cf02c40f7845700120994074801901e6011468a810f1f8a0ebc48e94bd10f221dc898882b1036233c837847f001606d40768ed701ce4d8a087c00901e6011468a801900424bcc83f8fbb25e609940108457075e2474a5e887910ee44c4415881b119e41bc23f800b036a03b476140f381d203ca080c25925e60402081c8c9119e21ac89881b0820303a46e040fd85ea3e72079c22325e63812045c021055a002203ac35b0013022c03a92f3067a00248168fa928f2064c1f84075801201d2045c08b010a0024741408b801200c47f640098d7e0024079909923362324a3c8021010a022cb1d40f38d7e00c402892f301e6029400440f3a33623241ca40c780623982045c00900e702c40f74057889614fc0634009801201cc1dd808501160cf4079805708a6) (ReplayFast.packedGroup 6 0x15c03080cf01d2129406e811080c3015c02f845d00c20d94b5983670a8a48b489688a710364c1c0c18c1680c3017c1b280a901020dbc055405780ae039c0228061059e0ebc080805f08ba18ac9028659046e20741148773221221ac44e865125ee0d442eb915080c3017c22e8061023e47340ef852b046d047e02f845d02365acc0d94061808a1514080816b048241b411b8319094a05841aa802f01c20b0a02bc057019e03cc1b7811080af011402f845d067a02a40308057075e090416740a98236040c25292d280af017c22e9205295201a440e82290bae21ac10381c325ed00a6018802904de017c02b827d01520ccc311820104bd02a6123804504b249b440e847525c606c4a5a824b08ea4b8c09e81b080af117416c94b7059e015c19983390c46097c11e81b080af52dc16783af08ba096401186b7078e097a014c031005203b41b1845d03e652dc16783af00ae0ccc19c8623043608f40e2405788ba085c19e83c7043500a60188029023e015c1674029805248b40548045049602c4a5a936303560c82054c041089602c40bb80230d6e02a408891ab00d102a63ca884b0b7a14fc2b79363093604e49834029a96e0b3c014805781ce0ccc311853908d616dc5d383390202117411e81de805352dc1678029075e02a2014c2cf0b7a008c35b802926c60ebc8f6810303660334298809480531adc02f845d059e112c04c816d0a7e015c186925b0fb600bc01483af16be01845b28b5d0afa040a08fc44b013211ac29c85b7066656341538ba70c7a5042054c0b1067a46ac07983c7022101dead2921880db0874036809f15c901b6128821d08ce01b40f083e305ea10449798bbd019601dc27184eb023e0b1c1238259013201141c180a90471047e06584eb09c610445de92f307c60bd41bc807700da011423381e1023e119c1c38236823f427c054c44b03aa00d408f89c901520df41254379a45a0de414a438b88c2024c14a823f0c56064c91d425180e6119c128841125e60e1c113810f06de08821c3c381048e09641c1d51f2b2d0e06080836f026d094614992f3070208dc0188137296e0cf412d8461032609441674381819613542338411177a4bcc03681e100920a54081811b08c20cf4a5b82cf075e514c0d98959234e524c43b913686ff1adc0344379845a0cf4230806886670264225833286ef18ac89c4375813a14fc1804371905a49ba17fc04d01b20bfc0b2916c86df096c0c984610a4a02e48e5881c86db0a7414a862b069d0d9611c8365019d0da68f6811a86cf052c0d9808103310d9608d808101150d6e2a292c71a06087c1ad4363810e020410d435d859e3174081808101550d6e86e94ff02c50d5e0548adc86ab05ac1208b1686a74c1c0a5431d863a018a19dc3af0655017635d862504ca118c1d78305123a52f443c887703260644884881b11a6193c830906f0676254c2ec805d29da45a4308427b903a21ac819406b80d610ba13bc3af04ee029440b88152262214c13d40f591a603d20ddc67b2dad05764b081bb1a6504760b280d902ba047495b434f86d620749a34317862e00621a4c0ab2966040a14cc1010532077a19dc6252ab503d623180f483f343d40fc41fd88de07f219cd6b1069102d6b6980b4823f006c1bf40298052047a05fc029017d01e625280788417081c907820a866f2264196432b8682061c0948bfd06350c5ea5981008377061c0a540d78d76035a004c00903750c560048c7886270024b1842f5801226f2177c0091af10bb6004902085d7002480f42df801232ca16cc0091af50b4e0048d66859f00247e042cb801237f2163c0091bf50b160048d64857b00246b042bb8012352215ac0091af90ab60048d74854b00246a2429d801236d214ac0091b950a4e0048ecc851f00246bf428d801235aa144c009203909f60048f5a84df00247fb425f80123e5a12cc0092031091e0048ece847f00246fa42398012404a11bc009202108c6004900e845b00246fb422780123f6a112c0091f95088e0048fd4844300247eb421d80123f6210dc0091d45085e0048eca842b0024768421180123b22107c0091b5507ce0048c8883df00247ee41ed8012406a0f3c0092029077e0048f1c8397002467a41c980123c0a0e2c0091d1906ce0048ef08363002478f419b80123c820ccc0091dc5065e0048cb082d3002478d415780123c620a5c0091e1904de0049016824700246b9411b80123e42088c0091f0d043e0048f7a820700247c9410180123e5207fc0091f3103f60048cf281e700247f940ed80123b02074c0091e99039e0048ff481c700246f440cf80123fc2063c0091a9502b60048f42815700247ab40a180123cca045c0091ea9021e0048e9880eb00246df405180123d72023c00919a500de0048ddc806300246fc4021801230f2006ce75001300340048003006200dc7f78e8500ce00848058469008e383401e80512056028c2d9880f102a230c83c92f3082240bca10949508a6553426a8edf2ac210bc7964051806e002400180471c1a003474280212016026c0188fef1b3e021c2249099101e466c979841111862324817942108a616c4a3c84d50d6e558479687910b7a339c36e871b01c5011e01b80090006003415e403788aa00dc35e8047007a014403a808b015a03f2045c075006e011c01e80210d7a)))) (q (q (ReplayFast.packedGroup 6 0x6c40b4954d03920bdc0cc94b3036502de03586bb0c4a190413284630026077c01480b1016d02fe320802906bd02de0b586c5039902d63628b368027031c0078013250102be12d854526aa4a740c1831904f602e202fc10100be207497992eb01cd017e13380010c4a0b74435805f0a8a4a7404ac3190475017e149800100be0c3c167405f85ba02c40b580012212099c435932100be22a40148095048209cc5864095815a48b4896405f9256175c8304001851200040804045812a052a000c0b505ba01ac9798001008a20744b080e6808b091492b80450c62099c23180b1005209cc43588a900be08941dd80c702960fbc0b280ed094a44b44848bcf0bae070c105405f80be0ef443580450c62118c0578605017d02be02f9257048a01141338463016200a413982cf2c6e0ebc48486590636070c1148203040e1c74a6281df056e2202000d2f300d6099c23182dd015e207405b896101720574000800b044a03a40c1854507de52cc9a982cf10da03b44168150818f061c1b581e8817f0d3c0ef40b580d64bcc17b80e725d62074057c86b062d02a605290511ab1026629f9340812b4bcc0b4408180520bb4132806da65e416cb25825880d700a41754017802e07ba031c00305d501860fa80132c7101660528059102d016e0d9921b0331016612e86bb224644c43fe9061050a24242eb8bbe80af066407480558a562c2a029c1b300222422002c25d291600146c74033875e2fa401582830d0e3322015c2830cfe0a2a014c07300524bcc073802b002e104c01492f300ae00cc00b96db00be117402a805312f25acc0cb405585be5acc0f940538006117402f80172db60d14a1e84c5096a02640148447054e24ac23583fd23fe464c2e483011a06148c12a805f08ba02dc40e83bd0a9a46ec08f80628067017c22e83bd0056000c0298056805700a4979801700560bd407180c7088e00ca015c45d05ba00a400b8447082624ac2eb802b041a00ca015c00301620b64015837f0395014e1b682c68067104c025809d06220f6c15392d6805304dc02d80290066014c00b91b1000606c411c80eb00d609ba029c0172362064c07283cb00aa16bc352806b00b2203c42788ed014606f40df886500020be43b7805280b3206c4ac835280ab055c4ac880f014900ce00b805b098e447c209813f0052015406c81ff021600cc8508059242a49b202dc02900ae04dc001806b00b6091c83e826e80b7018402d406b802e012c20986a509360f6c21292e50195016e35285af0a4a064c23080ed05760a9401c912b122a129c24f9451101e003c02d876911862de43ab862703e101860c9813280af005c8d882368053005c01484c728be00c2029c8db210900a60148003002e2ef40298447016a31da029c0cb09aa014c001822d058e08fc842800f071500a6029801700c2517c24d802900d60c5402b92d30016017c95f814a80af085c079805702d101ae10880cf046206e40ab4029802e517c24d8003005209641378c75047100a624d806d00520b3c11b8147026d00a600b84470052000c1a0836500d614948fd92d311da003c02f961d022101b600b84470006317416780230d6e01b40a3809480db1adc00b844718ba0b3c1188193075e0da2035c35d01e5018e1b180ec80c3038c1de8029045a014c11f8525000601b41634053a362005e0398016805302c422e91aa803b089c0588221067a064c00e82cf269e0ebc11184c32b3e05cc0e481ab090e2bac2d58af70fb615ba00ec2210546088c1b7810e802f0874001801700620a24979801d0c02014c0148061059e0ebc91686010162092c1b38bef030e2ff41904061a5e641fc0b8834106ca48b41b380e7030e14ac1dd867b08ba018c05487b30d662e2a00ec053005241fc05892f3003a0b3c03081b1047202041374061a5e641fc167823700c2039a00ec46b048200745cb8323278610a421590b11a0603e435182b280a700a405880530a8a03640b281610da2013483f813f248e041403582ff0f3e532c2dd87b30fd501ae9aa81a30a8a03640b28161009a11acab48359015e10ac1ad8bf300d5014e014854501b205940b0804d20fe04fc15b95c5248e0bfc3cf85bb0f66462415f4025827e014c12b90a1004a190a040c31d04bd018622e829880870eec8e040178006018404080290cf602c400b93630356010c12c81b10472118409685310b5e0b3c4ac82c928c605c447681bf1c7a4d4443282f90756008c3ef87cd09462be457e8af10e6d02a6315825b2396434c40e89488087010c09b409584d2040a021c23706de040200bc0290162059415b86d10936025412c8239032616bc00b82cf0606462a00bc5250b5e118415682ef05b2059409f804d01b2041414f82b7096e126c92381450776039404985c70b7209f412f86f50086071c12d8bbd265e434c137881d00be0fdc8b8885b002e136426b855503c6035436b4095826e00a404a82cf028e08da04ac165027e013406c80990b8e4e6c183955307020d92040c061047e08b42928461058e0eec036d61b0326118440e88fb260e1d5c07d80e280c300a4261802305ba05cc09f926900c2104405f85bd0ade1f4c28d4061898605cc09f810926b60f8460485bd0add00a6001802880af03340c3809480530874014806d05f6039a014c06d006200a4144829300da) (q (ReplayFast.packedGroup 6 0x2600e80132416002c8d8804b2592103c214842b07be17ec00690f5081e007c23780bb0096019c09884e305a2568c0f28397074a0e740ca91410eca1f4c0fc87d9049e05fc9e082b900110076009920b001a031488f80178bae005c14480310dd6029200bc2cb05da03fc05291f70075004e8d8800d0096019c04d8013002e517c88f84130bae0f6c5fc84250856007405e86b50d62172496386b71a3600d411b85d7005a09f40508075014a00ee828905e805b093401880c90306537c01d80a3102e448c14485d70ca6417c3b981b3059e07fc0a981590281007600e80190076028c0168816803b007403a402d8ffa00b412f94b305d900b689190612b5e03fa00ec2cb058e0a543499060802f004c025911f08262fe400b808902b600742cd8810803b012c2098bf90016007428c8521052e13b200bc00d0026104c025945f17f2093488f83a5001646c40338c1f2142050c8538017035a008c3e087cf2aee0d0c167401d8f9a008a00bc3a5001a06842cd859d218605ec28b87cb0011004e006804b00ce004c20983db17f210940618017121e007410c8c1f00521e8417596d701ce0064080845b031d00a6214842521fe597200ec00d084a019c0618271074616ecb2e40178096004c2098bf906bd004e88f8413001a019c02580130176023c0068067208a09ac136800325821b6437285fe80270034033904504d6000c0258089011a0f7c913815b0026008c28e804b07b610ac1ef800d08de019c290890f0b2e443a009c04b07b610a40068067208a002c34f8c13182e11c2005c00b05ca0b540068067027608d460f400b801a02ec033809b2416002c36284130276004c28c85bb0045002e006800b034a24fa009c121024a0ba417082d500960f7c0fd8642801704ec005920b00960034033809b223e104c60f81eb0256008c3ef85188017004c214800d0176026c17482e105aa012c88f84130276002c0a4851d0c8607ac16d40138096474a007d21b020100360068001807e0b7400780010a720112007c01300d600048d8800f25e60c14112401380d6000400780290162004c00b82cf296e563424d80d701d20cd4083401380d6004c00b82ce8027003c03586bb000216dc2258177188225843b3881d221257ba000c0010052004c0f6401780ba003a009c001001e46c4110801300ba3f12009c0012362088400794b701564e440814001802e0004039801301ee131ca2f40138026005c0078029000201cc165823f006e49ac021829c8027005c2bb800f0c8200740c98017005a49ac009402d802e01340b9802c809b003c014800103ce010c0ab402d816215dc0d5800f0c8200a419e86c515ed004e0078001057a0b1401481e708c215dc320833d27a600b4009881d0a5a14bc884811b00d242742ec9594802f000411b82dd001e005c1dd84610126064c02694b7009e1894699881d106a148c0ba404f801e11842bb80290c82014407f85e3067a01a2026c00f08c215dc0148641059e013419e83af078e03fa026c2cf00270ebc009401785ba0a4c00780292362005ca7e826527a6484c41181c9226214fc48e804582ea0b3a021c5310059004e00786bb198e03d443b400f85ba004c0008043046e0114007853f00f9003e67f800f059d01160bb82cf02da003e014804d001e066c31892790402064c022404d816200a413980ff06260cec0d94043808609640c9825f00520bb493c8012808700a4176825f0c62004c979820104dd004e014801900260bb412f8073058e000411c94b7059e02044119131037657e2009c2dd002600fe00082368027013c12294b503be013c12294b7059e52d4007c101016200a413983af04b60caa005c0df2c85000616e806b04ca002c0268463002603640b28001001e15149aa80af02c2060c05c881d2212330c167805f021a0abc1ac80a10d420c94087400f817e0006009800b0002059406c806b04ca118c049800f04b2097c036813f0c6220948a18043044d003e009800b0002059403590d724ae0b3c007803f01a6040a01fc16501b2013493c8183023a0b4409f92428027004c00080b1005209cc035826526c606ac0944013801602dc167806b0d76189401f826508c6004c0b481b300d2175c979832306cd00fe014803f0aee0d7a01fc06b0016435c06982ce801702d4320806b01660b3c06980c7075e02c4014800b001e09cc92b8245029a099400082f702060a3411084a506362f3c73994c502522f1c0c8803f076e0e4c1cc8bc917b60c7c1a387a917b225943eb894727b62f5a01fc2d1028608cc19883570a0606d45e8400f80d6034c00080aa801702d405982cf00d60994320846301a60ebc06382a1001620c441491310ffa228440d905703ba0a0c8e18351069634cca4c895704561db41488191065a225c07e82cc80170ebc0358101007e0a8423191c310de1ff440c882306a241bc005800f01e2154403840cb81fa0cda063c001042d02d605982cf016a246c40d8081016f0c3c03540b580d6330c069800104b102ce05b806b04ca00a40588001016605ac13983ef067a02d2059c0b7000201ac132834108c60c549b18d33103a20848b8847510d623f406381c5042e415442485af01a2518c059859105f20eac3d180cb106e04d2065cd33103a099444983270c624bc2063c0b700024d8c18a806b23ca) (ReplayFast.packedGroup 6 0xcc009820508060f5c9ea821c80770034062801b004a0d0401d803f843a02140018005020100ee06282f7049d0096004849b001a026c1a08087008e0cd404583af018a060403a912b00de205c055913108da00940258413096a004c589807f04a5004e23680670066023c769801322bd00ce236822906160a0c01d83b6804b003410e808500060014050401b80360094015c4c300110096106800d018a003400d91b1043a021400484c1096600cc01580248067000c922828f0396486c0104025801200942b4834102f200348d8821d010a112400181d72182126c1ba80c1049219dc5e385d705820b2c12e8294804b0d040eb8249004900ae1508292804b00348d8821d010a0d040eb800921821304259849b161e0a840f9820f248a0b042eb9236803708dc0eb8341003600ac012809f049100ae00680c50062003400484c7043a0214033849b05824f542eb85e50bba100c8508229007e52c440b88a122621054032809107760ebc01993a117d2486c01582630d0e1adc46286710a4e14a43b380cb069900fe0068009098e0874031808480770954009401b8012126c00681d7068203140c0801b296201bc40b8815224641e4860803b043a02ec20984b5007e094c58782a1042e091c2dd877319860b9ca938d53042a1adc8bc8119085607f201fc00909360dcc2eb81db052500ee00d8009093652c440b87fd0682060400681d7010a0b0400182490682075c00490c1161e0a840ec82151212086a00dc341030200240eb820f075e0a8400d8b0f02aa2c4a00dc3410491000600680c5043a0a4c252801b0002550c09b4001843a0004149801b045a0d8414a401b843a001c149854d013a11b42a281a10602036c01d801b101e229c89580768037420400d912b0061006e10e80850202204c84681a101b601dc2a681a10c4615140048c5904aa06a401f81630032006c01780e104860b0a01fc255012900ee0d0846d05e605f41cd8c5880030a4c10e803f0076000402080c505950106aab888e807f0874252803f0002031497982cb2a8607b201fc21d0077000c042800c800f0874003800d052612940ef80850006031401d82ca800f077c33d821d001a001c24d80c5007e16bc8fd818b11ee4ea420a9099041d00fe006821d018a14ac01f820f042e4264979841501da2c2c10d403f843a19ec003849b004a00ee020852b2132029c9468037902606d41b8402d818a00c2014c03509220b0a00ac29f2b41004e0d380c28023190419e400180023a12004c009001a004c003c101004a001c004800d00220054042822703de53f40db83af2b320b3a00ac007013200460128007001200342de8011010a089c0f781c929fa029412e95f7102e107c0548029059e448c3fe82290ece0124830838f0ade175c0e18cde8023001c2de8025001211243c8944326820b5c08b8011002a00a6056921b03dd00561759099102e1ff4407803d0c62016c03083488023001c29d843b001a0cfc00a801103bd005612183e928fe1cc417482e30e5a0a340d68ba080230094006833f000e002c00482cf02f204fcb3581850d6e57dc0f782fd03d9001e0058031000e486c1754007846e00340058009000a0b3c0148015004a001c01b8085007a029440b880f10261ff4640882d12120d2400881c300921654121802d042d00de318809704420294292845f102e203c40687fd0971001e0128009001a0684a438545014a205c40987fd105a4df418c8163043a24240e18011000e0c5c00680850036090c149802d894a0ca44584025801600c200ac00b006200a43188009001600141678237001a025c0128315014a205c4078813102a10543fe9057105a41e45858909002a070c4b58169044202ac0798079010a104410b8243075a304a012d2f30012029420a8057004a089402a81c8804b003404280a5102e1ff448481c3226209740058243004a05ec58b84a505250096006808504860cfc97990b7055e04fc17896032912175c11487f90506100ca0083a7004a09e4a3f40298012002c00282cf046e00340f78051059602940428049101e204c40a9057105a41e4016819b00f20854157813f05e2042c2eb80c90ff24a54014402d801a00240f7800b059608dc2ca8215111e5534014c40303da512caab4005801a08dc0338341000a0a3c15a81ef00a20b2c1d780a5007a205c40788150ffa415c4299079003a066c01481ed0b5e01bcaa681c12316128c10a812f0226060c21780d9035e07448f783d10da900a616582b5051e08dc006806708da0684117830905e64ba410a818107363fe412b888f16ea05f4201802907090076006918d1b1e581c0c1825518b207b2002c237003a001409b845f05560724109829c800b08dc979802d000a077a016c0e3029e0a7200ec341046e0034033801d026e11b40d0822f0a8a0bcc1cd8dbb1ff205f4732821f195a16a4014842f09ee06041c2968c803b09743188097001a019c2d7801d009200b401b80a5101e09dca90841101cd00b622f852504ba18c4006806707760d8464090d3101e070c052842f041d007603a82130159004e00180850439002e062800c80130034062801324160a2401880a5102e448c88f85d70012417c08040098026447c2fd800d2416048c00e80bb0d6e0cf400481670015007e12b808305520812005c2610045))) (q (q (ReplayFast.packedGroup 5 0x34033819f01860e8c001800908525a641af40018062012400680030012126c04d8067000a0b3c17b8243043a004411b8013000e57140008029084a10a401781cf0582175c00d819f065d006e19f8067003e09c40ce80c2800f00c417b8011046e004c10e8005059e090c006833f0012126c03393d50582426420185d7102a41e4003846925e63144a10831509d613bc2ad8275003d001e17b8031002208dc0098007000a0b3c12182f7043a000c11b800909360b042eb80830c3e01ec9ea9557001a0e242019099067e019c25b84c922aa1bd43c38cb700364a943d796988037205483c91fb082a0c540108b0b01e5004e10e80090936004c006401185ee08740188009093600340088013a1ea50049ea4011800a0b3c00484c109660bdc10e800d067e126c1408b92800700340168011001a000c042821d0012131c1494011801a000c042821d236208dc004912b102620b440a9079002200e424d81df24de4d440da8114802300240068003010a08748d8912b102a41e424d8013002208e48fd82588023003400880090936000c042821d236244ac40a9079003a204c4168817226200e404f8005059e00841bb91b90ece175c00d4021823647ec081401d85a647ec146401b801a000c042821d08264484215806703ca0024263804b02de11bc24d809b0036307c09792c101de09ac0648035004e074c35a87ad23fd006e006806703ca000c0b78085043a012c0048229050a0a2c12a83a70de2067412b824d031a55da009cf610019002e01c80090936028c40b88130ffa20b493780ef00a6066a002c01b001a002400280250026002c024800d067e00ac0118403243a087400e802108061124001800d0136019c00495a508d20ac40fb935706e9007600981010046100c90e821d0012126c16085d7075e003419f801d036e1adc093401d801200340018023098212cc201921d043a42644079057102e1ff401e8449067e0a3c00e924503360dd4234955680470024011800b0012126c9ea8030804b02140114013801a031405083af00120d040098023897e0872009c075001a002424d80850582000c2eb8051036e1e4435b837a800b001400484c7001a006c062803f0019001600680c500620d0400680c50302006c012800909360ebc05288172262004c0198b1302aa0014a42800d06820ebc5898049067e0bdc011835f0d6e1f3c3ed846f050e0a2c0c4825504520e4c5bb827f128100ce00680c500660bdc1a0824e8067003406280090936006c002c21d010a000c11b800500de040a009c00d018a029440b9131075e0d040c0801b004a00ec0248009093600340338b1302aa) (ReplayFast.packedGroup 3 0x44ac08a80370535001e006803100020024042821d098e46c411b800525e61aec0528415000e071410d805501d9001e001800d010a08748d88237014a205c89884130092002424d80670072002c89b829b03bd00160068001010a08748d88237001200c424d800500de0a342dd81a12c4900160188003001a0004042821d236208dc00484c70826012424d8005059e001c052806f102e204c3fe882d002e4484214801104b207b4081821700b20e3c01c80148023012419f8067034208bc97482711cca007c10f8cdf04120d640af4007801a0004001800708da0d7a003c00d0002000c042821d0826001c00b9120800f)) (q (ReplayFast.packedGroup 1 0xc40068001010a08748d882370012131c24d8007048e002c0d84007801a0004042821d000a46c400182370012131c018849b000e08540cd800b8072) (ReplayFast.packedGroup 0 0x680c50006000401882eb001e0062000c001000a000c1af4005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43840 : (runProg 6 (evenMask 217) (s43840,get4 s43840 0) p43840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6243 := (m.poolC false [12, 20] [58] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h22 h24 h38 h52 h68 h72 h80 h85 h88 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s43840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,Z7785,(R u1 Z3 1)⟩,⟨Z929,Z4308,Z929,Z929⟩,⟨Z1817,(R Z5487 u22 22),Z1817,Z1817⟩,⟨(R Z2590 u116 116),(R (R Z7023 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u68 Z176 68),Z3564,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u24 Z1219 24),Z4564,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6197,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2811,Z7165,Z2811,Z2811⟩⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,⟨(R u27 Z1404 27),(R Z5074 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2259 108),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2951 57),(R (R Z7349 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4052 u14 14),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1552,(R Z5176 u14 14),Z1552,Z1552⟩,⟨Z2392,(R (R Z6657 u52 52) u116 116),Z2392,Z2392⟩,⟨(R u128 Z3187 128),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3386,(R Z7815 u104 104),(R u65 Z24 65)⟩,⟨(R u91 Z977 91),(R Z4368 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z5568,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2646,(R (R Z7049 u52 52) u116 116),Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3603,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1324,Z4628,Z1324,Z1324⟩,⟨Z2126,(R Z6243 u85 85),Z2126,Z2126⟩,⟨Z2840,Z7213,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z548 91),Z3814,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1457,(R (R Z5098 u14 14) u22 22),Z1457,Z1457⟩,⟨(R u108 Z2275 108),Z6525,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2998,(R Z7375 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z765,Z4116,Z765,Z765⟩,⟨(R u91 Z1596 91),(R Z5214 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2430,Z6891,Z2430,Z2430⟩,⟨Z3211,(R Z7621 u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3441,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,Z4432,Z1138,Z1138⟩,⟨(R u101 Z1904 101),Z6084,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2753,(R Z7097 u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z336 72),Z3666,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1367 27),Z4688,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2155 108),Z6282,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7257 u104 104),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),Z3854,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1500,(R Z5116 u14 14),Z1500,Z1500⟩,⟨(R u101 Z2313 101),Z6560,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,Z7522,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4168 u14 14),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5325 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2490 57),Z6954,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3292 128),(R (R (R Z7708 u52 52) u104 104) u116 116),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1155 24),Z4496,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z1973 37),Z6136,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2791,(R (R Z7133 u52 52) u116 116),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z450 65),Z3718,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),Z4988,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2197 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2934 121),Z7311,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,Z3881,Z669,Z669⟩,⟨Z1536,(R Z5144 u14 14),Z1536,Z1536⟩,⟨Z2368,(R Z6605 u104 104),Z2368,Z2368⟩,⟨(R u121 Z3149 121),(R (R Z7553 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z906 u22 22),Z4232,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1763,(R Z5437 u22 22),Z1763,Z1763⟩,⟨Z2559,Z6996,Z2559,Z2559⟩,⟨(R u128 Z3308 128),(R (R Z7755 u52 52) u116 116),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3341,(R (R Z7791 u52 52) u116 116),(R u1 Z8 1)⟩,⟨Z933,(R Z4324 u22 22),Z933,Z933⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z5493 u22 22),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨Z2594,Z7029,Z2594,Z2594⟩⟩,⟨⟨(R u72 (R u68 Z184 68) 72),Z3570,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4580,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u57 Z2076 57),(R Z6204 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2817,(R Z7175 u85 85),Z2817,Z2817⟩⟩,⟨⟨Z508,Z3773,Z508,Z508⟩,⟨(R u91 Z1424 91),(R Z5085 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2263 108),(R Z6441 u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2955 57),Z7359,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z727 16),Z4068,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1564 27),(R Z5181 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2401,Z6667,Z2401,Z2401⟩,⟨Z3194,(R Z7599 u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R (R Z7837 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z989,Z4384,Z989,Z989⟩,⟨(R u101 Z1891 101),Z5647,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2708 37),Z7058,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3633,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1344,Z4644,Z1344,Z1344⟩,⟨Z2137,Z6254,Z2137,Z2137⟩,⟨Z2850,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z557 91),Z3820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,(R Z5102 u14 14),Z1470,Z1470⟩,⟨(R u37 Z2284 37),Z6536,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7390,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4130 u14 14) u22 22),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u24 Z1608 24),(R Z5218 u22 22),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2434,Z6898,Z2434,Z2434⟩,⟨(R Z3234 u64 64),(R (R (R Z7627 u52 52) u85 85) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3447,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4448,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1939 101),(R (R Z6088 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2764,(R Z7102 u85 85),Z2764,Z2764⟩⟩,⟨⟨Z406,Z3690,Z406,Z406⟩,⟨(R u27 Z1372 27),Z4704,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2159 108),Z6362,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2916 57),(R Z7266 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z639 u14 14),Z3861,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1513,(R Z5125 u14 14),Z1513,Z1513⟩,⟨(R u101 Z2322 101),(R Z6571 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),(R (R Z7527 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4181 u14 14),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5419 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2516 121),(R Z6962 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3296 128),(R (R Z7728 u52 52) u116 116),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3517,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1174,Z4516,Z1174,Z1174⟩,⟨(R u101 Z1997 101),(R (R Z6153 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2797,Z7140,Z2797,Z2797⟩⟩,⟨⟨Z473,Z3724,Z473,Z473⟩,⟨(R u91 Z1392 91),(R Z5059 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2203 108),(R Z6410 u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2938 121),Z7317,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z704,Z3885,Z704,Z704⟩,⟨Z1540,(R Z5155 u14 14),Z1540,Z1540⟩,⟨Z2374,(R Z6609 u104 104),Z2374,Z2374⟩,⟨Z3166,Z7559,Z3166,Z3166⟩⟩,⟨⟨Z911,(R Z4256 u22 22),Z911,Z911⟩,⟨Z1774,(R Z5451 u22 22),Z1774,Z1774⟩,⟨(R Z2563 u52 52),(R Z7001 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨(R u128 Z3312 128),Z7760,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),(R Z4340 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5507 u22 22),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R Z2618 u52 52),Z7037,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3579,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4596,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2100 121),Z6216,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2825,Z7186,Z2825,Z2825⟩⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,⟨(R u91 Z1428 91),(R (R Z5090 u14 14) u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2267 108),Z6496,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2975 121),Z7365,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4084,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1572 27),(R Z5189 u14 14),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2406,(R (R Z6676 u52 52) u116 116),Z2406,Z2406⟩,⟨(R u128 Z3198 128),(R (R Z7606 u85 85) u104 104),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R (R Z7849 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u68 Z1018 68),Z4400,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1895 101),Z5943,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2716 37),(R (R Z7064 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨Z1351,Z4660,Z1351,Z1351⟩,⟨(R Z2143 u44 44),(R Z6262 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2856,(R (R Z7244 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z566 16),Z3828,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1477,(R Z5107 u14 14),Z1477,Z1477⟩,⟨(R u37 Z2291 37),Z6548,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7492 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4144 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5231,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u16 Z2444 16),(R Z6919 u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u128 Z3241 128),Z7691,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1146 u85 85),Z4464,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1959 37),Z6106,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7118,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z417 1),Z3696,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1379 91),Z4720,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2163,(R Z6370 u104 104),Z2163,Z2163⟩,⟨(R u57 Z2925 57),(R Z7270 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z644,Z3866,Z644,Z644⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z5131 u14 14),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2335,(R (R Z6585 u52 52) u116 116),Z2335,Z2335⟩,⟨(R u57 Z3123 57),(R (R Z7535 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4196 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1734 u38 38),(R Z5424 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2529 121),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u128 Z3300 128),Z7738,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4532,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2016,Z6158,Z2016,Z2016⟩,⟨Z2801,(R Z7146 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z484 u14 14),Z3745,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1396 27),(R Z5065 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2251 108),(R (R Z6417 u85 85) u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2943 121),(R (R Z7324 u85 85) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z714,Z3918,Z714,Z714⟩,⟨Z1544,(R Z5162 u14 14),Z1544,Z1544⟩,⟨Z2379,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2379,Z2379⟩,⟨Z3177,(R Z7579 u85 85),Z3177,Z3177⟩⟩,⟨⟨Z918,Z4272,Z918,Z918⟩,⟨Z1787,(R Z5462 u22 22),Z1787,Z1787⟩,⟨Z2574,Z7006,Z2574,Z2574⟩,⟨(R u128 Z3316 128),(R Z7770 u104 104),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R Z7809 u104 104),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),(R Z4355 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),Z5536,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2641 u116 116),Z7043,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3596,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4612,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,Z6224,Z2112,Z2112⟩,⟨Z2831,(R Z7207 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u27 Z531 27),Z3791,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,(R (R Z5094 u14 14) u22 22),Z1447,Z1447⟩,⟨(R u108 Z2271 108),Z6513,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2979 121),(R Z7371 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4100,Z739,Z739⟩,⟨(R u91 Z1586 91),Z5204,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2417,(R (R Z6692 u52 52) u116 116),Z2417,Z2417⟩,⟨Z3202,(R (R Z7610 u85 85) u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1065 u22 22),Z4416,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1899 101),Z6067,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),Z7086,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3658,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1356,Z4676,Z1356,Z1356⟩,⟨Z2148,(R (R Z6277 u52 52) u116 116),Z2148,Z2148⟩,⟨Z2862,Z7251,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z595 108),Z3837,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1495 u85 85),(R Z5112 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z6554 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z7497 u52 52) u85 85) u116 116),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4156 u14 14),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1659,(R Z5317 u22 22),Z1659,Z1659⟩,⟨(R u128 Z2464 128),(R (R Z6928 u52 52) u116 116),(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨Z3251,Z7700,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨(R u24 Z1150 24),Z4480,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u37 Z1969 37),Z6130,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,Z7126,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z437 65),Z3707,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1383 91),(R (R Z4906 u14 14) u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2188,Z6384,Z2188,Z2188⟩,⟨(R u121 Z2930 121),Z7284,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z656,Z3875,Z656,Z656⟩,⟨Z1531,(R Z5136 u14 14),Z1531,Z1531⟩,⟨(R (R Z2353 u14 14) u38 38),Z6590,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3138 121),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z892,Z4216,Z892,Z892⟩,⟨Z1755,(R Z5429 u22 22),Z1755,Z1755⟩,⟨Z2547,(R (R Z6988 u52 52) u116 116),Z2547,Z2547⟩,⟨(R u128 Z3304 128),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3546,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R Z1200 u85 85),Z4548,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2032 u38 38),(R Z6181 u85 85),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2805,(R Z7150 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z495,Z3750,Z495,Z495⟩,⟨(R u27 Z1400 27),(R Z5070 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2255 108),(R Z6426 u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2947 57),(R Z7329 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z718 u80 80),Z3938,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1548,(R Z5171 u14 14),Z1548,Z1548⟩,⟨Z2385,(R Z6619 u104 104),Z2385,Z2385⟩,⟨(R Z3181 u64 64),(R Z7588 u85 85),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z924,Z4288,Z924,Z924⟩,⟨Z1812,(R Z5478 u22 22),Z1812,Z1812⟩,⟨Z2586,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2586,Z2586⟩,⟨Z3322,(R Z7774 u104 104),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R (R Z7787 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z930,Z4312,Z930,Z930⟩,⟨Z1818,(R Z5488 u22 22),Z1818,Z1818⟩,⟨(R Z2591 u116 116),Z7025,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u72 (R u68 Z178 68) 72),Z3566,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4568,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u57 Z2067 57),Z6198,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2813,(R (R Z7167 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨(R u91 Z1421 91),(R Z5079 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2260 108),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2952 57),(R Z7354 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4056,Z724,Z724⟩,⟨Z1553,(R Z5177 u14 14),Z1553,Z1553⟩,⟨Z2394,(R (R Z6658 u52 52) u116 116),Z2394,Z2394⟩,⟨(R u128 Z3188 128),(R Z7594 u85 85),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,(R (R Z7833 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z4372,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5587,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2700,Z7051,Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3613,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1329,Z4632,Z1329,Z1329⟩,⟨Z2134,(R Z6244 u85 85),Z2134,Z2134⟩,⟨Z2841,(R (R Z7219 u85 85) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1461,(R (R Z5099 u14 14) u22 22),Z1461,Z1461⟩,⟨Z2276,Z6533,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7384 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z766,Z4120,Z766,Z766⟩,⟨(R u91 Z1597 91),(R Z5215 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,Z6892,Z2431,Z2431⟩,⟨Z3225,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z4436,Z1139,Z1139⟩,⟨(R u101 Z1936 101),(R (R Z6085 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2754,(R Z7098 u85 85),Z2754,Z2754⟩⟩,⟨⟨Z352,Z3668,Z352,Z352⟩,⟨(R u27 Z1368 27),Z4692,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2156 108),(R Z6350 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u128 Z2887 128),(R (R Z7261 u52 52) u116 116),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3858,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1501,(R Z5117 u14 14),Z1501,Z1501⟩,⟨(R u101 Z2316 101),Z6564,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R Z7523 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z830,(R Z4172 u14 14),Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5341,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2493 57),(R (R Z6955 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u128 Z3293 128),(R (R Z7719 u52 52) u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1157 24),Z4500,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z1974 37),(R Z6138 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2792,Z7135,Z2792,Z2792⟩⟩,⟨⟨Z455,Z3719,Z455,Z455⟩,⟨(R u91 Z1389 91),Z5020,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2198 108),Z6390,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2935 121),(R Z7312 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z670,Z3882,Z670,Z670⟩,⟨Z1537,(R Z5146 u14 14),Z1537,Z1537⟩,⟨Z2370,(R Z6606 u104 104),Z2370,Z2370⟩,⟨(R u121 Z3150 121),Z7555,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z908 u22 22),Z4244,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1765,(R Z5441 u22 22),Z1765,Z1765⟩,⟨Z2560,(R (R Z6997 u52 52) u116 116),Z2560,Z2560⟩,⟨(R u128 Z3309 128),Z7756,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3343,(R (R Z7792 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z934,(R Z4328 u22 22),Z934,Z934⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z5495 u22 22),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2606,(R (R Z7031 u52 52) u116 116),Z2606,Z2606⟩⟩,⟨⟨(R u72 (R u68 Z185 68) 72),Z3572,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z4584,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨Z2086,Z6210,Z2086,Z2086⟩,⟨Z2821,Z7178,Z2821,Z2821⟩⟩,⟨⟨Z509,Z3775,Z509,Z509⟩,⟨(R u91 Z1425 91),(R Z5087 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),(R Z6442 u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2956 57),Z7360,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4072,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1565 27),(R Z5182 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2402,(R (R Z6673 u52 52) u116 116),Z2402,Z2402⟩,⟨(R u128 Z3195 128),(R (R (R Z7601 u52 52) u85 85) u116 116),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R (R Z7838 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u24 Z990 24),Z4388,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1892 101),Z5770,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2710 37),Z7059,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u72 Z288 72),Z3635,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1345,Z4648,Z1345,Z1345⟩,⟨(R Z2138 u44 44),Z6257,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2853,(R Z7225 u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),Z3823,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1472,(R Z5103 u14 14),Z1472,Z1472⟩,⟨(R u37 Z2285 37),(R Z6538 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7392 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4132 u14 14) u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5219 u22 22),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2435,(R Z6909 u104 104),Z2435,Z2435⟩,⟨(R Z3236 u64 64),(R (R (R Z7628 u52 52) u85 85) u116 116),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3449,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4452,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1940 101),Z6101,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2774 u38 38),(R (R (R Z7103 u52 52) u85 85) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3691,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1374 27),Z4708,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2160,Z6365,Z2160,Z2160⟩,⟨(R u57 Z2918 57),(R Z7267 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z640 u14 14),Z3862,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z5127 u14 14),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2325,(R Z6572 u104 104),Z2325,Z2325⟩,⟨(R u57 Z3116 57),Z7528,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u1 Z842 1),(R Z4184 u14 14),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1712,(R Z5420 u22 22),Z1712,Z1712⟩,⟨(R u121 Z2519 121),(R (R Z6963 u85 85) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u128 Z3297 128),(R Z7733 u104 104),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3519,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1193,Z4520,Z1193,Z1193⟩,⟨(R u101 Z1998 101),(R (R Z6154 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2798,(R (R Z7141 u52 52) u116 116),Z2798,Z2798⟩⟩,⟨⟨Z475,Z3739,Z475,Z475⟩,⟨(R u91 Z1393 91),(R Z5062 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2205 108),(R Z6412 u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2939 121),(R Z7321 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z705,Z3886,Z705,Z705⟩,⟨Z1541,(R Z5156 u14 14),Z1541,Z1541⟩,⟨Z2376,(R Z6612 u104 104),Z2376,Z2376⟩,⟨Z3167,(R (R Z7561 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z913,Z4260,Z913,Z913⟩,⟨Z1775,(R Z5452 u22 22),Z1775,Z1775⟩,⟨(R Z2565 u52 52),Z7003,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨(R u128 Z3313 128),Z7761,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R Z7805 u104 104),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),(R Z4344 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5510,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R Z2619 u52 52),Z7039,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4600,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6218 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2827,Z7204,Z2827,Z2827⟩⟩,⟨⟨(R u27 Z518 27),Z3786,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),(R (R Z5091 u14 14) u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2268 108),Z6497,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2976 121),(R (R Z7366 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4088,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1580 91),(R Z5190 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2407,(R (R Z6689 u52 52) u116 116),Z2407,Z2407⟩,⟨(R u128 Z3199 128),(R (R Z7607 u85 85) u104 104),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1029 68),Z4404,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1896 101),Z6036,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2719 37),Z7065,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3642,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1353,Z4664,Z1353,Z1353⟩,⟨(R u108 Z2144 108),(R Z6264 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2857,Z7246,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z577 16),Z3830,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1483,(R Z5108 u14 14),Z1483,Z1483⟩,⟨(R u37 Z2294 37),Z6550,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,(R (R Z7493 u85 85) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z783 16),(R Z4148 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u128 Z1636 128),Z5264,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u16 Z2450 16),Z6923,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u128 Z3245 128),(R (R Z7693 u52 52) u116 116),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),Z4468,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1960 37),Z6114,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7119,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3697,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1380 91),Z4724,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2168,(R Z6372 u104 104),Z2168,Z2168⟩,⟨(R u57 Z2926 57),Z7278,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z645,Z3868,Z645,Z645⟩,⟨Z1527,(R Z5132 u14 14),Z1527,Z1527⟩,⟨Z2341,(R (R Z6586 u52 52) u116 116),Z2341,Z2341⟩,⟨(R u121 Z3132 121),Z7537,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4204,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1735 u38 38),(R Z5425 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2532 121),(R Z6968 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u128 Z3301 128),Z7739,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4536,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2017,Z6163,Z2017,Z2017⟩,⟨Z2802,(R Z7147 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z485 u14 14),Z3746,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1397 27),(R Z5066 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2252 108),(R (R Z6419 u85 85) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2944 121),(R Z7326 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z715,Z3926,Z715,Z715⟩,⟨Z1545,(R Z5163 u14 14),Z1545,Z1545⟩,⟨Z2380,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2380,Z2380⟩,⟨Z3178,(R Z7582 u85 85),Z3178,Z3178⟩⟩,⟨⟨Z920,Z4276,Z920,Z920⟩,⟨Z1788,(R Z5470 u22 22),Z1788,Z1788⟩,⟨Z2577,Z7007,Z2577,Z2577⟩,⟨Z3317,(R Z7771 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R Z7810 u104 104),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),(R Z4356 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1881 37),Z5550,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2642 u116 116),Z7044,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3598,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4616,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,Z6238,Z2117,Z2117⟩,⟨Z2834,Z7209,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z532 27),Z3810,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1450,(R (R Z5095 u14 14) u22 22),Z1450,Z1450⟩,⟨(R u108 Z2272 108),(R (R Z6517 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2980 121),(R Z7372 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z750,Z4104,Z750,Z750⟩,⟨(R u91 Z1590 91),(R Z5208 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,(R (R Z6693 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3203,(R Z7618 u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1066 u22 22),Z4420,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1901 101),(R Z6070 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),(R Z7087 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z326,Z3661,Z326,Z326⟩,⟨Z1357,Z4679,Z1357,Z1357⟩,⟨Z2150,(R (R Z6278 u52 52) u116 116),Z2150,Z2150⟩,⟨(R u24 Z2863 24),(R (R Z7253 u52 52) u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3839,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1496,(R Z5113 u14 14),Z1496,Z1496⟩,⟨(R u101 Z2307 101),(R (R Z6555 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u128 (R u108 Z3090 108) 128),Z7513,(R u128 (R u108 Z3090 108) 128),(R u128 (R u108 Z3090 108) 128)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4160 u14 14),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5318 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u128 (R u108 Z2467 108) 128),Z6929,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,⟨Z3252,(R (R Z7701 u52 52) u116 116),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1151 24),Z4484,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u37 Z1970 37),Z6133,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2786,Z7128,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z441 65),Z3708,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),(R Z4910 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2193 u44 44),(R (R Z6385 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2931 121),Z7285,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,Z3876,Z665,Z665⟩,⟨Z1532,(R Z5137 u14 14),Z1532,Z1532⟩,⟨(R (R Z2354 u14 14) u38 38),Z6593,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3142 121),(R Z7543 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z898,Z4220,Z898,Z898⟩,⟨Z1760,(R Z5430 u22 22),Z1760,Z1760⟩,⟨Z2548,Z6992,Z2548,Z2548⟩,⟨(R u128 Z3305 128),(R Z7745 u104 104),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3550,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u24 Z1206 24),Z4552,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6182 u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2806,(R (R Z7159 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z497,Z3752,Z497,Z497⟩,⟨(R u27 Z1401 27),(R Z5071 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2256 108),(R Z6428 u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2948 57),(R Z7330 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z719 u80 80),Z3950,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1549,(R Z5172 u14 14),Z1549,Z1549⟩,⟨Z2386,(R Z6620 u104 104),Z2386,Z2386⟩,⟨(R Z3182 u64 64),(R (R Z7589 u85 85) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z925,Z4292,Z925,Z925⟩,⟨Z1813,(R Z5479 u22 22),Z1813,Z1813⟩,⟨Z2587,(R Z7013 u104 104),Z2587,Z2587⟩,⟨Z3325,Z7782,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z7788,(R u1 Z5 1)⟩,⟨Z931,(R Z4316 u22 22),Z931,Z931⟩,⟨Z1819,(R Z5490 u22 22),Z1819,Z1819⟩,⟨Z2592,(R (R Z7027 u52 52) u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u72 (R u68 Z179 68) 72),Z3568,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),Z4572,(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u57 Z2070 57),(R Z6201 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2815,(R (R Z7168 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨Z506,Z3762,Z506,Z506⟩,⟨(R u91 Z1422 91),(R Z5081 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2261 108),(R Z6438 u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2953 57),Z7357,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4060,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1554 27),(R Z5179 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2398,(R (R Z6659 u52 52) u116 116),Z2398,Z2398⟩,⟨Z3192,(R Z7595 u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,Z7834,(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z4376,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z5602,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),(R Z7055 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),Z3620,(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1330,Z4636,Z1330,Z1330⟩,⟨Z2135,Z6249,Z2135,Z2135⟩,⟨Z2843,(R Z7221 u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1467,(R (R Z5100 u14 14) u22 22),Z1467,Z1467⟩,⟨(R u37 Z2278 37),Z6534,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7388 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z768,(R Z4124 u14 14),Z768,Z768⟩,⟨(R u91 Z1598 91),(R Z5216 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2432,(R Z6893 u104 104),Z2432,Z2432⟩,⟨(R Z3232 u64 64),(R Z7624 u85 85),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3445,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1140,Z4440,Z1140,Z1140⟩,⟨(R u101 Z1937 101),(R (R Z6086 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2755,(R (R Z7099 u85 85) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3670,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u27 Z1369 27),Z4696,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2157 108),(R Z6352 u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7262,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨Z1504,(R Z5118 u14 14),Z1504,Z1504⟩,⟨(R u101 Z2317 101),(R Z6569 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3110 57),Z7525,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4176 u14 14),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5373,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2499 57),(R Z6960 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u128 Z3294 128),(R (R Z7723 u52 52) u116 116),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3509,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u24 Z1158 24),Z4504,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z1995 101),(R Z6140 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2794,(R Z7137 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z459,Z3721,Z459,Z459⟩,⟨(R u91 Z1390 91),(R Z5057 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2200 108),Z6392,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2936 121),Z7315,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z702,Z3883,Z702,Z702⟩,⟨Z1538,(R Z5147 u14 14),Z1538,Z1538⟩,⟨Z2371,(R Z6607 u104 104),Z2371,Z2371⟩,⟨Z3155,(R (R Z7557 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z909 u22 22),Z4248,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1771,(R Z5443 u22 22),Z1771,Z1771⟩,⟨Z2561,Z6998,Z2561,Z2561⟩,⟨(R u128 Z3310 128),Z7757,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3349,Z7794,(R u1 Z10 1)⟩,⟨Z935,(R Z4332 u22 22),Z935,Z935⟩,⟨(R u108 Z1846 108),(R Z5496 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2613,(R (R Z7032 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u72 (R u68 Z186 68) 72),Z3574,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1254,Z4588,Z1254,Z1254⟩,⟨(R u121 Z2093 121),Z6212,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2823,(R Z7180 u104 104),Z2823,Z2823⟩⟩,⟨⟨Z510,Z3776,Z510,Z510⟩,⟨(R u91 Z1426 91),(R (R Z5088 u14 14) u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2265 108),Z6493,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2973 121),(R Z7362 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4076,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1566 27),(R Z5187 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2403,(R (R Z6674 u52 52) u116 116),Z2403,Z2403⟩,⟨(R u128 Z3196 128),(R Z7602 u85 85),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,(R (R Z7843 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),Z4392,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1893 101),Z5847,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2712 37),(R Z7060 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z289 72),Z3637,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1347,Z4652,Z1347,Z1347⟩,⟨(R Z2140 u44 44),Z6258,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2854,Z7238,Z2854,Z2854⟩⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,⟨Z1473,(R Z5104 u14 14),Z1473,Z1473⟩,⟨(R u37 Z2287 37),(R Z6540 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7393 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4136 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 Z1617 24),(R Z5221 u22 22),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2437,Z6911,Z2437,Z2437⟩,⟨(R u128 Z3239 128),(R Z7630 u85 85),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4456,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1941 101),Z6102,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7104 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3692,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1377 27),Z4712,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2161,Z6366,Z2161,Z2161⟩,⟨(R u57 Z2923 57),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z642 u14 14),Z3863,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z5128 u14 14),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2329,Z6578,Z2329,Z2329⟩,⟨(R u57 Z3117 57),(R Z7531 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u1 Z849 1),(R Z4188 u14 14),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1726,(R Z5421 u22 22),Z1726,Z1726⟩,⟨(R u121 Z2523 121),(R Z6965 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u128 Z3298 128),Z7735,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3521,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1194,Z4524,Z1194,Z1194⟩,⟨(R u101 Z1999 101),(R (R Z6155 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2799,Z7142,Z2799,Z2799⟩⟩,⟨⟨(R Z480 u14 14),Z3742,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1394,(R Z5063 u14 14),Z1394,Z1394⟩,⟨Z2222,(R Z6413 u85 85),Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R Z7322 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z706,(R Z3902 u14 14),Z706,Z706⟩,⟨Z1542,(R Z5158 u14 14),Z1542,Z1542⟩,⟨Z2377,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2377,Z2377⟩,⟨Z3168,(R (R Z7562 u52 52) u116 116),Z3168,Z3168⟩⟩,⟨⟨Z914,Z4264,Z914,Z914⟩,⟨Z1782,(R Z5454 u22 22),Z1782,Z1782⟩,⟨(R Z2567 u52 52),Z7004,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨(R u128 Z3314 128),(R (R Z7763 u52 52) u116 116),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R Z7806 u104 104),(R u1 Z17 1)⟩,⟨(R u27 Z954 27),(R Z4348 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1878 37),Z5521,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2632,(R Z7040 u85 85),Z2632,Z2632⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4604,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6220 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2829,Z7205,Z2829,Z2829⟩⟩,⟨⟨(R u27 Z522 27),Z3787,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),(R (R Z5092 u14 14) u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2269 108),Z6498,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2977 121),Z7367,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4092,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1584 91),(R Z5191 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2408,(R (R Z6690 u52 52) u116 116),Z2408,Z2408⟩,⟨(R u128 Z3200 128),(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4408,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1897 101),Z6064,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2720 37),Z7066,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3645,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1354,Z4668,Z1354,Z1354⟩,⟨(R u108 Z2145 108),Z6270,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2858,Z7248,Z2858,Z2858⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3833,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1489,(R Z5109 u14 14),Z1489,Z1489⟩,⟨(R u37 Z2296 37),Z6552,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z7495 u85 85),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4150 u14 14),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u128 Z1645 128),Z5294,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6924 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u128 Z3246 128),Z7695,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3473,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z4472,Z1148,Z1148⟩,⟨(R u37 Z1961 37),(R Z6118 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,Z7122,Z2780,Z2780⟩⟩,⟨⟨Z429,Z3701,Z429,Z429⟩,⟨(R u91 Z1381 91),Z4728,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨(R u57 Z2928 57),(R (R Z7279 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z647,Z3873,Z647,Z647⟩,⟨Z1528,(R Z5134 u14 14),Z1528,Z1528⟩,⟨(R Z2350 u38 38),(R (R Z6587 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3136 121),(R Z7540 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4208,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1737 u38 38),(R Z5427 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2537,(R Z6969 u85 85),Z2537,Z2537⟩,⟨(R u128 Z3302 128),(R Z7742 u104 104),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3539,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4540,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2019,Z6170,Z2019,Z2019⟩,⟨Z2803,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2803,Z2803⟩⟩,⟨⟨Z488,Z3747,Z488,Z488⟩,⟨(R u27 Z1398 27),(R Z5067 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2253 108),(R (R Z6420 u85 85) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2945 121),(R Z7327 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z716,Z3930,Z716,Z716⟩,⟨Z1546,(R Z5164 u14 14),Z1546,Z1546⟩,⟨Z2381,(R Z6617 u104 104),Z2381,Z2381⟩,⟨(R Z3179 u64 64),(R (R (R Z7584 u52 52) u85 85) u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z921,Z4280,Z921,Z921⟩,⟨Z1791,(R Z5472 u22 22),Z1791,Z1791⟩,⟨Z2584,(R Z7010 u104 104),Z2584,Z2584⟩,⟨Z3319,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R Z4360 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1882 37),Z5557,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2644 u116 116),(R Z7045 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3599,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4620,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2122,(R Z6241 u85 85),Z2122,Z2122⟩,⟨Z2837,(R (R Z7211 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z534,Z3811,Z534,Z534⟩,⟨Z1455,(R (R Z5096 u14 14) u22 22),Z1455,Z1455⟩,⟨(R u108 Z2273 108),(R (R Z6518 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,Z4108,Z761,Z761⟩,⟨(R u91 Z1591 91),(R Z5212 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,(R (R Z6694 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3204,(R (R (R Z7619 u52 52) u85 85) u116 116),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1067 u22 22),Z4424,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1902 101),(R Z6072 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2738 101),(R (R Z7091 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3663,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1358,Z4680,Z1358,Z1358⟩,⟨Z2152,(R (R Z6279 u52 52) u116 116),Z2152,Z2152⟩,⟨(R u24 Z2869 24),Z7254,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u68 Z605 68),Z3840,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1498 u85 85),(R Z5114 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2310 101),(R (R Z6556 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3094 108),Z7516,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4162 u14 14),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5320 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z6950,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,⟨Z3263,Z7702,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1152 24),Z4488,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u37 Z1971 37),Z6134,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2788,Z7131,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z443 65),Z3713,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R Z4952 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2194 u44 44),(R (R Z6386 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2932 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z3879,Z666,Z666⟩,⟨Z1534,(R Z5140 u14 14),Z1534,Z1534⟩,⟨(R (R Z2355 u14 14) u38 38),Z6595,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3143 121),(R Z7544 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z904 u22 22),Z4224,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1761,(R Z5431 u22 22),Z1761,Z1761⟩,⟨Z2551,(R Z6993 u104 104),Z2551,Z2551⟩,⟨(R u128 Z3306 128),(R Z7746 u104 104),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3551,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u24 Z1208 24),Z4556,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6189,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2808,(R (R Z7163 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨Z498,Z3754,Z498,Z498⟩,⟨(R u27 Z1402 27),(R Z5072 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2257 108),(R Z6429 u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2949 57),Z7343,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z720 u80 80),Z3954,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1550,(R Z5174 u14 14),Z1550,Z1550⟩,⟨Z2388,(R Z6622 u104 104),Z2388,Z2388⟩,⟨(R Z3184 u64 64),(R Z7591 u85 85),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z926,Z4300,Z926,Z926⟩,⟨Z1814,(R Z5480 u22 22),Z1814,Z1814⟩,⟨(R Z2588 u116 116),(R Z7014 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3326,(R (R Z7783 u52 52) u116 116),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3340,Z7789,(R u1 Z6 1)⟩,⟨Z932,(R Z4320 u22 22),Z932,Z932⟩,⟨(R (R Z1841 u4 4) u52 52),(R Z5491 u22 22),(R (R Z1841 u4 4) u52 52),(R (R Z1841 u4 4) u52 52)⟩,⟨(R Z2593 u116 116),Z7028,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u72 (R u68 Z180 68) 72),Z3569,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z4576,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u57 Z2074 57),(R Z6202 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2816,Z7170,Z2816,Z2816⟩⟩,⟨⟨Z507,Z3763,Z507,Z507⟩,⟨(R u91 Z1423 91),(R Z5084 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),(R Z6440 u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2954 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4064 u22 22),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1560 27),(R Z5180 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2399,(R (R Z6660 u52 52) u116 116),Z2399,Z2399⟩,⟨Z3193,(R (R Z7597 u85 85) u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3410,Z7835,(R u65 Z27 65)⟩,⟨Z985,Z4380,Z985,Z985⟩,⟨(R u101 Z1890 101),Z5634,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2706 37),Z7057,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3632,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1331,Z4640,Z1331,Z1331⟩,⟨Z2136,Z6250,Z2136,Z2136⟩,⟨Z2845,(R Z7222 u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z555 91),Z3818,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1469,(R (R Z5101 u14 14) u22 22),Z1469,Z1469⟩,⟨(R u37 Z2281 37),Z6535,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7389,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z770,(R Z4128 u14 14),Z770,Z770⟩,⟨Z1606,(R Z5217 u22 22),Z1606,Z1606⟩,⟨Z2433,(R (R Z6897 u52 52) u116 116),Z2433,Z2433⟩,⟨(R Z3233 u64 64),(R Z7625 u85 85),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3446,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1141,Z4444,Z1141,Z1141⟩,⟨(R u101 Z1938 101),(R (R Z6087 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2758,(R Z7101 u85 85),Z2758,Z2758⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3689,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1371 27),Z4700,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2158 108),Z6358,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2915 57),Z7263,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z634,Z3860,Z634,Z634⟩,⟨Z1507,(R Z5123 u14 14),Z1507,Z1507⟩,⟨(R u101 Z2320 101),(R Z6570 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),Z7526,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u1 Z836 1),(R Z4180 u14 14),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5418 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2511,(R Z6961 u85 85),Z2511,Z2511⟩,⟨(R u128 Z3295 128),(R (R Z7727 u52 52) u116 116),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3512,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1164,Z4508,Z1164,Z1164⟩,⟨(R u101 Z1996 101),Z6146,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2796,Z7139,Z2796,Z2796⟩⟩,⟨⟨Z462,Z3722,Z462,Z462⟩,⟨(R u91 Z1391 91),(R (R Z5058 u14 14) u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2201 108),(R Z6405 u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2937 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z703,Z3884,Z703,Z703⟩,⟨Z1539,(R Z5150 u14 14),Z1539,Z1539⟩,⟨Z2372,(R Z6608 u104 104),Z2372,Z2372⟩,⟨Z3158,Z7558,Z3158,Z3158⟩⟩,⟨⟨Z910,Z4252,Z910,Z910⟩,⟨Z1773,(R Z5447 u22 22),Z1773,Z1773⟩,⟨(R Z2562 u52 52),Z6999,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨(R u128 Z3311 128),(R (R Z7759 u52 52) u116 116),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7803 u104 104),(R u1 Z11 1)⟩,⟨Z936,(R Z4336 u22 22),Z936,Z936⟩,⟨(R u68 Z1848 68),(R Z5498 u22 22),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2616 u52 52),Z7034,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u68 Z191 68),Z3575,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4592,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),Z6213,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R (R Z7184 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨Z511,Z3780,Z511,Z511⟩,⟨(R u91 Z1427 91),(R (R Z5089 u14 14) u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2266 108),Z6494,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2974 121),Z7364,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4080,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1571 27),(R Z5188 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2404,(R (R Z6675 u52 52) u116 116),Z2404,Z2404⟩,⟨(R u128 Z3197 128),(R Z7603 u85 85),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R (R Z7844 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4396,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1894 101),Z5852,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z7063,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z298,Z3639,Z298,Z298⟩,⟨Z1350,Z4656,Z1350,Z1350⟩,⟨(R Z2141 u44 44),(R Z6261 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2855,Z7239,Z2855,Z2855⟩⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,⟨Z1476,(R Z5106 u14 14),Z1476,Z1476⟩,⟨(R u37 Z2290 37),Z6546,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7490 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4140 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5228,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u16 Z2439 16),(R (R Z6913 u52 52) u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u128 Z3240 128),Z7688,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3469,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4460,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z1958,Z6103,Z1958,Z1958⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7105 u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3694,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1378 91),Z4716,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2162,(R Z6369 u104 104),Z2162,Z2162⟩,⟨(R u57 Z2924 57),(R Z7269 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z643 u14 14),Z3864,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5129 u14 14),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2332,Z6580,Z2332,Z2332⟩,⟨(R u57 Z3118 57),Z7533,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4192,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1733 u38 38),(R Z5422 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2525 121),(R Z6966 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u128 Z3299 128),(R (R Z7737 u52 52) u116 116),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3522,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4528,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2000 101),(R (R Z6156 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2800,Z7143,Z2800,Z2800⟩⟩,⟨⟨(R Z481 u14 14),Z3743,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1395 27),(R Z5064 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2250 108),(R Z6414 u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2942 121),(R Z7323 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z707,(R Z3914 u22 22),Z707,Z707⟩,⟨Z1543,(R Z5159 u14 14),Z1543,Z1543⟩,⟨Z2378,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2378,Z2378⟩,⟨Z3175,(R Z7578 u85 85),Z3175,Z3175⟩⟩,⟨⟨Z916,Z4268,Z916,Z916⟩,⟨Z1786,(R Z5458 u22 22),Z1786,Z1786⟩,⟨Z2573,(R (R Z7005 u52 52) u116 116),Z2573,Z2573⟩,⟨(R u128 Z3315 128),(R (R Z7764 u52 52) u116 116),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u91 Z964 91),(R Z4352 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),Z5532,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2639,Z7042,Z2639,Z2639⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3593,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4608,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2109 121),Z6222,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2830,Z7206,Z2830,Z2830⟩⟩,⟨⟨(R u27 Z528 27),Z3789,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1446,(R (R Z5093 u14 14) u22 22),Z1446,Z1446⟩,⟨(R u108 Z2270 108),Z6509,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2978 121),Z7368,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z738,Z4096,Z738,Z738⟩,⟨(R u91 Z1585 91),(R Z5192 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2414,(R (R Z6691 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3201,(R (R Z7609 u85 85) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨(R Z1063 u22 22),Z4412,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1898 101),Z6065,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),Z7084,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3656,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1355,Z4672,Z1355,Z1355⟩,⟨(R u108 Z2147 108),Z6273,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2859,(R Z7249 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z593 68),Z3835,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1494 u85 85),(R Z5111 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2299,(R (R Z6553 u52 52) u116 116),Z2299,Z2299⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7496 u85 85),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4152 u14 14),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5316 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u108 Z2462 108),Z6926,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u128 Z3247 128),Z7699,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3475,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1149 24),Z4476,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u37 Z1962 37),Z6126,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2781,(R (R Z7124 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3706,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1382 91),Z4732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2181,Z6380,Z2181,Z2181⟩,⟨(R u57 Z2929 57),(R (R Z7283 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z651,Z3874,Z651,Z651⟩,⟨Z1529,(R Z5135 u14 14),Z1529,Z1529⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6588 u52 52) u116 116),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3137 121),(R Z7541 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z883,Z4212,Z883,Z883⟩,⟨Z1752,(R Z5428 u22 22),Z1752,Z1752⟩,⟨Z2541,Z6983,Z2541,Z2541⟩,⟨(R u128 Z3303 128),(R Z7743 u104 104),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),Z4544,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2028,Z6178,Z2028,Z2028⟩,⟨Z2804,(R Z7149 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z491,Z3749,Z491,Z491⟩,⟨(R u27 Z1399 27),(R Z5069 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2254 108),(R Z6425 u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2946,(R (R (R Z7328 u52 52) u85 85) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z717,Z3934,Z717,Z717⟩,⟨Z1547,(R Z5165 u14 14),Z1547,Z1547⟩,⟨Z2382,(R Z6618 u104 104),Z2382,Z2382⟩,⟨(R Z3180 u64 64),(R Z7586 u85 85),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z922,Z4284,Z922,Z922⟩,⟨Z1799,(R Z5477 u22 22),Z1799,Z1799⟩,⟨Z2585,(R Z7011 u104 104),Z2585,Z2585⟩,⟨Z3321,(R Z7773 u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),(R Z4364 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1883 37),Z5558,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2645 u116 116),Z7048,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z247,Z3602,Z247,Z247⟩,⟨Z1307,Z4624,Z1307,Z1307⟩,⟨Z2124,(R Z6242 u85 85),Z2124,Z2124⟩,⟨Z2839,Z7212,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z544 91),Z3813,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1456,(R (R Z5097 u14 14) u22 22),Z1456,Z1456⟩,⟨(R u108 Z2274 108),(R (R Z6520 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2982 121),(R Z7374 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z764,Z4112,Z764,Z764⟩,⟨(R u91 Z1592 91),(R Z5213 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,(R (R Z6696 u52 52) u116 116),Z2429,Z2429⟩,⟨Z3209,(R Z7620 u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1068,Z4428,Z1068,Z1068⟩,⟨(R u101 Z1903 101),Z6080,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2740 101),(R Z7096 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z335 72),Z3665,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1362 27),Z4684,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2154 108),(R (R Z6280 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u24 Z2875 24),Z7255,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3841,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1499 u85 85),(R Z5115 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2311 101),Z6558,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u128 (R u108 Z3097 108) 128),(R (R Z7518 u52 52) u116 116),(R u128 (R u108 Z3097 108) 128),(R u128 (R u108 Z3097 108) 128)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4164 u14 14),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5321 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2488,(R Z6951 u104 104),Z2488,Z2488⟩,⟨(R u128 Z3291 128),Z7703,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1154 24),Z4492,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1972 37),Z6135,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2790,Z7132,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3716,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1387 91),(R Z4960 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2195 u44 44),(R (R Z6387 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,Z3880,Z668,Z668⟩,⟨Z1535,(R Z5141 u14 14),Z1535,Z1535⟩,⟨Z2359,Z6596,Z2359,Z2359⟩,⟨(R u121 Z3144 121),Z7552,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z905 u22 22),Z4228,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1762,(R Z5432 u22 22),Z1762,Z1762⟩,⟨Z2558,Z6995,Z2558,Z2558⟩,⟨(R u128 Z3307 128),Z7754,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3563,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u24 Z1210 24),Z4560,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6194,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2810,Z7164,Z2810,Z2810⟩⟩,⟨⟨Z499,Z3756,Z499,Z499⟩,⟨(R u27 Z1403 27),(R (R Z5073 u14 14) u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2258 108),(R Z6430 u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2950 57),Z7344,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z721 u80 80),Z3966,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1551,(R Z5175 u14 14),Z1551,Z1551⟩,⟨Z2389,(R Z6624 u104 104),Z2389,Z2389⟩,⟨(R u128 Z3186 128),(R Z7592 u85 85),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z927,Z4304,Z927,Z927⟩,⟨Z1815,(R Z5481 u22 22),Z1815,Z1815⟩,⟨(R Z2589 u116 116),Z7022,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3327,Z7784,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43840 ok43840)
