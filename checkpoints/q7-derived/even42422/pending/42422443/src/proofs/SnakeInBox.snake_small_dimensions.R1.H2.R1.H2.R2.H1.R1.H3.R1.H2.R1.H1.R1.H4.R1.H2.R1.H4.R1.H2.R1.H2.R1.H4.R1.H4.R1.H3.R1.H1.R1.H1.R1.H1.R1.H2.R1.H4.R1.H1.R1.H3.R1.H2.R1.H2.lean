import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 1062934181703188506) (lf 57349)) (node (lf 1351717) (lf 131954482970668) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419398) (lf 9371954888128416448552) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13282196222757368004680) (lf 15570108467) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11342520455) (lf 3309873) (lf 15838576720) (lf 11342520455)) (node (lf 7181131821) (lf 1144024269602144328) (lf 7181131821) (lf 7181131821)) (node (lf 5704933395) (lf 1080987068756918336) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324327) (lf 8117306057544056471560) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980840616371656237060) (lf 3457381) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622741) (lf 8486313005409049673752) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057693) (lf 1071955126732570632) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852433461) (lf 990868890010124300) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 878288799225069596) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980123835) (lf 1080987066340999196) (lf 16980123835) (lf 16980123835)) (node (lf 15504023779) (lf 1071955127940530202) (lf 15504023779) (lf 15504023779)) (node (lf 16980599021) (lf 130851414065166) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1335435) (lf 3522823) (lf 8560181053094384680996) (lf 1335435)) (node (lf 125905424130181) (lf 1144021519413788718) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436416009) (lf 9150449846254446313516) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899561) (lf 1071977664975962163) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3522875) (lf 140752253354076) (lf 1155085)) (node (lf 7315234829) (lf 1035951072684589152) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509879316) (lf 9298167929425630068808) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 131407411994799) (lf 129751499767816) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564857) (lf 6346436651858344083484) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 16577036300) (lf 1826911) (lf 1826911)) (node (lf 2040055) (lf 8707863078881247084556) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 1116999920441557020) (lf 1302559) (lf 1302559)) (node (lf 864793395117523100) (lf 8264898036627138740254) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 7852630117) (lf 1112511164757819428) (lf 7852630117) (lf 7852630117)) (node (lf 115457138711704186634616894) (lf 7305604288900155785236) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 303109) (lf 3293455) (lf 8191345250811324891172) (lf 303109)) (node (lf 11342766215) (lf 1008913531397734458) (lf 11342766215) (lf 11342766215)) (node (lf 1695883) (lf 9298276000423524368428) (lf 1695883) (lf 1695883)) (node (lf 893035) (lf 630578719991365640) (lf 893035) (lf 893035))) (node (node (lf 11745222791) (lf 3178833) (lf 9445777921807710224476) (lf 11745222791)) (node (lf 7449468943) (lf 1135033563021803622) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951430) (lf 1135039061720793172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007733) (lf 639588118269378572) (lf 1007733) (lf 1007733))) (node (node (lf 1677893641) (lf 3506553) (lf 1677893641) (lf 1677893641)) (node (lf 3825639465) (lf 1080958479038251036) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 1112497969141694478) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315186360) (lf 84671925010446) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076303) (lf 1116999920575774750) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 8486511167091189219358) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611172) (lf 999907975236206643) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70927023841377) (lf 9445624759837960749076) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9597689991) (lf 3326241) (lf 129755660517446) (lf 9597689991)) (node (lf 7046766601) (lf 131954483134528) (lf 7046766601) (lf 7046766601)) (node (lf 6375989263) (lf 1135039059170656302) (lf 6375989263) (lf 6375989263)) (node (lf 1639370194860933164) (lf 8191020976244990836744) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10134659219) (lf 3539287) (lf 10134659219) (lf 10134659219)) (node (lf 167130062766120) (lf 9150287705672744402968) (lf 167130062766120) (lf 167130062766120)) (node (lf 14967087323) (lf 1144052859924365436) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 84671790792716) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501156891) (lf 878294296514854936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416524441) (lf 9150422815860589019164) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 9933086740) (lf 8657838175) (lf 8657838175)) (node (lf 16846119099) (lf 108861181181966) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509797401) (lf 131954482937896) (lf 6509797401) (lf 6509797401)) (node (lf 140750441922744) (lf 8265006128515753967656) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870068535266394310) (lf 135804450734160) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969537) (lf 8707863083279293595668) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 127553684439066) (lf 286727)) (node (lf 55528357437477) (lf 878300895061114926) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 1080990365681238056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835916005) (lf 15839158380) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10268778629) (lf 3424565) (lf 1044956066809086032) (lf 10268778629)) (node (lf 1342130966965370924) (lf 1035944475614822484) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698586323) (lf 9150611986836148224064) (lf 14698586323) (lf 14698586323)) (node (lf 61029808201775) (lf 108860778528776) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (node (lf 16443154581) (lf 9371846792941266337816) (lf 16443154581) (lf 16443154581)) (node (lf 12839492374438441861148) (lf 666609718650896396) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114357) (lf 1152998479011381260) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237020685) (lf 878300893853155356) (lf 51129237020685) (lf 51129237020685)) (node (lf 12550774941) (lf 8486529180390187106332) (lf 12550774941) (lf 12550774941)) (node (lf 15772442787) (lf 1112497970618089508) (lf 15772442787) (lf 15772442787)) (node (lf 141304224653533) (lf 8707854072781503954958) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597603) (lf 3293449) (lf 990882084149657636) (lf 1597603)) (node (lf 8412526040113757855906) (lf 954870335466537012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15570903238) (lf 8412616112101741101100) (lf 15570903238) (lf 15570903238)) (node (lf 132506789159081) (lf 1153057309057876060) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1206988891270258692) (lf 3195205) (lf 140752387571806) (lf 1206988891270258692)) (node (lf 130303739076749) (lf 1117015865977405536) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963860) (lf 9150611991234194735176) (lf 120960574963860) (lf 120960574963860)) (node (lf 8855513644349823500462) (lf 8560280116893024223240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838659603) (lf 3359091) (lf 5838659603) (lf 5838659603)) (node (lf 1564851) (lf 7822176177757792567324) (lf 1564851) (lf 1564851)) (node (lf 69825364451415) (lf 1112511163147206668) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 5682263785514463297550) (lf 2039929) (lf 2039929))) (node (node (lf 2080563215) (lf 878296495940796446) (lf 2080563215) (lf 2080563215)) (node (lf 1135009372759752860) (lf 8264952079822667284510) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 107598678076773038304280612) (lf 1071955128611618852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358985919) (lf 8781343814799604269076) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 8781650068370359042084) (lf 10000375941)) (node (lf 15503581351) (lf 1116994971498381370) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 8486340039101441851438) (lf 1794187) (lf 1794187)) (node (lf 876643) (lf 6051171642093026263048) (lf 876643) (lf 876643))) (node (node (lf 7600842271574514024582) (lf 3293521) (lf 8781713156148537688168) (lf 7600842271574514024582)) (node (lf 104465350049934) (lf 138554572824700) (lf 104465350049934) (lf 104465350049934)) (node (lf 9076798001593970114710) (lf 9150612004428334268512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007667) (lf 8707502790911056789516) (lf 1007667) (lf 1007667))) (node (node (lf 84122774184073) (lf 3375485) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 7822203199355556839452) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 990890333842407438) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615707) (lf 8707556835206096961550) (lf 8389615707) (lf 8389615707))) (node (node (lf 999886538786652302) (lf 878297596123529256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325103) (lf 9371954882630858309662) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616135) (lf 1112516664597741638) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023611969) (lf 1062930883168305172) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3375401) (lf 8560280150977884684358) (lf 10134610055)) (node (lf 128104447402121) (lf 1135014321366990912) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165199) (lf 9371846808334429126708) (lf 13893165199) (lf 13893165199)) (node (lf 132507057873069) (lf 9445399573259522048008) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7748434236364146507923) (lf 3277149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 8264852997332330070040) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 693629112828510216) (lf 14967070931) (lf 14967070931)) (node (lf 1728691) (lf 9445426597056309575692) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 837753102903230488) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 7822320292945868685340) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 1153057304226037780) (lf 8657838161) (lf 8657838161)) (node (lf 70926889492573) (lf 8781541969884674048014) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1297089471254331416) (lf 878297596391964716) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 6778691657) (lf 8412616109902717845544) (lf 6778691657) (lf 6778691657)) (node (lf 9076870067985174806694) (lf 127555362160720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751857) (lf 90170288537626) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 8707863086577828479002) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 963877534318641198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9298275998224501112872) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 15972884590) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11342651529) (lf 3359031) (lf 1153043558988234832) (lf 11342651529)) (node (lf 368677) (lf 1144030866671910996) (lf 368677) (lf 368677)) (node (lf 14698569875) (lf 8265096218100487585864) (lf 14698569875) (lf 14698569875)) (node (lf 13503516619794991923246) (lf 9445624753240890982408) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 6641539521041959993372) (lf 466967) (lf 466967)) (node (lf 123709890928797) (lf 806234502648332300) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 129751768203276) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537361549) (lf 900827138327379996) (lf 10537361549) (lf 10537361549)) (node (lf 16980123829) (lf 1117024659453181980) (lf 16980123829) (lf 16980123829)) (node (lf 7047258211) (lf 135800692539428) (lf 7047258211) (lf 7047258211)) (node (lf 16980549869) (lf 8707863079980758712334) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1071946878650286116) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 131954483036212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15570903176) (lf 1080980470344876076) (lf 15570903176) (lf 15570903176)) (node (lf 8855486620552901755048) (lf 1062971569863491678) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774704907278172292) (lf 3342661) (lf 130857722298476) (lf 774704907278172292)) (node (lf 385063) (lf 1144037463741677664) (lf 385063) (lf 385063)) (node (lf 1761367) (lf 9371981927318366765128) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 8560289124092278980616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429659287) (lf 3506547) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 1080956280014962716) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 806225706689396750) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 13872496543863466164280) (lf 8117234003248553295886) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375858207) (lf 878304192522305566) (lf 6375858207) (lf 6375858207)) (node (lf 4362592287) (lf 8264979101420431556638) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 13288128563) (lf 130307766132901) (lf 130307766132901)) (node (lf 140204578824415) (lf 90169885884436) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 990900775847329862) (lf 1006706695)) (node (lf 2751782949) (lf 900827140743299136) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 8265042160611307880494) (lf 5436465223) (lf 5436465223)) (node (lf 16846266603) (lf 8707502788712033533960) (lf 16846266603) (lf 16846266603))) (node (node (lf 1163404) (lf 3391829) (lf 1163404) (lf 1163404)) (node (lf 1071961176664227982) (lf 1144050654123114616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255152219) (lf 9372063005305799114848) (lf 8255152219) (lf 8255152219)) (node (lf 2056437) (lf 666609716033650700) (lf 2056437) (lf 2056437))) (node (node (lf 101165338640532) (lf 3539325) (lf 101165338640532) (lf 101165338640532)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161129118) (lf 1062947927880466446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8255266875) (lf 738668409583337486) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140077751713934) (lf 900827139132686376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 6420241649148895789096) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 1153030368271532102) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926620958785) (lf 127553281785876) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 9445732873716808532038) (lf 13356032135)) (node (lf 128105521160329) (lf 963880284506996808) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 9150593969139103825978) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 84671522357256) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801122323) (lf 3211615) (lf 46732801122323) (lf 46732801122323)) (node (lf 1532083) (lf 8264898033328603856920) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 74772159815688) (lf 16846119067) (lf 16846119067)) (node (lf 8121131109) (lf 8117306059743079727116) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618171440365453450) (lf 954870333587488792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325083) (lf 9298059818845317169180) (lf 12819325083) (lf 12819325083)) (node (lf 15101313244) (lf 891811142845382682) (lf 15101313244) (lf 15101313244)) (node (lf 14020102025499227619420) (lf 999877188910710798) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1335331) (lf 900827139401121836) (lf 1335331) (lf 1335331)) (node (lf 178127595274244) (lf 9371846801737359360040) (lf 178127595274244) (lf 178127595274244)) (node (lf 57731273498665) (lf 140749501890640) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224686273) (lf 8781388854094412939290) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 891802891542118436) (lf 1138823)) (node (lf 125905692565667) (lf 131953073414190) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 8264925065921484406828) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 1044956066809086003) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 122060555403356) (lf 7379454317793297612932)) (node (lf 7315234853) (lf 1117010368419266646) (lf 7315234853) (lf 7315234853)) (node (lf 5704933397) (lf 9371909869724328706120) (lf 5704933397) (lf 5704933397)) (node (lf 140203907735783) (lf 1044909887320621064) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822122132367603810436) (lf 3309933) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516119) (lf 8264852999531353325596) (lf 516119) (lf 516119)) (node (lf 1008927827197329564) (lf 135799081926668) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 991351) (lf 8560280119092047478796) (lf 991351) (lf 991351))) (node (node (lf 121506572181645) (lf 1026927927893983260) (lf 121506572181645) (lf 121506572181645)) (node (lf 12148121757) (lf 9372062967922403770396) (lf 12148121757) (lf 12148121757)) (node (lf 64328745951333) (lf 990882084149420068) (lf 64328745951333) (lf 64328745951333)) (node (lf 2089087) (lf 9445777878926756741134) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 127554355527716) (lf 2483134469)) (node (lf 6912598055) (lf 878307492936286266) (lf 6912598055) (lf 6912598055)) (node (lf 181426532859982) (lf 9371954890327439704108) (lf 181426532859982) (lf 181426532859982)) (node (lf 1925227) (lf 1153049059969204328) (lf 1925227) (lf 1925227))) (node (node (lf 1216014783430647814) (lf 3195211) (lf 8707863122861712195676) (lf 1216014783430647814)) (node (lf 3154436111) (lf 1135032463510175844) (lf 3154436111) (lf 3154436111)) (node (lf 12618104422856248573974) (lf 9372062992111659581512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507124990184) (lf 8781695088973470040072) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7895918115861830975622) (lf 3408249) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 6641602571436743295004) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 806234502782550030) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315284712) (lf 8781316789903305113614) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572064459407374) (lf 963877533244899358) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341883) (lf 8265096195010743402526) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 990900775847247923) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9445881518900173848766) (lf 108861583835156) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 1153030364848586822) (lf 2617368583)) (node (lf 7046766629) (lf 1008913531800387648) (lf 7046766629) (lf 7046766629)) (node (lf 6375989319) (lf 1080987067548958766) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 7305577260705321746440) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3408215) (lf 1812111379) (lf 1812111379)) (node (lf 4362461225) (lf 6641530511643681980440) (lf 4362461225) (lf 4362461225)) (node (lf 6376087579) (lf 1117024664285020260) (lf 6376087579) (lf 6376087579)) (node (lf 2023651) (lf 8559955859918876213260) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 8264979100320919928860) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 81369229582356) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980598971) (lf 8560027918612425900046) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362330137) (lf 1008913530189774888) (lf 4362330137) (lf 4362330137)) (node (lf 532537) (lf 6862972514117985091624) (lf 532537) (lf 532537)) (node (lf 131407277777063) (lf 974928) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002337) (lf 8560280123490093989908) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9740205152082650513412) (lf 3326251) (lf 9445795924111591833670) (lf 9740205152082650513412)) (node (lf 1044936279962468488) (lf 131954818703432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184724396580942) (lf 8265042170506912530496) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135039063399415980) (lf 8781343808202534502408) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46732801187861) (lf 3228003) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741530148) (lf 9150359763266782461976) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718605909) (lf 990890333439754248) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566549) (lf 8117459182130410602508) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378253) (lf 131954482806808) (lf 1946378253) (lf 1946378253)) (node (lf 1126004372998078618) (lf 8265105201110486532124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17181712604) (lf 990876586591281178) (lf 17181712604) (lf 17181712604)) (node (lf 141304224768237) (lf 120955809267726) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11208532131) (lf 1008913530458210348) (lf 11208532131) (lf 11208532131)) (node (lf 47833655336967) (lf 8486511172588747358248) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500738633) (lf 14764925020) (lf 66527500738633) (lf 66527500738633)) (node (lf 141303956119745) (lf 9445624763136495632410) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 155653) (lf 9482770506746634698944) (lf 1153006175592775706) (lf 155653)) (node (lf 29139809902627) (lf 1116999921515298860) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736546106405347334) (lf 8486529186987256873000) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282128667113555558440) (lf 15570722920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13490004103) (lf 3326257) (lf 15972810832) (lf 13490004103)) (node (lf 7181131823) (lf 963886881576763476) (lf 7181131823) (lf 7181131823)) (node (lf 6107619411) (lf 9150593972437638709312) (lf 6107619411) (lf 6107619411)) (node (lf 61030076833839) (lf 8191093033839028895752) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516071190675) (lf 3359079) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 9371756720948718764056) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556701) (lf 1153019920025387016) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980582645) (lf 999876089399083020) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946329101) (lf 878294296783290396) (lf 1946329101) (lf 1946329101)) (node (lf 12550840493) (lf 9150593952646429409308) (lf 12550840493) (lf 12550840493)) (node (lf 15369789603) (lf 1112519960179884058) (lf 15369789603) (lf 15369789603)) (node (lf 16980599005) (lf 140747018862606) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1597579) (lf 3178761) (lf 8781541981979301953572) (lf 1597579)) (node (lf 125906229502117) (lf 878304193998700596) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028745) (lf 9298023798844391161900) (lf 7047028745) (lf 7047028745)) (node (lf 128108474212521) (lf 1071977669606621276) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 147336437276676) (lf 3350935) (lf 127558247841886) (lf 147336437276676)) (node (lf 59926403915789) (lf 131956428857440) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 9371954905720602493000) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773452463) (lf 130851011411976) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 1515687) (lf 6420223628153316507676) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 990890333708189708) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089207) (lf 9445732841830971326476) (lf 2089207) (lf 2089207))) (node (node (lf 2080595991) (lf 1135014318951071772) (lf 2080595991) (lf 2080595991)) (node (lf 1135012671697354924) (lf 9150341752166807830558) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 64328745918501) (lf 1112516662316040228) (lf 64328745918501) (lf 64328745918501)) (node (lf 115457101795695841518534718) (lf 84672327663636) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 8781641061171104284708) (lf 9463472261)) (node (lf 15503532199) (lf 1026927929907249210) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 9372062976718496792620) (lf 1794243) (lf 1794243)) (node (lf 7449960547) (lf 76974940848136) (lf 7449960547) (lf 7449960547))) (node (node (lf 13892706439) (lf 3211601) (lf 8707908159957497610334) (lf 13892706439)) (node (lf 7449468943) (lf 1144040762276560998) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951382) (lf 1144046260975550548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958515) (lf 78074720927756) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 3539321) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 9297933718055750565916) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 98415820800014) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056315) (lf 8117261024846317568014) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 1135014319085289502) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 1080987066475216926) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 999907980940656710) (lf 1892455) (lf 1892455)) (node (lf 70927023841345) (lf 9932767252) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 130855172161606) (lf 10134560903)) (node (lf 89464347826474012186542088) (lf 1116998270033264704) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449731087) (lf 8264979113515059462196) (lf 7449731087) (lf 7449731087)) (node (lf 1639378441399517228) (lf 8559955857719852957704) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 167130062749736) (lf 6198817661073102192664) (lf 167130062749736) (lf 167130062749736)) (node (lf 14832853203) (lf 129754385539180) (lf 14832853203) (lf 14832853203)) (node (lf 2056371) (lf 8117261023746805940236) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426366930962) (lf 878296495538143256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622825) (lf 9297996768450533867548) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 16577101844) (lf 70925010313297) (lf 70925010313297)) (node (lf 9372081034554964132026) (lf 8117459183229922230286) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6510092317) (lf 1116999921246863400) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 9150449844055423057960) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 122052099571763) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358904033) (lf 8781695095570539806740) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 129752707727386) (lf 286739)) (node (lf 55528894308389) (lf 878307492130979886) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 9150620980841263448104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 16577822828) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11342520453) (lf 3473717) (lf 1153042459476590672) (lf 11342520453)) (node (lf 1342130966965354530) (lf 131955624009812) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14295916691) (lf 9298276011418640646208) (lf 14295916691) (lf 14295916691)) (node (lf 69826438094895) (lf 8117459179931387346952) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525703317) (lf 3506535) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 8412724187497681911832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492372788973043740) (lf 1112470481216372748) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549861) (lf 120955675049996) (lf 16980549861) (lf 16980549861))) (node (node (lf 86322065875085) (lf 878304192388087836) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980074653) (lf 9150611967044938924060) (lf 16980074653) (lf 16980074653)) (node (lf 8634112179769926238370) (lf 90165322604580) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050861) (lf 8781641049076476379150) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 999889283538616356) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 1008913530995081268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490503816) (lf 8486403088396713525292) (lf 13490503816) (lf 13490503816)) (node (lf 136904835670185) (lf 1044957166320730163) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10537246853) (lf 3227973) (lf 129757942218856) (lf 10537246853)) (node (lf 15906218125) (lf 1135030260728823904) (lf 15906218125) (lf 15906218125)) (node (lf 134154714497172) (lf 9371972920119112007752) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372026984762365821102) (lf 8707854069482969071624) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5838725143) (lf 3391859) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 8264898035527627112476) (lf 1466535) (lf 1466535)) (node (lf 69825364451359) (lf 1044933529236733964) (lf 69825364451359) (lf 69825364451359)) (node (lf 13872528070710259515496) (lf 6051198666989325418510) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6375596055) (lf 783713205909569566) (lf 6375596055) (lf 6375596055)) (node (lf 1135012671294636188) (lf 8412526032412612132894) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 130307766132963) (lf 1153019921904435236) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358887647) (lf 9445426601454356086804) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074117765) (lf 3326231) (lf 9445732855025110859812) (lf 11074117765)) (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 1925259) (lf 1080966176827719726) (lf 1925259) (lf 1925259)) (node (lf 1007723) (lf 639585919246123016) (lf 1007723) (lf 1007723))) (node (node (lf 9597722761) (lf 3342673) (lf 9597722761) (lf 9597722761)) (node (lf 130854635823270) (lf 139654084452478) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794139) (lf 1117024664016584800) (lf 1794139) (lf 1794139)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120705081) (lf 8264925057125391384604) (lf 8120705081) (lf 8120705081)) (node (lf 140202699514015) (lf 990869991333789710) (lf 140202699514015) (lf 140202699514015)) (node (lf 8389615675) (lf 8781343811501069385742) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459926) (lf 878300894658461736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325087) (lf 9150611968144450551838) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365639) (lf 1062958375723958342) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926889590881) (lf 1153002877057892372) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3408169) (lf 8781641079862801956934) (lf 11208351879)) (node (lf 101716168319113) (lf 1144019867797536832) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 9371846811632964010042) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639781) (lf 6051225685288554807304) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1220629) (lf 3293533) (lf 1220629) (lf 1220629)) (node (lf 417827) (lf 8412426949922274918424) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 806234502379896840) (lf 16846151899) (lf 16846151899)) (node (lf 9224480056518695862450) (lf 7305649320498383061004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6862900449933387776138) (lf 878304192119652376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341787) (lf 8265042150715703230492) (lf 4228341787) (lf 4228341787)) (node (lf 12987084341976450695248) (lf 738675004706947098) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68727329366109) (lf 9445624756539425865742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1297089473536049180) (lf 878300894926897196) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 178127595274312) (lf 8486403086197690269736) (lf 178127595274312) (lf 178127595274312)) (node (lf 1908841) (lf 135805256138832) (lf 1908841) (lf 1908841)) (node (lf 141304224751841) (lf 8117306067439661121562) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8781650062872800903194) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1008913530592428078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416071) (lf 9372062974519473537064) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 17181335680) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13490135177) (lf 3408183) (lf 1062977062656868432) (lf 13490135177)) (node (lf 368653) (lf 1008923977362178134) (lf 368653) (lf 368653)) (node (lf 8043744303020015894674) (lf 1080980472223924296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538449985582) (lf 9127460872) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117110136348821) (lf 3178861) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 6862900449926877265948) (lf 516147) (lf 516147)) (node (lf 139103322218653) (lf 891811141905858572) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547829) (lf 130851279847436) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572230797) (lf 954870333855924252) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953428125) (lf 1135039057962696732) (lf 12953428125) (lf 12953428125)) (node (lf 7315693667) (lf 11006271524) (lf 7315693667) (lf 7315693667)) (node (lf 16980549853) (lf 8781650056275731136526) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 1153011673150914596) (lf 2483101701)) (node (lf 1368103) (lf 1116999922052169780) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1080987067414741036) (lf 745551) (lf 745551)) (node (lf 9150634525732254580904) (lf 1071978769118249054) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3162439) (lf 140753327095916) (lf 1171471)) (node (lf 516143) (lf 1035953271707844708) (lf 516143) (lf 516143)) (node (lf 52232641470535) (lf 1117024662405972040) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419363565) (lf 8707863076682223829000) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642899) (lf 3539315) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 9150341751067296202780) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 666610818162524174) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 13872528070710259417144) (lf 8191020979543525720078) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 52228882915351) (lf 878307491057238046) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523358271) (lf 8486340030305348829214) (lf 8523358271) (lf 8523358271)) (node (lf 134705812644005) (lf 13289021510) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106334) (lf 8117306064141126238228) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543577607) (lf 3162395) (lf 999907975236288582) (lf 1543577607)) (node (lf 2751782921) (lf 954870336271843392) (lf 2751782921) (lf 2751782921)) (node (lf 6376005711) (lf 9371846805035894243374) (lf 6376005711) (lf 6376005711)) (node (lf 16040943843) (lf 8781289765007005958152) (lf 16040943843) (lf 16040943843))) (node (node (lf 1163400) (lf 3473749) (lf 1163400) (lf 1163400)) (node (lf 1071961176664227982) (lf 1144050657881211000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869851) (lf 9372081019704308629600) (lf 6241869851) (lf 6241869851)) (node (lf 2007267) (lf 81373255860236) (lf 2007267) (lf 2007267))) (node (node (lf 101165338640520) (lf 3359103) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 8486313007608072929308) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 1153019920428040206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114833147) (lf 90169483231246) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612377) (lf 954870334661230632) (lf 2080612377) (lf 2080612377)) (node (lf 17114325151) (lf 6862963506918730334248) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 1153057307581481030) (lf 131407277777123) (lf 131407277777123)) (node (lf 14167680482238152835136) (lf 129752305074196) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1122313) (lf 3195179) (lf 8707908146763358076998) (lf 1122313)) (node (lf 828755251310133384) (lf 1008916280780783688) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1513262256791076936) (lf 9150620990736868098106) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127590573) (lf 8117261021547782684680) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 7379472332187444281368) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 98415418146824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131093) (lf 8191093036038052151308) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539877081226) (lf 963877532842246168) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16845889723) (lf 9371846795140289593372) (lf 16845889723) (lf 16845889723)) (node (lf 140752589668572) (lf 1112497969947000858) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020102025499227553884) (lf 1044913185855504398) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 303139) (lf 954870334929666092) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8265096200508301541416) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 140754065293392) (lf 66527500755017) (lf 66527500755017)) (node (lf 141304224555201) (lf 108861986488346) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204359) (lf 3358983) (lf 108862657576996) (lf 1204359)) (node (lf 125906229436579) (lf 131954482987054) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 1080959579623637036) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388489) (lf 1044956071842349148) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155211) (lf 3522871) (lf 127558113624156) (lf 1155211)) (node (lf 7315234829) (lf 1135024766928781398) (lf 7315234829) (lf 7315234829)) (node (lf 7852499029) (lf 8486511190180933402696) (lf 7852499029) (lf 7852499029)) (node (lf 132507192058031) (lf 1152996279988125704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957885309074) (lf 3342701) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 319511) (lf 8412426952121298173980) (lf 319511) (lf 319511)) (node (lf 1135030266232520860) (lf 9395658764) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1040503) (lf 8781641047976964751372) (lf 1040503) (lf 1040503))) (node (node (lf 14832345237) (lf 1035935127148740636) (lf 14832345237) (lf 14832345237)) (node (lf 16980025517) (lf 6346436652957855711262) (lf 16980025517) (lf 16980025517)) (node (lf 7315726437) (lf 990890335318802468) (lf 7315726437) (lf 7315726437)) (node (lf 70927023726687) (lf 8781713106670514438158) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 106501) (lf 3211535) (lf 129753378816036) (lf 106501)) (node (lf 6912532487) (lf 900827140340645946) (lf 6912532487) (lf 6912532487)) (node (lf 1695939) (lf 9150620983040286703660) (lf 1695939) (lf 1695939)) (node (lf 7449976939) (lf 1153052358504087662) (lf 7449976939) (lf 7449976939))) (node (node (lf 1216014783430770703) (lf 3244363) (lf 8781650099156684619868) (lf 1216014783430770703)) (node (lf 7449468967) (lf 1144039662764933220) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 9372081006510169096264) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753663541484) (lf 9445777875628221857800) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 6862963500321660567580) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 738668412200583182) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445854497302812360888) (lf 9445399576558056931342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421577519247) (lf 1008913529518686238) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 1080980469405351966) (lf 4228243487) (lf 4228243487)) (node (lf 1062977070778040484) (lf 990900781685899334) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9408965512754617893054) (lf 8117459186528457113620) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3178785) (lf 120959567364166) (lf 4764852231)) (node (lf 57727112224777) (lf 1026927930309902400) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 9150593962542034059310) (lf 7449731143) (lf 7449731143)) (node (lf 68726792478821) (lf 666607517010395144) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5570207763) (lf 3424599) (lf 5570207763) (lf 5570207763)) (node (lf 4362444841) (lf 6862891440528599253016) (lf 4362444841) (lf 4362444841)) (node (lf 6107586587) (lf 1117024664419237990) (lf 6107586587) (lf 6107586587)) (node (lf 2023635) (lf 9445399575458545303564) (lf 2023635) (lf 2023635))) (node (node (lf 32437673615379) (lf 3506559) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526441) (lf 8412553052910864777244) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 98416223453204) (lf 6510338141) (lf 6510338141)) (node (lf 17114816747) (lf 8707601871202370748430) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509813785) (lf 1026927928699289640) (lf 6509813785) (lf 6509813785)) (node (lf 1056833) (lf 7084360464600666636328) (lf 1056833) (lf 1056833)) (node (lf 128108608413863) (lf 2023504) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002305) (lf 8707854076080038838292) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740205152083657170950) (lf 3178801) (lf 14764703824) (lf 9740205152083657170950)) (node (lf 1044936279962452104) (lf 1117002671837872200) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580936) (lf 1080973874617188416) (lf 184724396580936) (lf 184724396580936)) (node (lf 1135037413930598572) (lf 7305649318299359805448) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83417800140907063963435012) (lf 3309923) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741530132) (lf 1080959578281459736) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605853) (lf 990866692798906376) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566517) (lf 8560181039900245147660) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241361947) (lf 1116999920173121560) (lf 6241361947) (lf 6241361947)) (node (lf 12953542837) (lf 9371909845535072895004) (lf 12953542837) (lf 12953542837)) (node (lf 6913040483) (lf 999883785980239898) (lf 6913040483) (lf 6913040483)) (node (lf 141304224768221) (lf 122055320911886) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15235063971) (lf 1026927928967725100) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359175) (lf 1080987067146305576) (lf 56629748359175) (lf 56629748359175)) (node (lf 66527500738601) (lf 16577691740) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303419248833) (lf 10335420442) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 286725) (lf 9482770504547611443392) (lf 120956614574106) (lf 286725)) (node (lf 55528894275619) (lf 1135014320024813612) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044231) (lf 1080989266169593896) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196222757367775272) (lf 15570231400) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 92919001325703) (lf 3375413) (lf 17180917840) (lf 92919001325703)) (node (lf 1342104577880981538) (lf 1008922877850550356) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12470404365078758055954) (lf 9298167925027583557696) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 69826438291535) (lf 8781388844198808289288) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235091) (lf 3408231) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148056213) (lf 8264979098121896673304) (lf 12148056213) (lf 12148056213)) (node (lf 12839492374438441861204) (lf 666609714087493644) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114405) (lf 1044912086343876620) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241361941) (lf 878296495806578716) (lf 6241361941) (lf 6241361941)) (node (lf 12550840477) (lf 9298167905236374257692) (lf 12550840477) (lf 12550840477)) (node (lf 15772475619) (lf 1153019921233346586) (lf 15772475619) (lf 15772475619)) (node (lf 141304224719085) (lf 8191345238716696985614) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3211529) (lf 9445624768634053771300) (lf 1335443)) (node (lf 125906229436549) (lf 878307492533633076) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 9371810775139363586092) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 1071977665580089436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 147337511018500) (lf 3547567) (lf 129757271130206) (lf 147337511018500)) (node (lf 11611185293) (lf 131956429316192) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206549) (lf 8486529204579442917448) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762366017742) (lf 140746616209416) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 6862945485923151052828) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 1112510063635562508) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023655) (lf 8781695091172493295628) (lf 2023655) (lf 2023655))) (node (node (lf 2080595983) (lf 1144021518205829148) (lf 2080595983) (lf 2080595983)) (node (lf 1135012671697354908) (lf 6420241643651337650206) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7315693605) (lf 1112518861339328548) (lf 7315693605) (lf 7315693605)) (node (lf 141304358985967) (lf 8117261028144852451348) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10000343173) (lf 3227925) (lf 9445723847825856102436) (lf 10000343173)) (node (lf 11745419427) (lf 1035935129162006586) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 9372080991117006307372) (lf 1925315) (lf 1925315)) (node (lf 8255299691) (lf 8190984947447971807240) (lf 8255299691) (lf 8255299691))) (node (node (lf 11745353871) (lf 3244369) (lf 8781713150650979549278) (lf 11745353871)) (node (lf 131403384938639) (lf 136355549110392) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 9372062998708729348180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007715) (lf 8190993956846249820172) (lf 1007715) (lf 1007715))) (node (node (lf 3825410057) (lf 3187075) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 9371720694350722990108) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 9529876494) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523849851) (lf 8191048001141289992206) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 1144021518340046878) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 9150593953745941037086) (lf 12953575583) (lf 12953575583)) (node (lf 57731273482311) (lf 1112511167039520838) (lf 57731273482311) (lf 57731273482311)) (node (lf 70927023808609) (lf 990873288056635412) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 140750776959046) (lf 11208302727)) (node (lf 92919941079177) (lf 1116999922857476160) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 9150422829054728552500) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441399468076) (lf 8707529810309797806088) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14161191059) (lf 3178845) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 6641539518842936737816) (lf 1466419) (lf 1466419)) (node (lf 16846135515) (lf 666607515064238088) (lf 16846135515) (lf 16846135515)) (node (lf 1859795) (lf 8191048000041778364428) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501148690) (lf 878297595049787416) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622809) (lf 8265006121918684200988) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 990890334245060628) (lf 6510321745) (lf 6510321745)) (node (lf 2072701) (lf 8191246159524894654478) (lf 2072701) (lf 2072701))) (node (node (lf 6510092313) (lf 1135014319756378152) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 9371810772940340330536) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 122057803939920) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358904001) (lf 8781713109969049321492) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1161947396767268868) (lf 3195139) (lf 130852219371546) (lf 1161947396767268868)) (node (lf 55528894341157) (lf 900827139535339566) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1117024660258488360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 15972810803) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13490004101) (lf 3506485) (lf 1044957166320730192) (lf 13490004101)) (node (lf 1342130966965370914) (lf 1117009268907638868) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698602707) (lf 9372062987713613070400) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538450182222) (lf 8191246156226359771144) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 99516071190661) (lf 3539303) (lf 99516071190661) (lf 99516071190661)) (node (lf 466995) (lf 8486511163792654336024) (lf 466995) (lf 466995)) (node (lf 12839492374438441811996) (lf 806229005090111500) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549845) (lf 122055186694156) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361557) (lf 878307490923020316) (lf 10537361557) (lf 10537361557)) (node (lf 12953493677) (lf 1080990364875931676) (lf 12953493677) (lf 12953493677)) (node (lf 1876069) (lf 98417297195044) (lf 1876069) (lf 1876069)) (node (lf 17249050845) (lf 9445723835731228196878) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1044925280483409956) (lf 1089541)) (node (lf 8412526037914533249156) (lf 1026927929504596020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839325832) (lf 9150485875051465343020) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579048063176) (lf 1044957171353976926) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11610988677) (lf 3260741) (lf 130857453863016) (lf 11610988677)) (node (lf 129753983254668) (lf 1135030264486920288) (lf 129753983254668) (lf 129753983254668)) (node (lf 1098999269653364884) (lf 1080990367828721736) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762097385646) (lf 8781641045777941495816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84023517438318590189256710) (lf 3424627) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466519) (lf 8412471988117571960860) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1153019920293822476) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445950943288) (lf 666610815545278478) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4228112399) (lf 878297595452440606) (lf 4228112399) (lf 4228112399)) (node (lf 4362592315) (lf 8486313008707584557086) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 108863664291910) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358887615) (lf 7305649324896429572116) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 8781713118765142343716) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1135014320964337722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398139018) (lf 9150422825756193669166) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16040960235) (lf 8117206978352254140424) (lf 16040960235) (lf 16040960235))) (node (node (lf 9530605704) (lf 3227987) (lf 9530605704) (lf 9530605704)) (node (lf 130853629116558) (lf 1135043454868357240) (lf 130853629116558) (lf 130853629116558)) (node (lf 6376104027) (lf 1135039062526099552) (lf 6376104027) (lf 6376104027)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828746454143238280) (lf 3416479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 1080959578549895196) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 1112510063769780238) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523833435) (lf 9445426598155821203470) (lf 8523833435) (lf 8523833435))) (node (node (lf 999903581552459918) (lf 878304193193394216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325179) (lf 9150620975343705309214) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1071965574978715718) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 70926889590849) (lf 120956211920916) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 9445723866517553774662) (lf 13355835527)) (node (lf 128105521160357) (lf 1144021520621748288) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972559) (lf 1080980471284400186) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091621) (lf 7305604282303086018568) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (node (lf 417811) (lf 8486213926217247342616) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 891811141637423112) (lf 14967070875) (lf 14967070875)) (node (lf 2007157) (lf 738667310071709708) (lf 2007157) (lf 2007157))) (node (node (lf 8043492070650799079562) (lf 878307490654584856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8254873627) (lf 8412616103305648078876) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490653) (lf 806234503587856410) (lf 141302345490653) (lf 141302345490653)) (node (lf 114852675792889672658419804) (lf 9530114062) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1297089473536049176) (lf 878304193461829676) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 178126521434116) (lf 1080973873006575656) (lf 178126521434116) (lf 178126521434116)) (node (lf 66527500755045) (lf 129754385449040) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224751809) (lf 8191093043734633545754) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 8781695098869074690074) (lf 1335429)) (node (lf 99517145063587) (lf 1026927929101942830) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028807) (lf 9372080988917983051816) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 17181892736) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490266249) (lf 3424567) (lf 1071984262045827152) (lf 13490266249)) (node (lf 892973) (lf 1026938375871692886) (lf 892973) (lf 892973)) (node (lf 1744981) (lf 9298113886230101524552) (lf 1744981) (lf 1744981)) (node (lf 13503584176538181550126) (lf 990866690986868744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136283269) (lf 3195245) (lf 117110136283269) (lf 117110136283269)) (node (lf 417831) (lf 7822131141761518780444) (lf 417831) (lf 417831)) (node (lf 139103053717661) (lf 1112497969007476748) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443416757) (lf 140746884644876) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345243) (lf 963877533110681628) (lf 14832345243) (lf 14832345243)) (node (lf 16980123821) (lf 1144046257217454108) (lf 16980123821) (lf 16980123821)) (node (lf 59930162520101) (lf 12013830180) (lf 59930162520101) (lf 59930162520101)) (node (lf 16980484317) (lf 8707908115977032499214) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 73733) (lf 3293453) (lf 120957285662756) (lf 73733)) (node (lf 3154452519) (lf 1135014320561684532) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 9150593961442522431532) (lf 876623) (lf 876623)) (node (lf 9150666052579047833768) (lf 1153043562411065438) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1215997190170861574) (lf 3227975) (lf 140753461313646) (lf 1215997190170861574)) (node (lf 385039) (lf 131956697751652) (lf 385039) (lf 385039)) (node (lf 12618104422856248672278) (lf 1135039060915486792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419363561) (lf 8781650052977196253192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 9297915703657241051164) (lf 1368215) (lf 1368215)) (node (lf 105785658223678075989245982) (lf 806229005224329230) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141303956283625) (lf 8559955861018387841038) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52228882915343) (lf 900827138461597726) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 9150422816960100646942) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079461) (lf 13288529990) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445881521099734106302) (lf 8191093040436098662420) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764803079) (lf 3195163) (lf 1044943972181082182) (lf 4764803079)) (node (lf 3825541157) (lf 963877535526600768) (lf 3825541157) (lf 3825541157)) (node (lf 7449747535) (lf 8265096203806836424750) (lf 7449747535) (lf 7449747535)) (node (lf 16846282987) (lf 5682263782215928414216) (lf 16846282987) (lf 16846282987))) (node (node (lf 1147016) (lf 3490133) (lf 1147016) (lf 1147016)) (node (lf 3154485289) (lf 1144052856904466556) (lf 3154485289) (lf 3154485289)) (node (lf 6376087635) (lf 1080990369707769956) (lf 6376087635) (lf 6376087635)) (node (lf 2007251) (lf 8117234002149041668108) (lf 2007251) (lf 2007251))) (node (node (lf 101165338624136) (lf 3383707) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416622761) (lf 1080962877084827676) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 806234503185203220) (lf 1843297) (lf 1843297)) (node (lf 16980599019) (lf 8117306060842591354894) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362330141) (lf 963877533915988008) (lf 4362330141) (lf 4362330141)) (node (lf 1581121) (lf 7379472340983537303592) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 655411) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002361) (lf 130851816718356) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 8781695123058330501190) (lf 40134926082057)) (node (lf 1044936279962468516) (lf 1026930679290298440) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1513262256791076936) (lf 1135039059975962682) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1135039063399416036) (lf 8559982879317617229832) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 7822194189957278826520) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 74774777298952) (lf 1810525) (lf 1810525)) (node (lf 8121131061) (lf 891789697402585100) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 1008913529116033048) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 1080980469271134236) (lf 16845856923) (lf 16845856923)) (node (lf 140752589668572) (lf 84667764465690) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020088513050675347548) (lf 1062927584633421838) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319523) (lf 963877534184423468) (lf 319523) (lf 319523)) (node (lf 56630151028807) (lf 1080980470076440616) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 14764703795) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956250849) (lf 8117459189826991996954) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 8117459195324550135844) (lf 1335431)) (node (lf 125905692598437) (lf 1116999921649516590) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 1080962878158569516) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 1044956067815817308) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171595) (lf 3359035) (lf 129757136912476) (lf 1171595)) (node (lf 3020201997) (lf 1144031966183538774) (lf 3020201997) (lf 3020201997)) (node (lf 6241820693) (lf 1080987069293789256) (lf 6241820693) (lf 6241820693)) (node (lf 140203907735759) (lf 120955406614536) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123072213014) (lf 1080950782456741916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135028616763703452) (lf 12013633548) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974951) (lf 9445723834631716569100) (lf 974951) (lf 974951))) (node (node (lf 14832345229) (lf 131954482839580) (lf 14832345229) (lf 14832345229)) (node (lf 16980025501) (lf 6641584558137745408030) (lf 16980025501) (lf 16980025501)) (node (lf 7852597349) (lf 1112510065246175268) (lf 7852597349) (lf 7852597349)) (node (lf 115457138711704186634747998) (lf 9445795893325266255886) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 130852890460196) (lf 2483200005)) (node (lf 11342766243) (lf 954870335869190202) (lf 11342766243) (lf 11342766243)) (node (lf 1794255) (lf 1135039059036438572) (lf 1794255) (lf 1794255)) (node (lf 7315742819) (lf 5460866824533992112136) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593105864873598982) (lf 3293515) (lf 9445732885811436437596) (lf 9961593105864873598982)) (node (lf 4228243471) (lf 131956831969382) (lf 4228243471) (lf 4228243471)) (node (lf 118211661586583) (lf 1080990368634028116) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663541480) (lf 6051171644292049518604) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 7379472334386467536924) (lf 1515577) (lf 1515577)) (node (lf 123710025162911) (lf 1112479277443743758) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284664) (lf 6051225688587089690638) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076311) (lf 1026927928028200990) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 8265105202209998159902) (lf 8523341871) (lf 8523341871)) (node (lf 1099005867797004452) (lf 990900777659367494) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 2105473) (lf 8560181044298291658772) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3211553) (lf 122059079008326) (lf 4764917767)) (node (lf 3825541129) (lf 1035935129564659776) (lf 3825541129) (lf 3825541129)) (node (lf 5302181903) (lf 9298167915131978907694) (lf 5302181903) (lf 5302181903)) (node (lf 68726792429613) (lf 81372987424776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812127763) (lf 3473751) (lf 1812127763) (lf 1812127763)) (node (lf 167128854790184) (lf 8412417942723020161048) (lf 167128854790184) (lf 167128854790184)) (node (lf 8255135771) (lf 1135039062928752742) (lf 8255135771) (lf 8255135771)) (node (lf 2023603) (lf 6051225687487578062860) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845128286226) (lf 3309953) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526425) (lf 8486340029205837201436) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329681) (lf 9932529684) (lf 70925010329681) (lf 70925010329681)) (node (lf 17114816731) (lf 8781388847497343172622) (lf 17114816731) (lf 17114816731))) (node (node (lf 6510092319) (lf 1035935127954047016) (lf 6510092319) (lf 6510092319)) (node (lf 17248559295) (lf 8264979106917989695528) (lf 17248559295) (lf 17248559295)) (node (lf 131407143526599) (lf 120952453726259) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969585) (lf 8781641052375011262484) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740205152083657170948) (lf 3211569) (lf 14898937936) (lf 9740205152083657170948)) (node (lf 3959808045) (lf 1135017070347386952) (lf 3959808045) (lf 3959808045)) (node (lf 5839167571) (lf 9150485886046581620800) (lf 5839167571) (lf 5839167571)) (node (lf 1135039063399366828) (lf 738665111048454152) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 6862999526919656341528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057749) (lf 1044933528968298504) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564565) (lf 9445624755439914237964) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944730714125) (lf 1135014318682636312) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542829) (lf 8412724189696705167388) (lf 12953542829) (lf 12953542829)) (node (lf 7181475939) (lf 1044919782925033498) (lf 7181475939) (lf 7181475939)) (node (lf 17249050875) (lf 127552879132686) (lf 17249050875) (lf 17249050875))) (node (node (lf 15235080355) (lf 1035935128222482476) (lf 15235080355) (lf 15235080355)) (node (lf 56630151012359) (lf 9150593959243499175976) (lf 56630151012359) (lf 56630151012359)) (node (lf 57731139051561) (lf 14898937907) (lf 57731139051561) (lf 57731139051561)) (node (lf 9482770506747171700960) (lf 990876586591518746) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 155655) (lf 9482761497348356702400) (lf 122056126218266) (lf 155655)) (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 9150611973642008690728) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404901) (lf 16577790056) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 110511187370119) (lf 3391797) (lf 999920069864292432) (lf 110511187370119)) (node (lf 1342130966160048162) (lf 1026937276360065108) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150867) (lf 9371954901322555981888) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 891787498379329544) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154597) (lf 9150422813661565763608) (lf 16443154597) (lf 16443154597)) (node (lf 12839366271999406669852) (lf 806225706555179020) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114389) (lf 1062926485121794060) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361933) (lf 878297595318222876) (lf 6241361933) (lf 6241361933)) (node (lf 16980074677) (lf 9371954881531346681884) (lf 16980074677) (lf 16980074677)) (node (lf 15504007331) (lf 891811143516471332) (lf 15504007331) (lf 15504007331)) (node (lf 17249050869) (lf 8560280120191559106574) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597587) (lf 3227913) (lf 11006509092) (lf 1597587)) (node (lf 6641602578041397330052) (lf 900827139937992756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 8265042159511796252716) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 1153042462899437660) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 147337511141389) (lf 3178821) (lf 130856782774366) (lf 147337511141389)) (node (lf 15906218149) (lf 1117015862219309152) (lf 15906218149) (lf 15906218149)) (node (lf 134155184283858) (lf 1080989268317077576) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762366017710) (lf 8191345235418162102280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838675991) (lf 3482023) (lf 5838675991) (lf 5838675991)) (node (lf 2023609) (lf 7379454319987958022172) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 999897532962947084) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023639) (lf 8781713105571002810380) (lf 2023639) (lf 2023639))) (node (node (lf 6375596059) (lf 878294296917508126) (lf 6375596059) (lf 6375596059)) (node (lf 1135012671697289372) (lf 6862999530218191224862) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7852564517) (lf 1071946878650048548) (lf 7852564517) (lf 7852564517)) (node (lf 141304358985951) (lf 8559982885914686996500) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 8707863092075386617892) (lf 11074084997)) (node (lf 15503515811) (lf 131954483085370) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 1080962878292787246) (lf 1925339) (lf 1925339)) (node (lf 909419) (lf 9445363544462503018504) (lf 909419) (lf 909419))) (node (node (lf 13892837519) (lf 3260753) (lf 9445795937305731367006) (lf 13892837519)) (node (lf 131404458745999) (lf 136355549569144) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553853078) (lf 9150621006130030886998) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007699) (lf 8559928838321111941132) (lf 1007699) (lf 1007699))) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 6862972507520915324956) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 990869989521514510) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389615723) (lf 8559982882616152113166) (lf 8389615723) (lf 8389615723))) (node (node (lf 855771350710796430) (lf 878296496611885096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 9298167906335885885470) (lf 17114341567) (lf 17114341567)) (node (lf 57731273482279) (lf 1044943977214443590) (lf 57731273482279) (lf 57731273482279)) (node (lf 70927023808577) (lf 1044916484390387732) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 8191345269503022563398) (lf 13355786375)) (node (lf 128104447402149) (lf 1135012668542779456) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 8412580087702768582708) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091627) (lf 8781316786604770230280) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3195229) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 6862900447727854010392) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 666607519627640840) (lf 14832853147) (lf 14832853147)) (node (lf 1859763) (lf 8559982881516640485388) (lf 1859763) (lf 1859763))) (node (node (lf 102815008792731) (lf 878300893584719896) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 1080969474154692636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838173) (lf 1153019920830693396) (lf 8657838173) (lf 8657838173)) (node (lf 68727732019293) (lf 8707754993589701623822) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1297071879068287000) (lf 1144021519011135528) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1859779) (lf 8265042157312772997160) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 127550328799283) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358772929) (lf 738675006653104154) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 8560280126788628873242) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 954870335063883822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 1135039058768003112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 15973376110) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92919001325701) (lf 3522869) (lf 1071978764487606352) (lf 92919001325701)) (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 9372081002112122585152) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182190) (lf 8560181037701221892104) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117108257235077) (lf 3211625) (lf 117108257235077) (lf 117108257235077)) (node (lf 516153) (lf 1080987066072563736) (lf 516153) (lf 516153)) (node (lf 139103322218709) (lf 1112473779751305228) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 127552744914956) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572230805) (lf 900805696709787676) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953493661) (lf 9150620974244193681436) (lf 12953493661) (lf 12953493661)) (node (lf 59930430972003) (lf 90167940087844) (lf 59930430972003) (lf 59930430972003)) (node (lf 139104664527069) (lf 8560289127390813863950) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3195149) (lf 1062939679261327396) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1035935128759353396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839325832) (lf 9371846803936382615596) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579048063144) (lf 1112516666208354398) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11611119757) (lf 3293509) (lf 140753058660456) (lf 11611119757)) (node (lf 1433647) (lf 1144037459983581280) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 9150620998433449492552) (lf 134155184283796) (lf 134155184283796)) (node (lf 9372022478413690945710) (lf 9445723832432693313544) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 3473779) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 666610813599121422) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 13872528070710259515448) (lf 81373390077966) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6375596047) (lf 878300893987373086) (lf 6375596047) (lf 6375596047)) (node (lf 4362592303) (lf 9150395795362336374814) (lf 4362592303) (lf 4362592303)) (node (lf 134706081112293) (lf 135802974240838) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358756543) (lf 738671708118220820) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3490073) (lf 13288210502) (lf 1105927)) (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1080969475362652206) (lf 1695823) (lf 1695823)) (node (lf 15906726115) (lf 8559928836122088685576) (lf 15906726115) (lf 15906726115))) (node (node (lf 9530605704) (lf 3375445) (lf 9530605704) (lf 9530605704)) (node (lf 130854635823246) (lf 1135043458626453624) (lf 130854635823246) (lf 130854635823246)) (node (lf 6241869907) (lf 9298276029010826690656) (lf 6241869907) (lf 6241869907)) (node (lf 2023669) (lf 7305577262904345001996) (lf 2023669) (lf 2023669))) (node (node (lf 84122707067016) (lf 3441021) (lf 84122707067016) (lf 84122707067016)) (node (lf 8120639529) (lf 9297942725255005323292) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 1044933529370951694) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523833403) (lf 7305649321597894688782) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552427150) (lf 878307491728326696) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819226783) (lf 1135039058096914462) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1112519963132674118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889394241) (lf 122055723565076) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355901063) (lf 3522857) (lf 8781650087062056714310) (lf 13355901063)) (node (lf 128104447385737) (lf 954873085252239432) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714383) (lf 8486511182484352008250) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823917) (lf 693629114774667272) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46730922074131) (lf 3162463) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482931) (lf 6346436649659320827928) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 1112497968739041288) (lf 14698569883) (lf 14698569883)) (node (lf 8389599349) (lf 90169349013516) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539944263818) (lf 900827138058944536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104751532957909018) (lf 1080973872201269276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668572) (lf 891797393312735258) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020102025499227619436) (lf 990869989521752078) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1297089473536032792) (lf 878307491996762156) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 178127595175940) (lf 9150485872852442087464) (lf 178127595175940) (lf 178127595175940)) (node (lf 57731273498697) (lf 130849266335795) (lf 57731273498697) (lf 57731273498697)) (node (lf 141304224686305) (lf 8707601877799440515098) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8781713113267584204826) (lf 1597573)) (node (lf 125905424130211) (lf 1035935128356700206) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899528713) (lf 7379481350381815316524) (lf 4899528713) (lf 4899528713)) (node (lf 136904835915945) (lf 999920075568562268) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110512261243017) (lf 3473719) (lf 1153051255569743952) (lf 110512261243017)) (node (lf 3020201997) (lf 131955758227542) (lf 3020201997) (lf 3020201997)) (node (lf 6241820755) (lf 9371900862525073948744) (lf 6241820755) (lf 6241820755)) (node (lf 140203907735787) (lf 999873890375827464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6641530511650192507012) (lf 3244397) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417815) (lf 7895918118056491204636) (lf 417815) (lf 417815)) (node (lf 1135030266232520916) (lf 98415686582284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9298276040562678857908) (lf 8191345237617185357836) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10537312397) (lf 1008913529384468508) (lf 10537312397) (lf 10537312397)) (node (lf 16980123805) (lf 9298275991627431346204) (lf 16980123805) (lf 16980123805)) (node (lf 6778806309) (lf 11006828580) (lf 6778806309) (lf 6778806309)) (node (lf 9445872513900345131228) (lf 8781695092272004923406) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 122056797306916) (lf 1409392645)) (node (lf 6912548903) (lf 1144021519816441908) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 9298167914032467279916) (lf 876635) (lf 876635)) (node (lf 9150666052578913616040) (lf 1071984262045827123) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1216014782356905990) (lf 3162443) (lf 8560289170271767347292) (lf 1216014782356905990)) (node (lf 909359) (lf 1117018065000661092) (lf 909359) (lf 909359)) (node (lf 12618104419007622332438) (lf 1144046260170244168) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303419347177) (lf 9445732839631948070920) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 6420241642551826022428) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 738668407637180430) (lf 123710025195735) (lf 123710025195735)) (node (lf 141303956185273) (lf 8707529813608332689422) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52228882882575) (lf 954870333990141982) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 9371846796239801221150) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611234) (lf 16577511494) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9445881521099733975230) (lf 8781388850795878055956) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3277083) (lf 1071965570347958342) (lf 1543626759)) (node (lf 2751766537) (lf 1008911878976176192) (lf 2751766537) (lf 2751766537)) (node (lf 5436465167) (lf 1080980470479093806) (lf 5436465167) (lf 5436465167)) (node (lf 1126030764565946594) (lf 6051198663690790535176) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 4362461229) (lf 6198808653873847435288) (lf 4362461229) (lf 4362461229)) (node (lf 8255168603) (lf 9150621013826612281444) (lf 8255168603) (lf 8255168603)) (node (lf 2007219) (lf 8191020978444014092300) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 9150395794262824747036) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 1112479277846396948) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980599003) (lf 8191093037137563779086) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509813789) (lf 1008898684836642856) (lf 6509813789) (lf 6509813789)) (node (lf 532543) (lf 8264916056523206393896) (lf 532543) (lf 532543)) (node (lf 131407277777095) (lf 1466448) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002353) (lf 140747421515796) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9740205143286557491204) (lf 3309867) (lf 9445777909713082318918) (lf 9740205143286557491204)) (node (lf 1044928033423917192) (lf 1035937878545055816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 184723389923400) (lf 9298276008120105762874) (lf 184723389923400) (lf 184723389923400)) (node (lf 1080994218402152620) (lf 8707556831907562078216) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1080958478769815576) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 990866690986631176) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566565) (lf 108861046964236) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378261) (lf 1026927927625547800) (lf 1946378261) (lf 1946378261)) (node (lf 138001528610971) (lf 9298113862040845713436) (lf 138001528610971) (lf 138001528610971)) (node (lf 17181712606) (lf 98416626106394) (lf 17181712606) (lf 17181712606)) (node (lf 14020102025498824900700) (lf 1152999578523009038) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 811043) (lf 1008900883859898412) (lf 811043) (lf 811043)) (node (lf 56630687899719) (lf 9298113868637915480104) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 14765416540) (lf 57731273269289) (lf 57731273269289)) (node (lf 141303956250817) (lf 8781541976481743814682) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1597575) (lf 3424519) (lf 8191246171619522560036) (lf 1597575)) (node (lf 125906229469349) (lf 1135014320159031342) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 7379562415175108132908) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 1112516666074136668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269899) (lf 3440955) (lf 130856648556636) (lf 1269899)) (node (lf 7315234853) (lf 1026943873429831776) (lf 7315234853) (lf 7315234853)) (node (lf 7852433429) (lf 9150593976835685220424) (lf 7852433429) (lf 7852433429)) (node (lf 140203907735727) (lf 127552476479496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957683957892) (lf 3211631) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515699) (lf 9371657643955939688476) (lf 1515699) (lf 1515699)) (node (lf 1135030266232471708) (lf 9396215820) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974935) (lf 8560289126291302236172) (lf 974935) (lf 974935))) (node (node (lf 990878240020267148) (lf 1116978478823964700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16979959965) (lf 6862945487022662680606) (lf 16979959965) (lf 16979959965)) (node (lf 7047258149) (lf 999897534573559844) (lf 7047258149) (lf 7047258149)) (node (lf 115457138711704186634747966) (lf 6051225691885624573972) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 172037) (lf 3260687) (lf 140748495257636) (lf 172037)) (node (lf 11745435815) (lf 963877535123947578) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 1144046258291195948) (lf 1925327) (lf 1925327)) (node (lf 8255283307) (lf 5682227753418909384712) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671480967) (lf 3342667) (lf 8707908158857985982556) (lf 10671480967)) (node (lf 7449600047) (lf 1117019164512288870) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 1117024663211278420) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663525096) (lf 7305550241306580729868) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1677910025) (lf 3473785) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 7822194192156302082076) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862863) (lf 891811142040076302) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521933496) (lf 693632413309550606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014032031887) (lf 131954482855966) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 8412724190796216795166) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820260004) (lf 1112510067527876678) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023841401) (lf 8781541973183208931348) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 79187223900077411688054791) (lf 3277089) (lf 127556637229126) (lf 79187223900077411688054791)) (node (lf 7046897705) (lf 131954281373760) (lf 7046897705) (lf 7046897705)) (node (lf 7449862223) (lf 9371954891426951331886) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399517284) (lf 8117233999950018412552) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5570256915) (lf 3490135) (lf 5570256915) (lf 5570256915)) (node (lf 167130062766124) (lf 1080949682676662296) (lf 167130062766124) (lf 167130062766124)) (node (lf 104576584825608357357961242) (lf 1135043461646352504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056419) (lf 693631313797922828) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033204142098) (lf 878287699444989976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711688377) (lf 1080966175619760156) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 12013699092) (lf 6510338129) (lf 6510338129)) (node (lf 17114816699) (lf 9445471634152094990350) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362313753) (lf 131952670761000) (lf 4362313753) (lf 4362313753)) (node (lf 17248559289) (lf 8486340035802906968104) (lf 17248559289) (lf 17248559289)) (node (lf 131407143297191) (lf 120958292295760) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969569) (lf 9445723839029763080212) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10268778631) (lf 3244337) (lf 15570108496) (lf 10268778631)) (node (lf 7181033517) (lf 1144024265844047944) (lf 7181033517) (lf 7181033517)) (node (lf 6107603027) (lf 9371846814931498893376) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 3391845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622757) (lf 7896017195049270280216) (lf 12416622757) (lf 12416622757)) (node (lf 53332555767837) (lf 1112516660436992008) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852564533) (lf 9395896332) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069845) (lf 1144021517937393688) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953542813) (lf 8486511165991677591580) (lf 12953542813) (lf 12953542813)) (node (lf 13060772241828668530722) (lf 1071941381091909658) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 139105067180253) (lf 129751902421006) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1017911383462019235) (lf 131952939196460) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027736550504854519879) (lf 9298167911833444024360) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66527500509225) (lf 16577708126) (lf 66527500509225) (lf 66527500509225)) (node (lf 9482770506747171700928) (lf 1044919782925271066) (lf 9482770506747171700928) (lf 9482770506747171700928)))))))
set_option maxRecDepth 524288 in
private def p33534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482640192090d5501f615782de80f701f4000807aa33344d42cd9198a44b04bc86e522381fe211649a8844a44303640b1485390a6487e4a288a691b724f446d485b83ce214c4a2885a90c3228c430521d8ca611328cac7272329194e32a86530dd547f604e91fca4370abc1445219834207aa829d06f20ae117c829506f88aa114c8375217856e0b7a90ac0270899484e3d586aaa4230f9c375520fa272244a906c14b0675482e219919ca4130abc1ea82de906f228c41b52078d6a1e94355485f9242217a902c87d05bd480e438894510f5239e4a388e6a40301cc06a51ff8e4e13128fec0c923f7018406a51f789c21eac8fb51f989c247de2b68550a3eb027c0718bdaa3e70f6c16f51f181c613b40b651ef91022322875c43521d547b639387230a9947ae19586e70bc547a61358098a3cf04641c7811c90af248442b51e58aca427a8f1c5651e1547863be87870dd5477e16486aea3bb096489e50eba1d602928edc2f505e600aa875d0eb0cc5476612b820ea3af159484c51d58eca198a8e9c8070d3e2002440c8f31101474646588ed08ea10cc28351478076451a8e7c41320c947361f190e10676102c206823d08821194015848f0985472e138814b0131472601b81830145471e11b90caa2cb159423d491991e62462566c69d0d2e1132553c1330985298e39183cd22c91ede39187b6839b298c0e68acd154d22fe45f8438a38b22a446151c3906e228c465473d8e421cf2315c7210c55209e49a88268e831c841af86250e8147061828276a37f1c843a0517f859209243524953a2fe254a8dec83b2377251c48a510d8e4244328dcc10b033d46de1b2910ca36b189c8d151b3878e1f941f051b1821605428bec3c322f90dbe174815906dd46be0bd91ad85d20dba8d5c09f013a46a61928321038d469e4aa8952a34b026c04e80d094c7073453151a38e420d8c39d51a189b206d40af519f86620f828cec0d902bd466e41d88a9928e22a28ccd14d07dd465e0af9193a1e220b28a3d193014518ae3159146a32b121c262519387da464641b88a31161463e45a89351079222649e8888a31b03dc17d489d92aa22728c5c23f05920c8413a46138c26462612185e4958b0f0c56251878b561baa8c2ca6705f54586390836322c145e639086210e7543fe390916095a30f141f04ac5847e0b22555c719068a2aaa169c3d10d3e08fc1694aa387a21aa252fcaa3158a1f4452f488f911e2b4246bc7190de64394398917f11ad29ae18e90ff10d1223e8bc8a6a9033206444742fb85ce0bea8c1c09b019923464a688d0a2f745ec0a3518182ee06147714891863a1cc4448917f92aa24da436c92710d945f61f0832305912abe178875f06f129ae53587d1155d24ee49e893aa2f7205c4a051798f8a1f1c52b51778c361afa8bac69f059945ce4368927127d45c61a7871905ce1bd41038aab8e620be4533c887127107360e68aab0f9a295a0e6c7cb0fa2299a0e4c1c90662073242ec1e9105e251c42e516fa01e05e478c516d91ba24264938908a2d71c84382916706461cea494c7210e120d6439d481d903a24a43665169a2aa21328b3c5810bc9221e4a68886a2cb1d7c3db5163903a224418e490392aa240a2f3c2490d36179a8b0c7030e75457e389830aa2bb104c676484f844e16fa40bc817109d456e17887230ebe1baa185c2ef06152b363e78acca2b3240c4aa8868a2af0a6c3208662a2ab255446b42cf8ea61ed2166c2cd065e0b3a8a9cbe501f945460fc824c97cb22b4423c921108d2f8e24384aa97b7139c0b6473f86960d145ed45c18e421c1439f45bb8e4a091c2c385e282ab16ec36985c0829f0554192814e97c32f945f087c517c5453e38885b692230d8413c4813902624428a6c917115724d445544b98e3e12e28a5c35f0e81102e1f1840aa2931c848a3c3630e812b465688aa70f92298a257c7270d2e113424685430eba130c19887b6895312a436a84ae84f71b4437084a684ef09dc191827a8e7f0d8c39f5145822212aa8a1c3650e81450612485810bc544fe3828738a27b00e414e80a505ba44ee417894710f9107620e9110a273251443851378b3600d41f751358b361982899c83322632484474512f8b4a0fba896c5a500820fba895c247048a1aa243bc81310ed44a6326844ca24f0fbc408c81111554496457886791e6219a891c4e90dd544863c786eaa23f193433b511d817243b41434873928e21ca88dc05b22330b0405c5117817243b68768872a22b13b422650e9807243a405251138082095c20b911180aa01e2405c82d101621c4887c647056e0a1a886c7030e79442e02082590b3e0842884c35d07c1441e25a86cd11b244164a6892a9023204441880a49167251445951038c821982880c31d110a43fe4aa8890a1fb105c83250fb90e2251441650f980b602e287bc83b0171438e1e9875321c543d605c8435050d43ce4168839928a20e2878c94510a543be42a90ed928e20ea875c91911e620d2874c2111062219649a8864a1cf13f437c8770a1cb11f425a50e38e4615043ec87b6a1c31c94121833aa1bf11bc06450dd86ba054a86dc7230d46436612485e8a1af336c2f88c0ca1ab17bc6594c67868a0d2c63350d38486178a868c33f219f0b9c10682f8a19b04c42614cc78e3a1c7c66350cb8af6173a395c7190e55) (ReplayFast.packedGroup 6 0x4b5e320829b051643ec0534145828a226c47052d5a1da02ea95fc3e3257d4b4e038833aa59f118496752d181b203f2967c1af016d4b3602d845d034a05e4879c0b721e6028a3c7c78f094a1472965c64d222b027c88a52c984b61072963c35702a54b1695980a2a587050403b494788ce251a1b6c2b503e643d21b5c36b06da4412960c2a9009602c295fc64d24994af68c891c6a5770a7405252a18e124a8295cc461036a02ea95bc1170e2a046295ac03b053a167c89352b3a3220fba958c83b105e0292957c6510c9e1baa956c1a117b5481e32381f3240d4486226851b0ca24482955d23f0dd6194422652a98c8e224a953c647112d4a962c683eea547225c47850d58c9a119c35890d4a5430d6439e529f804a08aa090c403231e43e208dc1210026046a335c66b08994a7627786eaa537241447785a8a43f19d43bfc78f0efe48fc90f86eaa533062424e9146a52f20b494ac83925054a4e24e80fca5231054944528f8f0a1baa946c7890ce9251641a882d10ee20e44a2528b801202e2405c03903e6202c05452898b3e0fba943c49d07d91eee1e6875f0f75461e2d79186a50b16a447d88b6a5070ad487c5281887e19da93fc909109549f687d8286a4f7219441880a8a4f319343588676a4ef09842118079249e0fb293ac4d302c549ce2668506a4e312fc09c526f906e028a936c59f08460fba935c4110815214e4299266a4d31eac2a6526781b205fc0af483f90ae20fc05b52658e2216fa429c853238d498e0f98286a22b11ac88a526180ce00aa92fc7690cc543de15a90f724bb190444b525b8c8207cc40a88bea4b3493c1f75257856a445c4ae5253a4a60a1a92ac8e50a0d494e43c88bea4a31e84922c8a312b1490e47c8904a40f0b0c14351f7914246b28f5c1f90055472e0c48037015106de0db889aa38f12741f8519792461a428a2c5c908054396071816ca1ab175c35450cb80a202da837c4670811414e234806d01912aae049840892bb190415a828892ab0b0487c494d800e02da4a5c63b05821a4a4a3c5d70815251605c8009050d12be34e84ae927b00ec8934935806e465a499c451248924c62289242925f1bd4555492d8caa481a495c0452395249e38e91c6923b1c548a249018e3a432a2e8c71d0ba1173638e85cc8b9f1c742e744b58e3e12d247fc71f21c91cbe38c872e8e671c64399472d8e321cb2398c7190e6112de38f84b68f431c6c3d0479d8e361e723d1c71b0f451e7e38d879e91ef17b486a42f985ce0be217ec2e705f922e6829845120dd229623591f6901b229440648a1914a2282437c8a510dd21464528850914724f445c4821927a208240fc93d103d04b6451812c902b228c40a4879914621e2424c8a31091210e4518842912f251c44b400d928e0032431c94710c5137e47b84de91bf23dc46f48d591ee235247dc927120123e64a6892a91e725344a548ef929a23fa02fc95500bd15fe479857e91c723cc4ae4899926a2262242c9350909203e49a880e916b24d445a4893928a224a404c945101123364a2891c917b251447746cd92661b3245dc9310d9922e649686cc916f24bc366457f91f615fa44cc8f90afd137e47184de890b23342424439917610e244bc8b90871225645e8438912722dc21c431d91320c72425c8970639208644a831c9037224c18e412d909604b202fc81b00bd207e40f805e901b208402f400d901a003240ac8150019203e407800c9013202400651b78846166c01a9248a1f3117487c51898e4246da3a0c7f70e8145e639291888c271c943094aa7891e2a9a167c723059d0d8e1b191788bcf1c942f3516b8c1245aa8b3c72522cd2f6e04f8bda8e7f0d3c39f51438e42450a89fc721227d452e390914aa2831c948a0416f813e05ba0b5c09f02d505c604f817082e7027c0b95137884644da207c3e3081d101e1f18406a1bf027486f40c9813a03223d9c7230f650de617883788f771c8c3dd47b58e461ed20b6c09f02d9124e1f284928163026c058473b8e421cea39cc7210e711ee639187b881d30bd407445e58e4a179286cc72521b117a639285e88bc31c942f050d18dfe4342869c72521a5178e39285e2881b0f8c206440987c610222c5c3e70b1507fe17981fea19b1c9c86644c18e4e1302264c7270991130e39384c2898f1c9c26346dd8dba47aa2e0c6210b81331e38c8cc6a32f05f406c91970151493e4548824a49b119c226523f89ca48fa491c8f31245080e3cd869281f7080c07d406580760a8c2d2912680c7018c032833aa49718ec349524987de45343305247882600ec92384769057228c4155247918620bc0515245883211da921c41b08ed441618e86cd220a224a118c26d067508a61188015045149060dd833aa47f138c3755053a0a6116422d908e91370c74452889a90ab251c42a523d804a047291dc04704de08c291cc26100f520be4a3882ea43f0f9422651f1813e47c2490ca5914da1f1453248e991d22484456513b8eba1eda60ad13b05c530466088bff0f8a3052438d21f10e148de4e389ef05b227a291ac5670a11194e375865307ce1132262c72707ca1312483c93d120d220e4518882a467098420e492b92561b32918c0490316038c08f522f803a08aa74dc0cb1d3548b601d859b224d48ae00f844ca453141c913c8e71185245648a89471185)) (q (ReplayFast.packedGroup 6 0x51be02a8402a8db0a84052546b886a0a8c33050eb854243aaa34c8e90a0949be2d8867ca283181c8a048ed8a1249bc476546784ae01eaa32c78b0cf94d96270856d26c94f7e9ef80a6a8c704ac47f54618e8a1e72a2fc3450e5d4b4e03792d2a8bb02441b0814ca8b7250c39854598126053a9bad37500ed515e02a841700ed51560128015023948f6026923d045d45ce8b98730a8a7024c0a954518bf21cc2a27c47d094151369c382fca887510c840524d87c64932a25c5fb04a62242a24c1792771511e9b3807aa88b01b42348408a88710847505441826247fa90ad21502e150fe2108474a5b3003c96c543d94ce0bf2a1dc04d023a50e6012822ca86f0eb499a543588ba4f42a19c19b023550c6379872ea85f143c3868796a85b15041e987b89eb350b47ac859b1eb550b62cf85a51f2950ae0688579021f06740584105821e0414015540d81b200dca068162a853175c35482c900da130c2075427a0c2104c8405425882e10848274deb9bd6104c6e454078222501aa11c421006a01daa10c03b0149507e22b80b8a83b1e3428f541b82ea147a42bc857118d50662cd841f07dd505e3599398a82b096412b8e62a82716ac91f52c580764b12a08c1330055503e2ee840ea81b215c41980a8a817111c21e94098e4a1c8c35754078e2a0c2a654c74519521dc44798956a80b206436654038a4623faa00c457017502f602d845d01794ffe22b8476a7fb471423b53fb807e0fb29f5c477007e4ef29f4d3eb27d14fe622386b30ce94c7e37a931ea7ef1bec17d8777103225425c6c5f517194fd601d881107d94fce2288476a7e31c9439186a4a7df014403c52b9809a045a93bc03524ed468695c90ef23414fb63059166a7d74fac60685fd19b14fae2ff85f918094fa65f68ca70bf632ca9f3c63b08aa224a9f2c2a10cc54f8e0d0854ea7c306249e193dfa266141a9eed3c908264f6e46188a9250d4f662668453112d4f5e418882f1156230c1f68475092a155428f53d580b6100a9e9c03b26ed1436898850ca7a3016c200526789a6499a9e7c3ed279b23a428353cba38611e29e4c41326d10c060a58301022d4f1e1498284a78b190414553c3806e062405153c18cb614229dfc05508014ef68e283eca77706049dcc03b014522de43688b6a76f08dc2f88262a76b089c115861912514ece378872aa763104c20b8e928eaf13b40b742458056476c122833a8eab1d543ab844ca75f03140e753ad877a1e7a9d5c5ed12014ea6007801d045d06ae0d5813d03d14e9e15b8288a74b109c0338946a747104c23a53a18dea1cc29cfc74f235932be37c85030ee132a63a2879e86931be41a4918c859f1f5c1e8869f059d329636886d50a76130c19887b697df1a643dc4beb8d9e1b6c2554be9994a2fbc5f585ed17d1329665485fb0bea3292654ccaf0be232a29cec435118a11da9cdc45708ee4dbc05c53998c9a19e29cbc7530f6d47c60da84d923e202da9cac4e108d611329c9c45508ed4e469b790f8a71f155c239538da6c224c29c5c493255d4e260fa8239050d4e1e436888aa70b4c448725383888e19da9c0c4470a314dfe024819901614b0e01892c2a6fb13b49bdc18b21c94de69bc91c326d14de60179377830e028a9bad36708e949a62359268a6e71c843175371901e20c29b7c84311954db644988c0a4b70364269925aa6d7069405b53698aca11d29b3c82b1195107620e8402a6cb1e2428b421183e608429b1c4ef09254d8645a88c4a6bf489c286535d88da153a9adc6611232232423b5359a38602929abc4d3112d10762f8841ca6ab0b7405d9353907221ea8f4c14b23d14d462b6851aa69f0ad441c913922324d360049328a43b0f8c90e512f8bb60cea438c04110e244ba9a5c873221d4496020859f221644941f7534986ae05429a3c4ed039d4d1643b88410169495e14a845d24ad4be643992f9005547c642188bea32f07048f84895a32e22529a1c3ef268322bc4588867105608440048078a5cb0abc972533f8eca19ea99bc29f0c764cdc984533da24a0842980c29526014a9e22d92a6a67720ac03c53398b021baa577c25715dd4c8e42a88732646057a99bc91911294cd644d8942a66701042d283f0a663016c22e80b6a65f1eac352532d8a6212c4204521d88ce4872995c2c101754ca63208295050d4c9e15a93258c820a1a991c00b050d44662319118a643127494388e924e54c7e1a2872ca63b0cd4165531b915a22c4423882b26334c6407e5313807e015420b9312a633001c03b531781b24b7a98ac75f079a1ed2989d2c3249f493c9435311879605c2943c03f250d4c3e479876ea61b481c87690f8a617091c2c381fea613169498153078996224a982c135098d4c0e31d8660a39320bc8e4525589a64b7c2ad90f124a94c063209134a5ff117c44952b3a56602a297ec84911d94bee1f48a5aa5f307c488752f7858a0b1c19d52f589464aba979c009221d4bc60e192ef838a0cea976c48f23fd49ce2ad9272a5d7038c0b852e988da1132973c4e10a2d4b960d080c8a5c7086c01552e1a35a228645086cca5bf069c26c815e81f703ec404406b8c8e0a1a034c06900d60cea8a2c45b228949060df9240a5bb128446a88ba91a711f42bd84a10b5223ec46952db88fa12d425088d111b120fe26981a5107e057a96cc01d0459) (ReplayFast.packedGroup 6 0x56560718172887f10fc33d51c9a39211eaac9c6d10dbe16f2ac8c727026a0ceaac7c3a302ce0eaaac6c78b272d4dce3929372ab17362c14b9578ab13167cab24d79830e05e46bc420388be080aac3c03b082655b49f955859b3216c470c558387de4e3e8e2938eab0304bc0a8557f860a08a299ec041267947c623091f0907f05ec41f4853807e214aa96c6f72a594b5616192d4a79311449e4540d82fa503292bc05b24ad49560bd925490170a4c40551d980664762a99c3452a6555f637b90ceaa1b44fca8654518de251428dbc295236d0c060228300a75f0f3c9d7529180824a42936c03324d949c6037927092bb0a544ae51c7807e471a497c2e7125d5276022949caa3b0d14a8e549f808e527aa89c3b32a254f5622e93d4a9f70ee4a7d548f8be2523aa07c467281d4e861a293a0a73f0ee49cf49278be2249aabdc46d038a0f4406451898fd64622a03c357280d46560989194954f1c9c55343638e0a0d8a9ffc3ef238a4ffaabcc2e905d6191c14555778b3e38de01d8e36aaeb107cab9d56d08ed55c62089392aadf027c273924ca1f7029487d828aaadb47141f7556b87964ee609781cea44700ec17682e724464ee29e3c03b278e43eca43556987860b42ab3c35307c14aee3ca95529c6f4aec14e883510ce38daab2c41f07de558e8e29392aac3107c9c9555f89f2197a9ddc4cd0a6138ae18486ea9b831c4c2db49479b82251c715519383024eec8c9937185da0ba493a50d385da0bac01d937127712a8e55186a48b03160430690d2831300ec17682e7278612740c454a5809a529295ec03b257a4f0aaaec56308f138de17582e70072084a6d3c58d05d60b9c01d841f042638dc2d88da6a78f0ba417582b5278d06260c49223a44620c2028c45705da0bac0288421006a11dc40a88caa3eb063c8fa51d985d60b9c8ec555b85d60b9c01c820eaab30154a115557a7b64da2aaac451083651ba984c29f2611554e27381950a3955468e28472a6430614990518f8c9a1aa288dc05b08ba463c88d554f86ca1cf2aa6c8c308e5552e0bb920a90af54e442b9316aa931194226534d882644b243ac8c11072230c43982b5269a526a432c86510e9551e081802aa71f114c9c7553988a654e2aa2c4cd0a11550e40e89490ee148461f29210a62f05dc98b53198a1218e499f51d1855219ea424c565084200d424e8141030a47444158849263155060c59196a5a305dc96847398e0e1ce2a9fc2b704220b74432887eaa7b133422c8892aa7715043db532d88c24cb299ed33d07dd0db612b829100a200cc1b68078aa73157c23a553788ae4da2a9ac04901610db64118839104a21cc1b650f5856a43d299dd33b11611ab624384c08d4f1ab421f86a6aa675474533931ea3d70f8c03891eaaa631d2c3b8552f8dfe0beaa93c6f72a4d54b632e876eaa571bc42fd9529869e1cb2a93c65d0e961dbaa92c351286111062258441013a45fe8bf82ccaa4724ec39755218df60beaa8fc6272291547637a82f8aa371fb41af910caa33144c2bc545f8dea517aa8bc74b235954561e887b8aa271f0ca88c7450f41543e1e48378aa1b008400892a1229208b2a85c09b01a1496e01e925aaa130a6477749ab910e0be20dac1b51355541e89c90f105120a1421b800b02c554164798938a5ab118c96a92068173118c05c55038d6219d2a80c297053640eaa7fd47b2326536a8e4d1c9118553f6182819ea9f71d3c3d054f9835e401aa7bc3550e26087c18554f1907243c4004800b034a53c40af54f580ae016441054f3834a02eaa78c433016d53be0bc8187200953b60bc81831f4553ae48a8662a9d3469c43454e7834a069c7bd54e58f2a19e2a71c3e307ca5102a70c7d52219537e0c981c8a31f463c8a254dda7a22302a6dc187014d536602382ff04d6089a9c8d3911265535e16e834705bd53560ce94bea9a7064c05854d183e6443aa67c03925751e4e3c986eaa99b01b4205450b85f61c0437d850aa9970374092815ea993146c28c844d0f261e0c2519210a98f177c19d54c5856a4d4ea4d935305b952fe02594bea987159423c54c1888a1abaa5fc2a501614e9e32393a6a94f015420d94a6a97b0cd413954a7a94e24c2a33c14128cd47a602391e8a97707fc01554b58d2252bc14340b9a96a02e2913d2270a1152e6222802aa6db4db423954b780ae06a405b4c7d8f9231f2917c00f245d52d642089230d2552ce00e85bb08154b2601992c8a9631a44a57c879124952b6033840aa95716042f054a988ae014423b94a7a6ce01e2a52c305044d528e0368946a94306348cb549f84ca07e4113549d81c2052408e549b856a02e2302c5b50b5a1baa300c72912521814300824f293316341145497a7964f0aa4ac5572927114c23c549185d20edc44d548f846e52362bd85d0a91711bc03685dd0815107601a88c31182231445488b3104e10741f7548988aa11e290ac09f09e20dd490a53d188ba4f428dbc641236d521e14980a4a90b18ec3229284a90725643d05481883e4ff4a0c547f8b620aa493c547d845608a40fd83070dd551ee269817b02bd51e614a864108f251de48a8660a8eb00d421083eca8e700ec1f653e38af6166c31f924312014cb626688bd1072156c96781af009e4cb29e8c8b31072016c9e880b709624f8aa38d3891201199e22386670a39))) (q (q (ReplayFast.packedGroup 6 0xadc44a947905ba535ca479159276d1a3e0658413025a3bda2ecc5d922a104b68ec812d2b1603546788411294601b484194430c761484234840b0bb6170c20484b10eae3a4c6ea8dd91ff60a5415b953f204e535483d84d302f62bd416e887d10f621fc8dd9323119a541c981925f02b61a3c3a794fb07d216842c9848524892bd615294d5049e01d457a8197060a2d04303822895eb41ec0a784a91f86127457a5585856e0a54ac2520fa41e498a3abc1c101920b2c1e481910ead33c667894428a63069c26c8530a5f346ec43e4cf1882211a4036840b0b8610241f185eb013a56ac553907d0c76117c6788295056e54fc3489027123e012c97c553f852a00d412b85a52a7d49ce0c2927299eb0f7cac74cf199e233d444a55ab8822528c84155a981c6062c08c55a781c6063495c55a5854a565a939c49d24e55656273816eab1704b4abb558580d6483c984557781963bfaa81c4ed2b2922de1828150912b0adc14a863b08be225434884d509ae247c49291bb10e6220c9848661221e535c16e85a10b2607d445b8262825b47640969502aab7169414f8660aa0703542108411288611a4036840b0b86528c75184550c760adc348891f124646ec4649309298639fca5ad4d51d3904b609691d89e4f1274654412d882211a4065806d0816170ca51812d14d729ac79381f30522115432382b7296929ae14f8f1303e64c24907910e825b032c78880cb1dde104423480cb084201b420585c3081212c4a5185eb008e09bc04c813b1a36347c78982950c82115415b8691123e249449188731106232488793a705ba0b7ca6b84790012002c0fa83ad04c607740968a6aa8ef0adc34853cd832a147a9e3c41320bd4de60d090529deb3c1420a8ef4a5ff0f6c17152e3a8ee524a8ecd1d901962136426929f8842107c74f527b919a244a8ecceff2327107c7875133813a018402391daa217060c0bc81871f49434e11292e28027004c94f502d85de0bcc11750218076060471b9133015138de26981810a1138860e090df003605ca6f7c4470cf1379e392872700da103a333c67d0cce19ea6eec49d279a4a1a6d3c487094d35fe14b90209afb155c2b18eb69abf37dc24e8d5e9af711442298e8c9af34d6423b4d7583e64cf26b7c725081d01ae0f9806a9ad7061c9394d5988b64efa674c45100aa10725b3d56d2a712ce614b902c9643114c4a3c4d91125213683f84231d25207e266864725fd203617782f107511b2e17a82f102e11b2622a8fd48d87157c2b490bc80bf4f1c02f8d448313104c23b4165883e11da0b1c41327e5017e0c4879500be0a9c14782ed05d200ec0528835105a21dc8788b212af210d421b863902ca058c3618d6b1afe38dcabb858d2a0635f2361c1950d850596174805f051e00ec052883510ee0bac0c48795050a0abc5908639086e10d4abc82ed105a2024027882f118643c40ba86c302ca05e46ba416585da0ba423c85550a3610f427080c903420594a498d7a8d87017c147803b014a20bc461883111561e5415384e72aa6146c24a855507e2163433a84791b1637bcabb86b11bcd0c4e16c81ea8313017c147803b014a20bc461883510ee219c17582a70d86464c0c483131aea4f2488791d92aee35bc6bf8ce9274a35f20c4c18900be0a9c147803b014a20d443b886705d20bac17393791ab2362cac58187031a0a14abb955b1bde379c16c86b116aa2d7c1bd8b668d8700ec052882f118620d443b886705d637746cc8b21221e4764abb84351c4233dc70c93a508ee104c6dc405fa78e017c6a245358e2212aa18bc03b053a49ec88543139b32464c6b541b981c606340dc430d81c606e60268305023d028e278929c811700ec0dc83ee80bf028c0458dd509ea16349e386cb062e0bb418a86c305d20bac01d8e37061a378c416883121e2202445583f107de108420f841300be0c4c46784a102fa058c21b8b20862735ac2d88d7c861b16343ca803b2aa612541f881b9916220dca4340a381160c4c6bc80a31bba464c6ba40a38b1a00ec051883111560fc496290d31c6e4f1c18b83150cb2108420f8413103e017c4a7884d119e06e40c49584837300ec051883310be1b2c18b830d0d921b0c25081470aca06e40f783db0edd0c4e045858d05ce0c4c6ee8e370312061c6c58d59060a06341498b38862716349e386cb062e0bb4364831506260ba4175803b1bc620d4416883110ce21dc45e88091156013c1f784110842107c209881f101a256447084b705262c848878285086a10dc6d382af08de03240d081c1128e14c429a855d0f3d524e2af9492ab470fb487dd1c508f5378e01d94868117022c3ca867b0c722c8617482eb007643ea045d5a31bba464c0c493d3030e35d46ac88351066063443b885f2262465c6f1855b099a49cc28484950eca022c0f4c4470cf5022e071818d05d20bac05090e5034207a40f58293050a04ec16c811901aa022c59055a3a6f237d2ad0d1c3290d4de617482eb27a620d441788771186530c21a8293051543ee14990fa83734f4c0c38565037220cc2109379226221662198508837306248c98317061a0c5418993d3030e1594419882f21a6217c89888c30a124f24266881f00be216442681b9028e07a243cc8791195567e9e580a2ab3b10c4205559b802e00a4113559988da0322acbc2ff0451) (ReplayFast.packedGroup 6 0x1bf4462882710e605049618e1900f62bcc57b8df51bf20024029825d0c4a4ca457c82b3289536f646191bb2c02190401a88a907de1634a3a84951b7a4e2445494752c1a13e4afb8fb89c33230c8dd9601052a00d445483ef0b2651d437e9137118a209c439884902824b0c24c8e1d1c3201ec00480532c155836a378fba9b7b230c8dd9601052a00d445483ef0b2651d437e88c5104e21cc424814125861264a378db900f600240298dbd2c17097499493c52b921d2c47c56098e6e18bab03c035263651d2b01c4532c0558163b29600ac0746ec3209601112e1d9426595faa8df114402a946eac03190414a8662a837190414a93290cc60abc16c876521be07b60d081ed03ce1554a0d55ffa8ee170c20555dd8aaa14640cc8fd2a96b233ca6a94b52b67459484e54b5806a230c454947507de12542c694b527123f4a13fc27f05c152d646188a92bb9508e85988a503420704ad95351832e52fa907c4e126a1233e4678ea1273a39fa467cea1241e233c9c98ea2919f508ca6a88c1116623244618201119d3ad631d8662919f190444b88cf2aae4f642698e871d6a39e4aa08e66919f46ec9808ead19f633dc467542388aa3a8a907d20f22ca52d2907cea12846114c22884350866230c45488732376239c14a91030cc616343b294d52bfe58041f6800526524f141578369241e397c72c8e610aca141c829817b03823952b00c49527123972affd2871d39508ea118005007e230c43991bb0c820a5499493c50cc6225c15783690eca535490784cb1cbe4f642698e611c423952afec7b10ec557ee0cc851ca713012c1529388aaf3009408f54239186190444b88a907da46ec14a866309f252d29c4c197060a047c012822ea5d7062c975529b8af64a6c2e7481baa56242449f4303860650ea09fc63b115251d443991bb052a0adcabc9329051251dc44b866329ae0b7c9c480090e960eb438e847f284623e409f881a919f233c3ab55f989060352afbc451112d57d648195f3926e1cc2a37c0351262529c46188c1118a107412988a91166209c1f683ef28de4efc96186fd1202513cac5c8d5121550e60cd830507da0fbc24a858d2b16047c1b094388907032c6908482919f22a489691bb056e4c0446744838196120aaf8c63b2bca409aaf7d293115d21c643895baabdb169494955bd829656f2241c4831dfd4bbe023826f00c202648f481490bb34bdc86f85d925dd57ae1cc822ca63b0cc498e5139a2724ca2aa8d551225957a62d28ab4abcf54e423b845120b9579602085a5053e4922af1c2ef05e608b2af0c03f2901120e0658482abbf11dc2289060abbb4a1c84e55db8b9251daaecc0412511575e022814901c20462aeac9332ba7471494855d187ae06c40f580f503d9573e2148098ab9b09ac132833a8907120c78855c985620acc40d4a6b86d20a32241c12d14d6120cae455cb894a1baaae4c4510312230c454912d1ddd571e0c68170a4a30afc92855c5852a440c887858d03e2570e182822ca8e3237c47f48cf9246220443991bb0c824ca40fa889700123a1c467869283eb190414a910326520b74a6b800903ea098c2018869120651c2ae0d16310d2098aadfc12f067556f618192b8890756f4535820100e604b4228818911860a5446088b3119217ac68d8d1f09051d5e44084551d0e157c3ab55bd9e1e29ac921d5af126529ae5358ef68907248c454887310aa46ec3209103112e198c24182b71d0e443c3498009119f14a420044838e920a542c985a1119e0fb400084010806120c9219470919f1d2414a84f908fe23e4451881d120a236444f88cf28e2128420183ff0012017499493c5096a0acc98b91ac94d7032c53555bb8c820a649314a6b94d63c42adcc8c92b6f248ca3b5323a48247d2535d5b708d20184213840b0b864c8c9d28a6b1ddd56de09693231e1e3bbcadac59b00820a7ca40843524914e7689680410b4a0a7c455939d24914c8e0659322ab67552c80555b19fa2552c80451d78abe475aad7c915260156b624a83eaa25f109c495912f08154c8e9918f10ab1f14f40628c58a9d30f2416554778c8e51da991c12d264622bc46494e9274a563aa74cf0f0b3650641f5803f29d2563e9c98f12a9d353a4a9f849507c644cc23480611da6531c04991652b163c2aa74c47708a63c32991c3e32266011c030891910ee53a4991842704de0264ac795ab88d21024098840b0bb60f8c04e8641052a440c331858d0eca56ac0a8833b038a414c157932903e200ac081822cab570c841b2835d059618dc82986bb0a7a1524400558f80c24c8c213804729d221dc04e83e308d21024553802b03e20a548878f12ab170c14a1954c78812102c8f484bf298d54fe0e29507858e414aa74d3a5264724649808f0e9bcf11a46f352939232440a8ecc17b006a050406c9292a2070a54881519d9b5a10546f4515982ee4672743c63b1246220448c8295056e4c0c33186930d220b7416f94d72a2653a49db468f89a64762096c12d0d1e4564a1293b11d0d491615b8692a41f0a941828197075147660bd850697b7006c0c980bf17b54566065868f1dfd454616381c521bd21fe14f864110fd15861ed856103d533c617b810095eb134ca6193e71181099e15294a48463099c118489588263bda43fd20f2ab51a3e2098421025a1a3c7444757852a)) (q (ReplayFast.packedGroup 6 0x1f60d081dd00fa414a84ac05305261a84029803b014a20bc46180a1272642c4aef8e03a74a035261fc04d00760fbc2c688a50386071411895c3003a30fa350c05300764254a368835106220bc48c8923108a22ac4619419236e104421084131d3e381482f8e0100c2524c234840b2146170c350900902f249448568e032bda40e2701ce031c0e10448ea92491fa1494601d946d105e230ca4988351246246441682a108aa18eca44930327ce0afc34685690b42164c26d84dd24a1492623480612a7e531a8eac4111c0647541f491028d43170c1f181c120a60abc15f90ad0d4244528eac0eb008e11a40308409097612fc205809d02ae036407480fd23d6431c09d85e3013254fc13590e0a36f00eca3688311156506441788c3105a43c41508d7927ea4e4c23d90eb092a13f48db847b0eca15547e8909b0336147a882c34d220946de229803b283203ac85690a3213615a485788a503420704ad85095a16642528cbc18f232d44de855859f207542ce20f90aaa12b014c1498053212a4fd401d80a5105e230c24a847b1fa61554ad9856903365074859509585264a6401d80a5105a20bc855909d21e2230c9c9953902ca11ec85890a5086615a485988a5034207048ac900a99e316341f48cf10459251e22c8946a0af415c84a5107ab6e20d20f7c3db03dd431e1f381fb0055415e20a90569c17191426b889289bf1c2c2df42bf88aa382a15dc4dd09b6550a0a1c63b28da20d448c93e50e9220c442288810542060c26f80fd03ca050c09e82df05c60afc15d95c089bf036c06c84dea07f4d649f948598aca061c42c4fdd8ad241b2321c64329093f3e1a9833a9c4b22a4896485389a6214a70ec45f128d386634f86a30c5d382e31d86909bf33a7ca518e889bef4a1c4748df589a612740bf85069b7b47fc2a94d93a4ba55326bac59f052235d2241c055006a120c03c46a7a89e562c493448b824e23fa241d3bf0806556409386a6825b08ac11683070736147c25583e5091600aa029c12d0906014c6c995f890b7069c42d93169b2f1c442534d939d2642046c990271d26365c8404da38c16103a6cbd3511b26365ca6a90269b2f41ec6b08fc29b2700d489685a5053e095c9a04d898936125c8834d61806a0504943849d030a4c6a6aec305032e012c08d811f0276009403d824f04cd2f969438be523b11ee61e387b899d301dc03c813b049e50ea61fd4390bb1014e241812d00a657e20f6c19309ce02c40f6851c89bf137c45d4af791864592467d25d11851436266925c841f4a1c24e81850a1a22b209fc5df081d014e46780530e4a0c9c19b86cf0db21c846f38e0b273a04fc13985bf1b1224c46748da3085618ca09fc8cf00a6379c70594d5027e24c48b28dbe827f00d446188c9118a22a44408923104e51d41f786fd0b262bdc6f38dbc80a7233c029813f041e4e7461f9165206930fe9ce80351186232446288a91102248c4139475226e0fbc37e8593187e212457b84972376190414a960127b2497c3b38503207a3ec481b8d972072364c81f819711461eac35a895928c22e5261fd39d20691a9e47f916d124d083ead980351186231443188a9104e40ec12b807b00f204ec0a0800904ae51d424a80350522083c17b8fd3032e046a09fc053119e1a9c9ce813f2a7211ec2aa8d5d206e4e7461f849528ea22bc48c84e12c021d947d881990a3535769ce90370282138461f849528ea581c45781751232581428d4c3f89c2067428c4af9a6fe57ec0f6c28f23a904fe02986a7118646ec43988a9118a209c4658861027e07b446788c3115251d424a91bb273a58043b28c3f1f62580c81b41ed919e51d424a96010eca07b209fc8cf0d4e014c46188a928ea12548dd939d09ea58043b28af9027e3eb46ae84e12bf504fe01a88c311520fbc2c994750dfa231441388c912462204228813f28dd35767d69603203d30fe27095fb1f612be614a88c3115251d424a88cb10c22314413887323764e740a092c32ab201ec004804f2836443c81146a780a6233c04e8c3f272654e46ae86a7214a13848588af91c123f4c25284a324392be627095dd08f51a9e57c9475092a1a9a57cc141116220ac57c46a782824e4c353807b104a2154858819d2a7211dc23d85550ad2147ca11878d218d3576aef8c3f806a230c4549475092a30fc7e9937f033a0a3c46288271186218c353807b00f204ec004811b05ee083c81d4c3f918a209c0a08af980f61a9e12b903a80a7233ca5a86a729aa014c9c99165213d2bde22a813e80a700d432082952492163446188a928ea12542d085931192220449188c5104e014c9c488a928ea46ecb0086410d9204fc44b84f91fb9014e46188a928ea46ecb0088c5104e21cc01a8641052a49242c985a110920504961849900f60024029825d26524f1488782e90e96389447c95c895e707ec2c541ed82824b0c03d800926520abc16c81ed20a51a9ea5a88cf006a11bca6a8af3126254e423b847b22ca426421a856920b637dca9f90a100da0a548db87ab2492426c2c685d70d6a103c35384bf058a08c4b04833a95e7535446191bb2c020a54320803511520fbc2c9858d28ea1bf424a91370cfe0a949c4814f15e6212424b93d924be1d9c7e88fcf1aba35847eb88f90f561ad44ab9461187d2bce7e68295006a230c45483ef28ea) (q (ReplayFast.packedGroup 6 0x4a824a3d19d083e104c6e3494588263ee249ec4f3089923d62099062914b41f4209905c8eaf4ec4a128e8888e7157423946a1a1fa3a92346d1cb2322471a332c41520b517662ec8665082a3a22332ce9f0bb3108c20b905e8aff36046c1833a820322b44238100881b019c206456b99fe33f419d4561a5a612fc20743138b4a166c81c4015804a005408f43038b1a449a158d3c703eb41fc20a904e83cf1c843918804838b41ec24e8fc28387251405241ab814605ca0afcf6d08263d820aec0a5106a20b443b883925164c920a5d3bd08ed04f6036840881fb069c2b040ef8e361c7434640db860a569a03ec1f70afd01966f38dbe80a7014c05080d500ca1044029803b00fa4204a36883510ee2464150806101de420c31d9309260644d4813907f008e09bc0a580991f8604ec06d40ef80a600ec03e908128da20d407795ed204d03be0328053007601f4840946d106a2464881804700c21044029803b00fa4204a368833226220b46eb8ddb0b1a166c1f4907f294609bc82780990276036c7e192ef125641f46b5907b2b8619040fc894726463fea06dd0810b260fa42d0803b28da20c4422883510ee24641508dd51bb2060c07e800b01b603648ab932525ae0acc3a592e080cb014c01d807d210251b44188827106a21dc150893d00ca4fd42c69027092a03bc841813d1d2605747e1830525e633a20aed46d1062209c41a887705424bcc961413d80fa03bc84180532102019481382a1127a48b483f93f5007651b441a8877123209bc0a58fc3253204f20a5c0472b8a420209ec2a1007651b441a8881123218ec9f2813d0b2616844168dd51bb212640a5907d08be382caa1414ba0f642143b28495054237546ec856d0a3e06547fd954309ba1d2ca06413d856e47ca096c55b2a8903be02980a101aa01f4077907d00a64204150922d20fe24f401d946d106644c441693a5209e04b40c3855b099a4f04a9e412d80fa014c8408065204e011c150922d20fe09bc07793f5092a24f42c6907b025a3f0c182819b2af2570a096c065204e011c150922d20fe09bc030907d127a164c2d0858d27ea00eca36883310be20b4878883510ee220448c809d01d6060c98b84991ff6065409e8577210a04b42b08025255904f687893171ff6065483f93a5209e1164813826f00e619fc24a88b31baa376435a878d027a2e4c5b78b310aaa196c04995d10356224c56f84d703ea0ac4882413d8f1a4f32077c05301420354029807d21020a849fa849500ca409c49e858d245a41fc6eb8ddb01de4a647e1830504de0184a1d949d02961762077c07d00a642040329027054248b483f826f00c211bc9fa8495127a163401d946d106222ac41a88811bae376c050907b01de3f0c9778c3f210a47cc15791fd0386024c18185d881df41ec2708065204e0a84916907f04de24f42c985a127ea00eca36883310be20b48788835110202840c1849901de42140af86b5114a15b4934958f17f6068418940ef893211bc2c985a11baa37648f983db055e0b8c8fe8235034207040f38ffb027a0d34077836b02b9057e83d85211baa3764842856b114a23d40d081c111463fec26e915880fb057c029803b212a51b441788c3106a24643508cf100fa0714a448479207a1694a3541c5807651b441a891919e220bc4619493084211c40e293091d0d071681e81438b4a440a03ec0530d4242540af8cf1007651b441788c32926108441a820100fa429c22a8e8680fb057c20880530d424254678875700da379c01d946d105e230c210883510ee246403e94890cc901f602986a1212a057c6788201007651b441788c32926108441a84710aca01f4743909e80fb15a40af84710aaa014c350909519e21d5c208846900da102425f8201007651b441788c32926108441a84e100fa3a1c6f3846900da383c85a8ea31faa44bc0e287af0aa101f62b2815f08e2014c350909519e21d5c234841100da102c2e18201007651b441788c32926108441888ab105a43c441a88771246220448c82a10bd6060c03e922307e216842c98db70c764f9c0a1871b0d1936de0368de70ccb383c751826f008e56ac04c407d80fa155424a83e92606198433284370eca456428f819520191d5e100803b28da104c21088350bd636c46da875720c533c601d946d105e230ca498413082220d44408919054211bca51905d19e2406c2d2955b0cca51ac31c876508f215542b490650d6a1eac9044cf18bd6104c21084111bf2018401d946d105e230ca4994a320ba36cc6db8831108a20d443b8919054209bc02392ef01323ee409d818322060fa467880fd03e203649e293251fe60da4157816189da38820afc053212a00ec1508d7921d61d949fa946d105e230c23d84fd0aaa1254229893d0b2616849c9903f273a20b487888351102057c701903725ce40d20afc76509fa155424a84331c1a427c8318e110a3e01f40ba8195201a552c0af816101be1d2c96e4e0380a61a840508e0300a61a8484a91b7007651b441788c308f615a41508d7921d64fd427e903f106222acaf38db71b663ee48328c3f20b546de01d946d105e230c23d8569054235e487593f509fa40fc41690f10142380caf3906520b622940d081c12a963fca84ac0530526425420886a1284e528c858845508d2510c030840b0b86014c01d91070149) (ReplayFast.packedGroup 6 0x36ac69691dd1c711b9e04182f105de0ca418f832b05961acc1f083a502ea1ac4157856b001a15a48f9887d110220bc46480a708f6107c6954083890215ac17882ef0106029ca67817502f20ea415391b7278e35b2041c08306560ca4165864d055e15ac37386d705e20bbc41a888105be0f541d182a70b7a19d22bfcdc704b2361a052c3f3128e4fca041c32b06520b2c32682c908de020c052883d0afe22d241ec32b06520b2c3268083014a19d42c694e5054e17ac157856b063e0bc417783e1074a05d441e80a7106a22048f982dd1b56095cac38d03274a374241ec32b06520b2c16482af0ad60034696883d0ad247cc8f7847a810717ac19583290592027416582af0ad6003418f8aef0f7a0f6c8f983e114c221f406a8083105e31eca6d883c95df384c195832905961934164846f001a15fc68e8df91b650296195832905961934164846f055e15ac0068d230076029441a888123e6389c2bf8dbb1afe40fa45ac78b0c9a15ac00694e50cea0a9c2c688b508a2104c5778d1100822d9c69387ab0ada483c1c9880295df00ec96280a502ea4f5a45ac00d1a26361c01d94cf106222ac6bf83ee8aff0cac19486e9065a15fa41ec4111a56528c2098d128aff175c99794288ad70a4c240c00d1a3909ce2b2803f2aae127421993ce82b70a9c2d8923a817f104c9ce400d817e0034065804302b60aac9e080b1032e0cac19482c92846120422b82b504e6361c6cd93dd1aa9120637386e30dae1ba46a08d491a620bd622893dc84e7508c021809b05e60bbc154822f044e16c40408095128e28348ed415b817e0034065942302b609ca172c83911820622139cd871a720306209805b0181056e02186e70dae0bcc17782a5045e089c094c26f0b6d003605f80cb001a0a441958329059202fca11804301361b9c37186d70dd20cb49a382ab2782071c05881970252350469a8d491a62104c2b28df682530ad44f48ba50106069460b84131ae1003605f9423052207cc172804100a6056c6718dcb1aa2016c2099283056a20ec41e883910e622a400688b51182498c1f683ef090250d4a9c864b0c921bf445d812928e1056e9ce887f08260ad469f40c3856a21fa060c2b5273502fe05f82ab287502fe069944301360bcc17a805328d602c45f2802b009e01b406080c3017e45742b5946f2886014c04d82f305ea02c45f2802b009e01b42b5803522ba0c7c195827304ae01e44128823104e218c462829117a22e6c04d82f305ea014c0588be5005601b418f832b288609cc8ae8bd5085a0bc45e9804f06520cb40f98211056e20242c6815b24f215fc6e68bdb03164f24577456ba2ba0c7c195827306520cb46758ced03e60a44892856b183a4cf45e8858d056e49e46804c1d863e0cb4194832b19d60a440f991250ad6114460e86b1031236a49a588c2983b0a440f9845100820bbc8c783ef041630728c7c8af114e21dc459910f080634042e1918e97cb0c7c195944304e60ca419682ef07c645745f28ceb03e60a4489289c713e215ac945861b14012f96a42810f0322065c1488be4a90b271c12b946f821e06440cb8be59b3635b45f28d54a8d7034c02980ab28970ca418f82f105de0e841d4878b07c1510e02582ef05e60a94113822f06560c7c13c85b12877014c069534783224d1a92dd0ed2b753596228925a99f32304a614aef865a0c7c0a68d6519f20504577543988364b0a6d4cd0104ae36a29c8c2b52721508e04d804324c1507622b94c2a8372304a44480d833620329a3c329065a0bc417a816b268e1b2aa0cc1a12a054576210915c901b1e54406526185e60bd41f19260a82706549e34083810602348ed540d8df654c29f2c157033d4f3615580b0907f036441f53c789ce1b2a9e0c19d0f2a0aac406413d80da11a41f1809d027a102c55385db29754ef62d792aa9feb05e47fa53a384b601ea9c4c0e306ea571a3d7c80710061cdc3d7833aa6bb1c4c375535987a6414a9a0c19b0a394c6e2d79412a60710f428e52f383820322977c4d709694b9e27681c126b94b763c4867c91e3069c98b84d911e148d67e5876524694b6e0e09502a5af038cae352ad8c8e52c40355145a7e64d848a2528b93d6082c4fd52698262131a92fc9152605494614c8210a0eb104c20f9074a493107c20a8daea38b0104ac44d0faac644b2686cd0f1a1a0cea77ad1c52bb123c642a88f10a650ac677a8413083e3bea0fac1f5083e0ac2916c48d0985488e32887b49bf337e49e45209825e072a674c83119d219d28eac20b20711e4e29e84c28f071e0c3c946c38aca1b0a8e5c20b125d470e9e580a49aff104c6d94b399672107c20a829720312ce659c84131afd46de0c38d9a996732cc65685f517d946769a38170a323127484e494d834a2534a3d466787de0fb42c684950ccd456622893a2a2af3e4c9d28f64a24f15d4613510d8ad241926becd7d1d4e15747574d419a7e35043755105888e147287ec4551f2543ee0d2947aa1d7109c20450e5a1f60fba84ac7790dd53f3e3ca867a9d4b1b6c2534e9f8f2a199a743d2a10e7a1c141164e21878e1aaa708c18d21c9383639287210c69382e17782f3044d380e81492991f5d37e68e193d29b6f4e947a74d83a21a1cf4383851c99ff049c96d4cfd85de3f3a678c457290133a645592a4987f469c3d04b6f8fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b3a711d2cf26de524a70dc03304ae444270bc2571c1f098481c4c858f8e32124a5c463129537b614894d08c9f16b43274c4786be311a6e8c0e327092f6e3808bda80fb192403e4dcd825e4eba099c13325d9372e0068dec9b8f066ca6440fb807a03ea6e1c5a127c50dae174836a9b774b4c8e646018bd6180220ec423083936ceaf1947c9b571d6c2264da981b205fc8d04d9f81c64e145e94d9b918611ea67cc45119f225526c3c839189d048602d87ab08d61aac35282af0b8604826c2c067225d3606000800521e935d601d8413207d19a633487d2929b230c4a688c09ae3107c77a81649adb010420f859f21c9359e0d28b189aa716ac9de464f83f617743274d5188a2106c9ba4d4f855219da6a4c6a5154644ea69fc463265534e621192389a6b1a6c8a04d3188ae5204000939a9a5b1a941664d2ba29e1c4437284a69a4f57ac1154d238d3e0f443da4d1d862644da689c3cf05a134463e08c82990b1efc3e28c849a1b16347e74d0789e24e22463c557099a141c89888c72929057615082b502b9340e1f195489a030aac0874cf9907233e24a6c85510722532676c1c10aa133ae27484eb088e11ac3d586b3282e19dc35287852671338e1558c898f16505a63dc191297d316603095988b0f091c2c385e4989f06949984c4b824a5244a2d4c478fee186439d4c1d86be1c143fc873c98371f34a994c1785f24e1c1314be5845219f481d4bdb868603dc17e4bd38952038cade809f17a61ba413d804700c62f6c0888149067657340fc822d00561c449084bdb81b612a25e9c6cf1d491ba637486d7094d2f462ae8afa974b0134182822e97372e6c850855721092e6e2ac855d20f52bee854907d0ac64262327c64f0b152bbe02a8451084210740b249478ac611ea49ad11926de11ea29fc53f0a721132471c789282d07be2b381ee916b123c09980e890b31c1c39e483da71a55523e9c06d08d2102a36ec9230cd3170ca3b443586560c7c05384350b6209e22bfc09d08de48ac86f456ba726230c6bc887309030014887444f884255b4a1f443585e60bbc15492c1015608ba186c2591ae9029e17982ef00960aa411340a5a6de2552046c64d2729020e0f9829104ae443c15b920305b900360068053116901ae49c872e801b003406880a7105e230c2278481010615ac194831f05e20bbc04683e100d602941d2830d2826066c21a84790ad20adc71d4435886611542288fd51b9a36049bc8934861b0234053882f1186113c41e8aee814b01ac053882f118620cc898844f09021d943ca8aef10b21f4a035c329063e0f84053882f118620d443b8881089e15ac17882ef23e638ec22a806b15de36ac3ca82a70745023604e80a7105e230c41a8881089e15ac00682f105de1e2c18686b70dba029421a82df05ba0f541d182a70afe0f8c036846923b6102c04680d4886b19a4053882f11860c3435b80a5089e1b74a4984350fa611b4a61916508aa1044a668dcc8cd31e2c22782f105de19a41d183d51c1e029c41a88810ad6485a334c0a7105e230c240830d0d6e0294a49883510ee113c2b582a70cd2238c7198d9f086a01aa471c09d08da138422683e31b8e37346c3803b2b1110d615b8e32814f12042b580a7299e10d40ba81792826512c1538d6c907b115470747d3856e388a186c00d0cb215ac041878b106a22042278877105e230ca4987d3061a113c15b8e0e861b1ef404e82f105de0b7c50d83d501aa0e94030817523b60c34044856d15f6079462c47d39c660adc0358c1b054e367a227c083001a0cac19486e9065a193422786b3116a11bc37389472826070421a882f1186524c70b94c322ca11446e19429083e38b2371c0b301a1113e240856b06520c7c17882ef07c2113c3ca9413074a05d4053882d10721b8c6c287d31aa6115c15a94f28fa7113c240856b06520c7c1f082f105de1e541d28175014e20bc46194930dc638d4270819b1ace504c6c2882d21e2020c006809d0dce4afc0d08dd12416491a371c56b0902029c419885f010600342b483db1079113e194831f07c215ac36b8435106a20bc44088c3089e1ac439d8ba51c2615a41ed847b05c617fc2fe8c210cde3222227cb9b086a20bc4618aef08ae113c32680830ad6003437183290d561aa43cc87b70bae2e943e98e271aa64594373806d0822152420447d3905e230c41a88e3110215a41ed87d308f617fc1714b9b890210d441788c315de114422b883310be020c0068dd11b762e6c69f4ba5890210d441788c315de115c419885f0106003471c8e1b1a9e2e6e2b483db030e48643734aef88f2530c2b48e26928f0ca4196846f0dce1aac3d581ca916b0034068483d83d6068406886e7a3f6437a21ac4810ad620f2186c6d70dd20bc41778b4d1432311c50d8c4b18c2306c06a80d10df61d2c1c980610ede313c8ed894f011201144448afb095a0d2462b40838ad600341958329063e0cb415780830eca1e54373856923e621f444088e710e6232445a8d23298610cc21a85090a0a498c0ba818502f612546888d07061a343245ac56b055e1b9c8f9887d105e020c3ca883d814e533c0ba91b7054e512a373c0830f2a1e2c3b2856b001a34b47138565030e536c419882f2262230c28484332985020e195832905960abc006831f05e20bbc04186b10d660f841d182a70dce) (ReplayFast.packedGroup 6 0x40c042872a8b832e34a9441b387721c64174889d234e09f49cf94fb0f3e2d340ab85210cfe2e6c1658b1d046608fc0d98b31069e458a2dcc3910e9e08549cf94fb02ae14845cd8bce84830e441ab86f32a5217fc2fa8cb519ba05440a98087810e090204bc09702a507f61ab81510b820c143f387fb07ba06040448713071a0e3c1c88357220a15b40a994e503fa1b642df41fd87220e3c2fe9303220a0c14081810d01121c4c1ab82ef03fa48fc58f85b89017538c66c45c186ae514c2e08357259d17063f387fb07ba147c1ab82ef02a637ec03182410c6a300484d451f8a3e1fe4950451fa6920c140818111021a02243898c470e420e341c7837b07220d5c177851f21ba4a842e087bd07ba1f8467e81fd1c5e4c148c0932b1e1640d4a778b3f16862cec5a2880b0df20ee4654532b85264caa8c0d181030e05ec77053059c6a16fa7facff51df14b1e1e387b699b30f9c66c85bea53b02c40665269878e1f841f04101807e471c24e8100a3032dd45c084fd1725359e8859180992b1d74891436f808e0dba648c17b1acd02261c6838f26920434058808896d332445b4408981122fca648cc910a0613fc6504c91992a1404648516f8ff61afa5ffd5052a612fde0508bf380a6034259ac9390e612ca659a8bf30a0213f45944b3597ee2ffc27f8b349c5f4b5c683929c97e72fcc5954cfd8882277a120c309020604341c6837b07220bbc3928c0319fa091c605844b0ec648444ef82408897112ca5c4c0b8892110c0154b6d8c6e43843164b27aa0254247884b1f8612040c086837b07220d5c17781fd1b0a49a460542758086043a0fec3e705de33f403181fd005508f611e82748bfb112428e436f84ca2dc2044c38d071e02240c08e9e81130e3c1c692c706de02242fe436f808602c2044c35707220dec1c7838d011207a433e92d702e205bc1e28cfd0d9e0c2c1b780128bfb17f41c8838d0112301c59382ef06ae10fc0f4838f258e4c1460a867d012201fc0498b390786300c67e83e108161c9c36c87210d6e2c7c8f58e2e8bfb0bbc1ab8391071a10fc0f48089180e4b1c59393050cfa45bc5b68edb0122024c2fe8c0316714c161e295910a9a072a8b7c43f0cfa0d5c35b83e1078a0f0c59cc0d100fe0322593c391071a19f43fd857883030d5c088815081132ce41c68357030202245b8940706ae05441ab8391071a19f419783e1030202241c78e9f01622ce45b88093066e0bbc03186b70fee07a498291c1087e0dec12092d70bfa102c81c8edb03ea2c9a76dd16f02f640220c0c0d51c6a05320bfc49d1f4505f60be818102fe3b6a0becf1d02fa3f7a995c2911de14c3e2b290b6a60b112c33d5181a3023b4a8e0c4450cf5305621f81e90aa12ce61c8838d0cfa0cbc1b7499fa90e0a4c60a436f81220dba1dbcb3905610dbe1ab83e1029a1adc8e04215876e0dba047c527077e5442042c5eb06ae09d4488808f010a025c10f8215131e4c142fc89a1133e00aa982c999234a00aa4c7c98f132200aa5bdc09301a92cb65968b7b17152cb65c48b2d0bda2cba5c4c5f50bf62e22976c43b29814b3e0488152972f1bcc37c8b96a5630d3c11a8262a4a701cc06951eb8bd617942fe4ca797062df42fd8b2a91ef23dc653519d83f61baa86bc00924a5336e2af91ee97e72fcc2818bfe99671f2c8504b9b878a072a57dcb9b15f504fe0388467027d30261208c0696e307e41154519888614625b6c7f712512cf62969462964f2c9c5b6820916792dae2d8863696d32da45b884fd16d530066008cb30be617fc60445e3a3d6178a66cc6791bde4e2a66bc3c502d5335621e8c0d8a3a15e2605c4930ec61baa603c723078e33f2601c3c30e4a092467e4c019966336c2fb8c0c82d705ac0e348f791ee435c6564be98f7e30022fecbe9180617bc2fe85f91815300e60185f30bee301a601cc030bfe335a653cca719aa17cc66c50d78bf2336a5bdcb8f0be22cca0b5d19d02d509061238240898f131c86b8cd896f3140c2808a848483092c1204b1f963e2dec5bc852d170d2dee293852516f52c7e58c8b170a462c7a936c557126909060869546847b090411e4d13847e0314689525f86c2517404894bca4771d3c8d382b7275948e69b09434a4571a7c16552198caa113290bd25f2725482e2098ea4a40700ec95892cea3f72a8c9cb51ef88ae21d423c51dd88ae069405b8839118250728e6c1af1a7d08f611e802aa36f143c25451a189c21e249b2851b092a05d48a3518f893a4f828aec6b72129233e26688cea25302742379128a28315949af93689e83539ca7c8f40a26f1bd498f912fa61e24e284ad095255e1e142d7867ca12b19dc33c85af0b564252707d1251c1e3a02892c25904ae3aa205ec0bd21da0a12888c58303fd437e29e93048dcb1b9436f84f2927b1b4436f85be8b1300a40ff86e50dbe162449e46d38dca1b4c2534c05825e2a9e2a081ca898f131c60285ed1811131e2fd85f519a91016553802b080a04dc26350a98bfa475271ac1971c69426622b894d2a6d40fe998936f22b13bd69f3941a90bb069c0bc885d28913a9602d8e269c77497ca444d5180aa354271cc299240d38d615595349c674fbc4128e2d915249b23bbc5fb0416306a3b9c7730d821dda50cc3c5039d27fe37a9185263d277e4ff89df05aa2862713d53926de)) (q (ReplayFast.packedGroup 6 0x8dc2fa86f505ce1c64398892f126e082c0448b5b168e19bc34f86ba95b30e4c1be8ad915ba2b6c0ed8b1295bb07840eb8ae695b30df41c98b591762074c5824ad795ae2b748e58ad8964708dc11c8b22973b4cbc5ce41b3824a074ca4881b328b52eb64f289d9165232ca580cb0117592dfe5e081d316fd2fbe34c8bef1a0617a2982c04102952bfe11b871d124e2434a48812502562bfc4938905110e4c12997c6f501e64c368c293a0975f17c449389051206221c49b9305179e2eba982c6ff04160be25a9d33527412c065a981d316010926392824906754c0e30d8428a5f31a9412486aaa5eb161c2f283e700554b7622b894d08f12e6e32686b10d49194e0978b9a8947128c2528652a23b1adc96e415d85420ad40ae8641000a000488e4da9856a36a2956c1af26a9309602082109843308461251d58c9a11bc9f89211247e44a28e1c43d225107f63ca94e5088e07f28d4c305002a4752666c4572385332e6658ccd0f9a320289ec3cd06f133d69e594ce99a71ac49cc4cd1856a44f2643ccd119a61f346434c458f161adc33e4c43ab020d5c67a91a8988303e417d4c238f9613f4a064c219882308c3df8c2098831f1c3e18c40984b311461287cd188510f62718449087a354a92dc35306b608b2914c4450556468433c5223a3420aac8e05213849e0b6c91b8a03140234d42fa89fca3ab0a9c5d2479b882a1e6a4ffc34513fd46f6afa89008f0b1de43c29210a3431e048cdc791242146662109198916f22dc16e5199806a4d0a8c0c42129512cc61488b30a2eb067474f5169884a4e8a8a2c45108364da2883c32f064209e2181c03b0f2a539433a828f060508462cf82108f37190414a9198881b08e4343890084071e6c1018695086e170c29784b1081915f637b87470afa1b3205bc457016e4dbca9b50ed883e466214cc2c305324c3257bc82f15ed43760338427013138be20c914499fb21cc6f64ce19bda21e49c94cdf88ae10849fe4b758e9608525aac0c522e92b7e5ba8b5501ee2b7a66ed22908f133560728cd499b312ec2074cd5809a066c18284a3023d2e6666a8b990f922e0a66ac7c70fa22e1a660c4232531111e223878f25e932fe2b691a0880b026c021840480e301c42ef840a96630adc956491ba20e521a466c2c11226246c48c8b31119a220c464894b05be1f24a44448185261204a434cbd8862511265ac7810dd532a623586b32425324e17383b12202300a63ac50118db03e45c84c618faa4e5a62dc35f0e7530f61af87f910b130c61e3913a981f0234911853e96732ce406a4c0b8de611f447c4c09879e56fa601c6fb05f11b06383954e89431b0436384a0967b0d8492f809128ba080419a95330bd609e24adc52d077e2cf4a8888df12b5300637785ff0e592fd60b380c503912f86384835906152f3e3788730826f04dca084bbb824e051a5cac12708fa03dc25b9169028d2e4e37f820b289a098a5c8c6f905f6223440c88d512a212843638770971b0c1408e4b778a22129a287c50f094d2d7e323845b117d2d3e8cd9332969b18ec23188be91db13342ab88ec969301b4234959c968b17c48ea4b4397c230443e187cd0f9e33425a0c55b277521066f6887710822552437c6ef25621efc43789432a512cfe160846326a52cee3df87c118b52cc622a863b12262334077891b110620e4160894b223202ec16f94d707664f9c29594f50e9a520a58fc5010ee12c7688191bd2935277e876941e922b0ad488192f905b922de43e887324c521d68818915126520462f98ab6901700346eb458388ae21d423b4543856a496c9414241856a350a086c54907a604d43db86e1099102261dd812522c501fe03f90dc810b150c89d407f86ae22dc12080890e260e341c88103234a01fc042410387ce11142de85bf0d6e16e2042c08906ae457c081810d0056160c1208713259e024c2de80850d6e16fa28fd4ef1e150216042851f07221ff4604863484830d5c45b82408e9f00ec40883f08db30f9428d84ac844b089410d871305de434c2258c0b0b8117f65a78b4909fa32ca120c357011209041f0832f222109061ab837b0112457c0818241021a0e441f0833323661c4c17791a500fe302c225802b0b831d8c908424186ae02248af8103021a501c0488713071a0e4417783e10786277c03f832f0666202c888802a830313b496b408586ae021404b8181071a0e3c1c89349021a09022dcc6790b7d09061f083c502a601fc66a80c9285507f688294e483672e5c3778b76812f0f0c1f04087869e17fc3984085810a07f43f387fb0f7a060428f837b0722025c0438937113a469c0d9850319c216e463a41b3998631b43a7939f29f608540ab852117362eea04bccdf0a0632fa043c08503fa1fec3de8181071a0dec1c883570366021c1208c030bfa140c5fa8cbd012e170464945fd8ff606cc3de8c0f19ba025c65a85c18be61caa120c2410a0630f4630827d18e909066188c5704fa31b2043c39103021fec0d9808503fa1f9c1ee87bd06ae093c0a881532a5217fc2fa82410a06324c0438cbc8483093c3f387fb07ba1ef40c08391048233020d9c6f30dde3302042c7fb071a0e3c1bd8b5f1682021413e8b4c810b0e3c3de83dd0ff60e441bd838d0a3e1f9c5af8b9116822e545c9874b036624dc37780891806170459894f7047e) (ReplayFast.packedGroup 6 0x1d2c14a876e822b0e742bf410798fe328c3e8834b150229fca188c970e5e1ccc37885eb1956152c5f894f706aa087c08381150479152e1a5872f0de232ac39985f5196e32c469a854a855b32e46518c7f0fa2517c63f8ca3055a15fe0f18b72855b32e41a586f51272221c17d80eb05f208040f28b0905ee1f4459e8bf10afe081c65b8cab185e19bc05782ac898b048c09784c522c517f60cf80cb038d162e3fb8cb68aff31a41058cb90bf61ddc65d95330f7a32dc20382d91962314c34d82db185e19c435d454b85b2314a29fc233046a30246294539825e4b3a262c3bb176d122e3828c46880f0d1c2bd823704161bfc17c88851116240c47d89270ba216a416c863b08b60b6c925927b0cc506ce11b85f704c505be270851a82c34b4c20740c79f4a060c771406980d20322056c0750eb501de1a19520803b03e407a8966803705841e387e522120e541c9837d071a1c8c40583e106b60d7c29f809b05560a9405686bb0d7e1a6400d8555003a05bc5668027022e15dc2bc87b10a3a484424a87110c66104403b90270a8e031c2d28fc902ee4002063ca2d0a96276a042c3ed27f601047d68f9f189e3caa03bc47b118622a41f693fb00823ec200ec5391861006e3f2853f05560f1c1c6837d07260e540638161054a02b435f85eb0d761a7434b869f0d3219fc04d83e106be0d6c19e832522121c8c40584070822186c04284c50886132c61884e909da4e5429081b301a60324829801b003a013c08b858b192a1c5c24a848b00ee1ee42b2857f08f617f446187b511ce2bfc28381d316151ee6573857f0bfa409c12b87b480ef41ec7e68031028201dc3dc8823104e22cc462847b1fba075c228840315c629223dccad715c1122e72e8e9d1d123a4c7508e711aca39fa0d9c5eb00e606cc25484a701d61bb4245857f0bfa1ed457f8b0b03a62df23dacb2b03a62bc22fecbbf175e2e82245c48b14922bf43988939110e54bc5888aeb15c9122e0eb87b503b62b5a0d9ccc70f72122c0eb87b515ae17f40d98239046a2cba245ca4915fa122c5768ae3975e2b8a57ecba3175e2f32245c6f10e6224dc8aa8aeb162e122c58a4aeb973a4cbc5d78b0094932c6c5d58bcb265e2baa3dcc11b198e15fc3dc8a49175e2efa524c23715fe33240d98b0a8f732ca4595900502ee3f322bfcb7f1619131634e86970d3e1f940b7854f0a362b342bf8afb1e8226ea042c697010a2b3492684c4880f1f9435d86970d3e026c1e383e106b644242038085159a15fc00f809901a5101e3f286bf078e0f841af835b0d761a64319869d0d2e026c88484070f72110c61884ed272a50ec06580990036013c08b84a914922bf484e905b0a863de257ecb6902be2bf47f984131ff52bf68ee8c9115cf159c8424a49a06a3fa481391dd1ea51ee634e87e50a9e24f4963454b841626f40e989768a8f260c4c4820b133114fe1e387e507c20c8c0b080d501a214fc3dc82cb18b114fe34f86e682c30e4c1be87e5078e0f8419291ab0a7e05840b58a19004e151c56641618a7e1a7c34c83c70fca0f848d5835f06b60cf419280c722120e541c9837d071a152c3db85470a8215240b08cc714921a7c34c82e9159a146c0138017022e2b644cd8983132a257c4c38b23131217d409383b516a52b666b382ab00a529261e387e5072644241f083250a7e152c3db85410a8e46ac1af8acd12f626840f08aa88f6b2e3c5998b8b16462d5c3adc6ff0416305a2a5c69d0d2e1ec490a81ca8a7f0f1c3f283e123560d7c1ad832322120e541c9837d071a1ee43da942d0a9614842a385490da21b7c3ad8027002e2fbc0b881170a361b6429f8a3312f626845678a99151a03cc37d8b7919fd14fe5d686bb0cde0aac6b3898913322e248e540c7949214fc1e387e507c246ac1ad833d064a44241c9837d071a2b643ad8ae7039e072c063921495cf0f1c3f2853f07c246ac19186df0eba1d6c5f78a4906b60cf4884839306fa0e343d8854b139a29144b58a2316b6262a56cc7b70f6a151c2a08ad912d62b3256ccad916a207846314ad98d321bd456c80f303c20bec5ee8c6f110e17d449c93a095b3262c5664a49878e1f9429f83e106be44241c9837d160e2d8452487b70a8207846384a49878e1f9429f83e106be0df452591ab0eba2b342a5c75b0eba0f1c3f283e123561ee42a5844c8a7f0e541c9837d078e1f941c6853f15b225a46328a4b176a2d8463b8a4905ce0d0c0799521110a2bf436f875d0eb62c146268ae718e62fbc19191b2960b1f9434f87b925d20b3257ecd230f6a313434c8c7315cf1c7457e4add86be1cf256dc0f32a412b661be83c70fca442429f8b0712d30d7c8d9453f878e1f948848ad90f6a1a6469187b7072a0e4c1be838d07c20cf41ad896915b64694573853f03a626c256dcadb16a22b746314adb8e320b9c56d8b6316ba2c4c5ac8b25168e2c8c2fa87cb011224dc98f4adb8dea0b9c38c80f305f6221456d8bdf173e2f6457ec23901112b6e37a80f305f62214173871916b62ecc6248235011125a64b58adb12d214fc56e8b048a7f1a5c29f4ad986fa0e3456c834506a22bf256cc75b0eba1b7c1c9837d078e1f941c68ad907c24694191835b17de2b9c5d3896b0af215dc60787b10d752e9e0e98ba7173e2ecc5adc6f501e617d49864ae796a22b6c5ae8b13164a))) (q (q (ReplayFast.packedGroup 6 0x2c5e58b89e496530f9c0148017276a2c9638285bc964717b453d4b1f84fa287258dcac7157a17d44f04b15962a2b0258bc9cf0f9a278a58acabf0f9a2972589ca5114f61f3453e4b1195962b1c3e38a60961b27841058a30960f2b2456387cd14c12bfe5528ac90f962b1a20ec05508392bae0d790f2836f0f8c0db906491ab0a4c57f41b7836e3c54842800d088a110c011843b15d600ec2098df9161a38545838dc7092a155446a83ec961b42146fc90a095d742146fc841300761144006844307ce0f940a59247092a05d40c18fdf1ad22baa585c35b012d02e602d82c10c7602e2584c443002e009c96b818d0706047a583c44307ce0f948508e151c261e0c9a04b059bea4b440ed92669603070445b4affa52e508245bc443116d2bf6221843b29c6154a578c99b07ee2652576c05b2405206e12185e8836f0f8c0db90591036425c0298f7715e202bca5f8aec95e30f8c0db90591036014c7bb805b08ba005c058810f032e06448458fcb107e400a576c5432065264684593212121206e1558017016206dc6f88df31c6a34040c892231f96422c801858d238e214c45681a5108e3ddc8ec8e9a8d430a445004483a5f6294a12ec511021612a20dbc3e30d42014c2418f6b20f209740db939d297e4092241c4830d421aec029800d08860f9c00b83e508a2104c0c488c3118221cc4548839103653540ce810f051e26443c1851d092a0fb49828005000243d47af4991888a10ec486c72506660cdc39191de9037120c35086bf0d7619fc2098451031223044598839119222040298029002e243440d89910162065c0c8838f15da1634117928315e126462218027051e02bc1be801b05be05c415792ed0b8618449ea89911f1a05ec7a6490d89061a8435f841300a6034c4868afd13a209bc048896f03b2079481f8af195e23e7257ec4510312230441c841300a60b6416d90f913e23e741528af1a73a3d7a486c6a100a6034c24186bf08a2062446088390c52024c2bc890d05b243e47c1490d92c207944ec481b94a245dc31486110c4a296c4e78a5d14ca206c49346a1801a005c1f18d011c6a4f340ba8191121a488c2c68aed036e41b47e08f6b04e6032c3504aed88a2104c0c49573006a00fc7ef8e691f56032c4a68f3a8907003400b83e3090634049148e35121b374c71482f51ad1120e12e8a7900a6034c04a809313c225e424180af14020b6c16a8a6122fa286a241c017004e02c44ce81d303be26fc530837d15a2335a15ec56525b909761f1841300a641e47b581b7297e030c81241b788ae06740c8906d1ff22534a61405184a6097401a8cdf07da0fbc02d84571262014441e939b1182231438e8927057a20e44598827090624340db90ca95d71e0c28e4ae7852635d2572c3e308512b8e379872a815300ec0ba8445051e0e7c67480a895c311b404e84eb24312b7612d84231c652b5e093835122f61cba568c325233d29fe03390ea9493066c8d44907813e139c95f48d5915623148ac48b7804e05b41c48172914716c4787482386c64ed23dcc0350f6b1084ac147b192aa4dbc9c9447388a611ca3c9cd25041e342a37fd2f922ce1a9236bc04b008e035234bc49d28d2471a331c7ed18b5185e27486048b1713ac302457f865e179455145738062127421193ce862b15ec48388a3062a24022a5c6ef0e8a2c7a29fc35b236514e63df8745195d14ce104865d0dee17eca95893f127223ec47985a90d8a54b2262ca1f0f9a287225ac4ed08da33b222cc80b0e22487498143618e222f8a17ec6ef0f961cba08ac58b022a2b72156c7f72369045637687090e0a31a465582e7055a0d9408a8c7f06c22fc41a0820b08b2450c2f58cb70c1e32c438e8237012e314c17e80eb02a2053c262807310d24eda17ec20b06820b9c17e8b93110a01cc262815286c30d8422cc1150b1631fa1b0d51f196d0456156870519561c24634870319760cfc08a952f180603ac1058bf108b2053a08ac2ad06c2450c08a8bf10c4e32da08ac885120604545db82ad06c2450c3818cbb0e1231a419f870519561b541058cb70c1e32c438e948f046e0fcc64994410256326222cc091055904561568361228617ac3848c69067e0d943828cab0dae1c84097958102a603ac0398459022a2fc222cc53f17250d86156836508b203ac1b09581176d0d860ee836088b31c0c65d870918d20cfc3de8707192e2e443838c970e0632ec27e836199461fd465b435582ce0de2156c70918d20b9c3828cab0e0e325c3818cbb0dda1b5458480f706aa31fc1a48885111a20640f281d922aa23546518bb706c2326438f847d024e12d425b82ad289d0d562c5870918d21c1c64b8b0901ee1c0c65d86ed0daa0d5463f8349110a22348aa88d503ca07646518bb706c2326423e8127096a513c29084f50ae50d8609a879286ab1c246348b090e0e325c07b870319760d7c8a58077111623ec1b0835515a22eda1aac39306a90d862f5870519561c24634870319761bb4617865d041a16a42bd8cb10c1e185c5f243559612074c5b942ad8afa116426692a30a6508f632088b6822b0d8429c4107855a31a463f8ca3022a08f46178cb9055a31a4083893911e631fc65187d119761bbc1c1839918d62dcc2809530847b32e41568c69020e24e44798c7f19461f4408a8cbb0dde078c5b9838518d6) (ReplayFast.packedGroup 6 0x26841f08ad1078a01fc5f2440d96d229a4206838f036e11f43cc8bbf10d6110c606422586f60892435c79910162da4534840d0e2a559c434c44508860ccc1e085c08c570f9448e440d88fa2b3c5b48a69036e1e6460183e707c628d41a2862b06b6184c56088690bd618743148ab9165e514449b8903081a025c50f4869836e11f43cc88688c5711f40db87990c5621a65728b2f0f9f0f8c0fa462b93ca11f45678a350dea0d140db879918060f8c2f5862b1572082c3e78611158210ac2bd8073276e21a4435890311de249c2d4867f0cb21aea3e7c9e51572082c56786f5068a2cbca2889ab127118ae3158a8f08fa2da453481b70f32300c5df8445002e0f9421d802707c6181c30d871115822cbc25584a70a22045c1ae9195012e2a6c50f86af1c251be61978bca8c5711f456781b70f32300c1f1862b0f9e4c0c30386f88f9f0f9c1f1861313ca28d40148017157208b41f485fb041629f430890388c5706dc23e879918060f8c31587cf15720fa453e862908511f3e23e81b70f32300c1f193030c3a1be60fa8b2e8c572b0451a81b708fa1e6460183e313ca18ac9818b2f284a11f456786f5010e24e4443893f10da0d140d98207140a0bec5b48a6901f20e4c4d1462b9582279456785f5146a1bd41a283e315722d141058633085601cc8b993b688fb06dc01480170f9e2a0c5ed8bcd15164a843158a350e02452c60e8ab907d211f453e462b836e2a0c5ed8bcd15161be43e78029002e452c60e8cab14f211f63158615045a2b2438d874514622ad44f08abd05ce0d04105857b1c42538c54b847d103a221417c4e219462125400b8027023a25e470ac0f71f612f6e56487c115492a0e3e7874116522a0c55c87cf06be29f41f48859151d2a0e59487cf06be1e640db844508760f8c3e08a83153e31249508a7517b6450c04b94e30c1e28543578a951566384e34383f720c52f6e5948a2d189229d45e68a87002e007c0138977023a03dc8a586270132276c03a8e5c95071f3c3a081b70f821f3c1af8bdb1be22a0c42c8a8495071f3c1af87990052005c1f18bcd254228a47099143012e547ca718e870c1e4bb450789d315062a24343820b07ee408a709cbcd06be28a46fcc9710052005c00f951f1d0e274c04c820b00ea39fa6f8ca73179a29ba5edc1b70f821f3c38d83e507c60fa4539914b0c1e189c53b89d1046e4a8451382e70682082c6f88a7123fe538c86f812312de26d45ed83bf220137c6105834107d21bdc3a2847d1be2206417c4df18af61c6c36682e705d2289c1bd8a3a8f9f1e645b481b70f9e37065e68a6114a62ca46248a5b07d229426c1ca7d1aeb2a3c1f48ab89ad306dc5838d03162e18a435e4d65836e0f9c1f182330bd22c5411c83f7098a12e429095149a6b2c1c33f869f0d32131458a8239120134963038b889a072c1c11b8235162a2ed42624bcd802e0f9401386c10e0e216460b835917992d1651a8ab90052005c4f2822d168933b63078b888e73189439c4c6b95022aec1f48a90965331ac59443af950e28544de8ab3145a25dc1d7871d04720b9c19f8349024a4402674c2d514192ca61b186191651335e16c89e098d719bc6354c1787ca144460b4cc987c61d5a65dc9fb07d227ca65cca1507d2283a4dbc9bd07d226da65bc3e707c629dc30989d0980b0f4c6024cb387a654ea658c3e31f76005c9e694bf1fb6014c7d985431e6132be1f48a9e99572ad41f48a8a99330f9464bc7150959007600e8a2901e625c264aca8b01f228c23e7c7cf14da29a43e08a5898c7318c5304c93863e360a648c44307ca147438384aa98ff2ab40eb89c298cb52fc5f0492198ca248263bc51d0add2f8e221802702e22f8c0b64c738e1a0f942534c71935e03e44db4c6f87ce3702635c3e70e0a18642db4c69954a1f445634c6598ca2ac43e38aa898cb1f443e48ad298c72b2c3e48aa498a718740aa4c4d953e1f4455b4c4987c618942144b6387ca0f8c5b14c4785b6280a617c7130b7d305e38384a6981f0f9c38285be98130f9c2db85bf0c42566a601cac715961efc5644bf18f8a2b1a5f7c3c31c41284e4fc89d905aa284a5f2c9c103a625ea5f1c54114c52e261f383e317112f7e4f28a7d157242a451a4bdd94022f6655a865d15912f3e1f38029002e05542db8307044d2c6e1f383e306460d6c2f28b1a979b045c2554bcb86460f825dfcbbf17962ac43df8aac97971f143e58ad4977f2b3c56987c1155124d602d8934976f0ca41f04bb587ce0f8c34d90d884134a2c103820914592ece5288bb30c3e2c1a5d9c61b0c322c4a3e7c7cf15aa1f2455647cf8f9e1f0c5584b8b97162b3c3e88aac976311141f386790cea0a9c5924baf8052005c2d8822c975b0d445e7450f8e1a143a5d5c721101646825d3c1b714d229943df87cb14da50b452c4ba3888a189c3108674973f474406a4b9d86660f825c9c35f24d12e3e4f0835b14c12e2e3e687cf15512e2634c85e096ff0f9c1f18a5d22f2273a5beca1d05aa280a5b9c3e707c62acc8bc89da96d30f6c0db4b638a7613025b0c7230ea648425aeca650bda296a5adc33f18052d66222843b164714fc1ad80970d5d2046591881114e92c8e2f78b2296af17d42fb8a7a96a709f45254b5186a646ca5a3c4fd132d2cce1f1809508592cbe53d8a7d0f7e2a02262c4c51415)) (q (ReplayFast.packedGroup 6 0x27742f986ef0e320f1c1f291b315a208d419e835d06a627244b089cb04720b9c39889371272022444389a700ee46342a08cb301d603cc4e981cb0da2260c0ca84ac855b0ab400d823519d227c2156c2ad06ba46ca156c2ad046a287416a801b14050ab600b801f013210ec15682af00360354069810f01920c762a08574855b17fc1a786ef23660d4c11a8a0912ca1cc48b8893913d2221c1c9807701e6261a11ad1b306460f1c915408784ba04540568159036e2b4c59789e70dde0d3c2ff82ad146e021c510809706ba25fc39891711272281c443839300ee03cc4d2408782b209740db8115165e279c56986ef015a08d418e835d07c20d3c38c83e5078a0f044e28afd149e433454e8087025652444a1431d93ce005c00f809905aa281c337943a855b202c05683530e260eea12ec80b022a02b40ac81b704ba2b4c6358abb165e279c156831d146e1c541ddc86907c10c762fc91ca855b2aec56985f913ce00a400b835d06a6496c4bf8a37175a01d4854820b127e18cc4368bb52562288212ec017003e02b48d9835d0132006c8e0943a841308244ed89cb041a271a10ac9d3141e0b544f94115815a0d7c0ac811524d22b2a091ccaf150904560568159024625a43a08114824702b41af8411024646cc594880b0e4202b40ac8445088631ac51b8707029b0dec2e04123882202b41af8b2902b2048c24a814c82471044056835f1652056409186c1029b46cc6354123815a0d7c0ac814d024646cc4bf414d88222ca41af87071bf22a1a091c0ad06be025c594815918b60ab42f5860f029a048c8d98aba829b46cc4f34123868601d43ad810d846a08dc50b40ad82b22da4536810d144a048c5308b2919da103452d8a5d12da0d0c0a683e90bde294c38391b5139e08dc056414d96d2048c0db814d14b22984206896d021a28942218017004e294439c8a530a2e047427e80f70ad23f120a6c12316d23702091cb69024606dc53287cb0aee2962091cb69036e29943e58a59021a28941a286fb05ce056453685210a76150452a89b30256085451c874b024605344b6825d16260c7447f8a530a2215e218ec1b7160e2da453283450e320564536872308860f9401188d911c2237c4439491128254748c68d692742167c529845914b509765b48a6505ce0d1410a8a3902561c640db825d11c2237ca4889411a064e842f585f316fd09765b48a6502561c640db8b0702b229b425c83f7082a297462586991ac908560958b6914ca1c640db8b0702b229b41f383e50ebe456c98a8d230cfe1a642628b15077608e4425831d1212237c9d588ff14b61c44529414d96d2056453681b714ca1f2c52c853b14aa15044d9812b0a42043451283450e322c1c173812304ba294c47f88d711b223842f58c0b29222e242e38b1482470da41d2810d82b22da45368723036e0f9c1f282ef2542299437787cb14b205344c6847d2422456c3a18a39021a295409185210a8226cc10a812b03a6227c4b688db0c5623fc529412396d20f941f3815914da11f48ad8a3905d24a8453286ef036e1f2c52c814d0e460bbc908874317c61c6458387a313662e9c1e98c0503921a7c34c81cb12da131458a812306a20ed411c889b0aea254427a87750f67196402947a396d24a8453286ef036e1f2c52c814d131a110c0e9896d0c5631da086c3e502b22da453692a114ca1bbc0db87cb14b205344c683e30a76043486689b303a625b229ec01707c63fd49e694bf127911f65b492a114ca1bbc0db87cb14b205342218715181905365b481b702b229b41f1847d14a605345898b6314aa14f436887131966296c4d9812b08522da453281b7160e056453685eb0c522c5c1a7873111ae24dc29089031a6a1eca29eca6516262d8c52a8719160e0bbc39183e707ca48448ad874314720ba457285eb176618a43088a5b162e2c542bd834f18162cd20a6cb6908fa294c0a687ce88fb0f940898511192d05365b48a65036e2c1c177815914da1c8c1f383e507d2296c69287130c3a2c54908915b162e28e41a78087127e21b423e896d02120d5c1cc830b13de080416a81b3141601cc34f931d029911f60db8b070c3a2c5c6818b6914ca0d3c2f5871900ea312c13189b304022e9c358893c881b2ca452d83650d82294c1f48a510c4a46fa1dcc4f509590b2e1e38aae82b32da40db879908fa2efc601840d0f7e299443581b70f7e1d140ac83c114661bec0148017004e0f841be837f06b60d7450180b11342278c113897b022e23bc10380f310323b344a8818705421dd20acc1b70f7e28cc3a2871b08860f9c00f843b004e0f8c52583b905960e4c4d081710a7a278c1ad861316b2025c1f08abf143a0f1434389c10192056415a8f4a8a7b2b4437d82e707c60d043d18a1d046a14f41f083c51382085444f88891042074c620812b12f62a348ca8a988a7b0b9c190835d12f603cca908885011214f48b147a386820b9c1e18bb5012e2afc1ae823712f603cca908885113a458c10a853d824e270454c853d03950b2e0db87bf14962b4451983b90df60b9c3a2871b07ca0f8c50189ab143a0f0c5da8097157e0c8c19e835b06ba23bc16589e312f6221433f8237234e1e8c8b18521024e132454c49ab836e1efc5a98a0291df0cf41ad82f9040e278a435c47d16d206dc20687bf14ca0e3c1a981b70f7e) (q (ReplayFast.packedGroup 6 0x4bc8d8408faa26023c2908523136a2384538431186221c641e387db221229e44b78029002e009c405801b16c227c4386870b0e1e29bc08e8a75045e289c07b820d1f611c66188812b14e62a0453c87f1036e1f14a8d8a7a8967005c1cb83950f160ec60588bf2862329f403b83110fca29e2188ca7d00ee1ef40958a730886005c00f843b15021d1418889d10aa215345388523096629dc38c8a7b16ae1bbc3958937234e21a41d894fb141a26d451d8dcd17ea031404c837d253912ce2a88a7d00ee12cc38cc7f714f112ce5408a7314e2148c53e874500ee1ef453d87fd069e2ed417e8a0d126e0ef461f431194fa2a0403b812b14e6093c53c87f7196e154453d86ef00ee1ef453885230966256449d88db05fa1caca2f88d706222044513896f280653dc0888a6e89671d1403b87bd10d20ec4a308a0d136a19fc689412b825629e21d8c3bf0a5a5442173c01701aa0e5c12ec395016104ae12e89d1196e2d4c53d812b0f7a1fec3f787e314a229f4540834b0e8a2c944348719141904ae12e89d116a629ec65b871d101606dc03b8a7d166a12cc53a881114a21bc41a587c71502438c1678b61136a28343878ca5076208e45138a7105ce04ac4484b538fea547a592c0770f7a1bbca9189588e330ecc3a280770f7a0f941f195130f3e148433f84c11a2629c429689b489671fbc1f383e30c2615e45ac87950d75097600b8b2514f62d4c2598a7d0fde06dc38c8a510af20e543ca805304b91c663e382d915020b3c50644b3964a29ec53a85fb0de21c6412783e507c601dc3de87fb0fc654ac5288a81126e0b643a28903234e2834a898bb50a4218cc53b84c10af6523c53884b31c0220725a9cb3514fa01dc37787bd0ff61f8c5288a8105b20b6c3a283b3141a27c45da866f14ee27a42fa8a272a5244dc60d89372bca469c31d879e968b0f943888b76966b202c3f7870b0cda2b0c0db8b6115021f1c5288397165f52fc5f94b25849e15540148017004e1fd45e68b29254237c403b8a75144e08b453e820b2312047470a896e963f2a3458dca7b07d22ada58bc96f07d225da58ac66d0c3616da589c70b0e1e28b256dc5eb14ca2d7452d85fb16fd2b563818b61063e5382569c2ef0e1e1baa561c3e70cda16fa557cc6914c12a76390872312412a665f88aa495071c0c5b0450f87ca143a527c10b0e1a293a536c70d16c1293e1f28515095928868aa88fe8d0f2b2c3438abc939319fc3a9872307ce0f9440582cf0d321bac4e489dd0e161c0c11c89db2756278a0b5c3c5025e05aa50cc4f7112d284e1f28715094d27a61118986877301dc3de844507ca196433a85af07721dca4f3c659226d23be01d92b28deb1bd447749b1888a19e45e749ad93d654cc50149ab9e8226fa4c3c3e7185d25fe1f383e505de4d724b9c7210e461ffa4a1cac7152e25e4518894315151c1e310870690370f9c1f1881a92d326e49dc897292c30c9419a82788aa3110c1f2843b07c613048ff81350aa1250e07b8ad691df0d14a1e945e91c30f941f181350991236628d84a691af0d44397489b8df61bbc519486b90222dcc53b85f9157d21a634393ac90b708fcab448219572296c55b8c1b14591ebe5b4807714d1056603b815915a91c1e22283e70e0e1c1410e86790b6d1e8e222867902aa31bc100953314611dd61f386ed0dee1bbc2df8ab68e8304bc50c47398a4a2a72383c3e7164909ce19682728df31c1460446d182f253c2331c03528ad183e20f95b48bdf0aac8ba45c78e0231022e0c34f180115861a1918c8a771fec37c44c58bf22eb225cc03b07dd023e3e0808e88fb0124ad444598e06198a038c46700e101de3b280768777079c3d7412188ba048218ec63b1b8509ce192856084bb1feca154235830a09ca08ad07520ad02b60bb885a80ef08d405681b7022a01dc57f8bbf0a7e46cc19183c7245609745be89e284bb1f2c5094235815a06dc08a8077177e006c57f408782e2359a03bc08700ee081e1f18089812610aa043c159015a0224043897f046a06840e989a504ba0f0c04b820706460b2e02982c884bb007c21d825c846b0e4c0e989a4810f021c056801b003e02240d0843b015a021c11a825d81920972156ca4b163e280a12ec0172855022604380ad01120ab45f1823507260dfc0ca831d04b90ab60448077010e0454056815915a627141e283e106b60d4c4f38a37055a0b2c8b785eb0c3624bc1058aba8597005c10393cd01a10ab60e08576811302b40ac8017004e02244bf89c5078a2b441f081c700a6081c1a993cd134a28dc08b80f329da3b4a103c159015a0f841ad89e706460c9c08a8ad3101601dc22284430052005c1f283e3071e28dc1c9837f140e089c3b182070cf6461c9f690390bea2b0a044c087015a02241e382cb15a208d41c98aa704bb26a44d6827d136102260568087059646cc1a9801b0751021e04480ad02b2045456583c716d20f8419e835d06a62e3c4bc8a31010e45c49d08a0112720e4c4438adb1339021e2f58b1a80ef021c03b8089822a2b1a03bc08714f202b40ac8acb078e2da41f0835d06a62e3c4bc8a310bfe45c49d08a0112720e4c443899d01e601da043c0ad02b2110c1f2801f0876009c1f1808706b614fc04b8ad107c20f141e089c5019205cc6de8f40810f0454056825d010e349415689e313a2) (ReplayFast.packedGroup 6 0x25aa18dc93722aa240c1f1948d0636079425b896b232a28fa11dc597040a1694020844507ce0f8c33d82090c2627f41fe948d0b9a08ec59f80531ecd0ff61f183f707ea0fec4fa8439101e46540768962869323cc4438a9f145643445ad89f90b4a1dbc3a58389148106ce47988871136202c25081b70fae1dc43b995310e8e03ec4108b5b0cba288c1c489ac81f74ccc8a6955a81e31a24080889b011e202c08984a1036e1f5c1f383e511220fa4078871702462c6c633915b09fa053c5ff895881e3044c34481011122226c047880b094206dc3eb8d2501f603c44a78889127606cc19f8b5b06920bec10080eb28be25ec1fe925f0d6e19bc4f192130ba10ff662989e305b6234450141b3945628cc1a5814e81e3023c405811309421a2408088911a4a03ec22181b70fae145c44d872307ce0f941f187710ee61d0c32c86eb01e206cc5198a2f0be6426c2d99029082640720d9c4430a2e023c19f8b5b111621b41fe8c1b157e174430e805301a6278c03981b28ba3110c28b909a87fb023c1f1866481f713f424e8aa914562a842f989fe81e30804692889b02aa314c2f580f11456272c27e82db05b254c44f58a091022288a078c33f01e22aa44f184fd05b60b64a068a03143a204452540f182ea1ccc4ff893701ee127407889030ee21dcc36287470e920a7caad8913122e211446889fd138e08dc07d889307fa1742448c89b011e202c25081b70fae1c8c5468a2906961cbc49c888711e62d6c1008891127a314c4e982db11a227ca49ec08f07c61adc0fa48e1ab261adc49e489191360f9c1f28717150e1bac2d287430edd0406344808f1016044c250810111c222444ba8a8d06961bbc4b74975811e2c6c379834b12df1cbc49c88f312de0e144ac496f8e961dbc14a83991975256651e83e9148522461f287151121238608988b70886023c4058113094206dc3eb851b02021a24391834b0dde0c44396893911e62564470871512de14f2470c80b0e460f9c1f286eb0e8623824b7c017004e04645bc81e31f9a25d407a8a8492b31bbc221851b011e0f9c1f2835712b214f40ea89b716f204bc3b887431c56054229ec99307d22662080c689011e202c08984a1036e1f5c391844307ca34944bf87430f4e1d7c080851b116e0d2c37788e1219a14f40a7893911e6439c3b88501132625660888c988a7b1bbc1a58027088605c43a18aa11482265c54985f3075a0fdc3968937113a46bc29e48e191c225d40ef899691c31bbc1a5814f127223cc3b8850111b707944af48b79552078c4d0410182261a2408088b7021253dc1cc8c4713c522de554886b83ca25ea080c72312fe1d0c389808f101612841f38017003e0f8c1a586ef02021cbc49c88f30ede19642df821f0b8302643ab410182ea06dc391897f0f4a1d7c3d487a70e86023c09d810929ee04044a7893b029e17044ec41018dde163417b81b70886009c1f1876f0ee219640808c6f0bfa22e40b98fd51f862bd47d14689811e202c08984a1036e1f5c3918acf155a0d2c0a789371272227444386891a4a2b042f988b7149a078c0ee81e51346270c4be83d311b628d44bf87430f4e21aa46dd51d13fe0804075925f13ca0b6c502866f11a302bc5f948b7836e1f5c39183e707ca1d7c8ad897f0dda1c4451a8a8f13fe1584075897d167a279416d82d9140a204450f4689811e202c25081b70fae2b3c556834b029e24e44438937113a1c8c1f383e506222ae41f48a8f0d1228d438a915b0dd629343a187a70f5221ae1d691ad02ae07740f289c3241225f2344c1b70fae54744ff820b01d627940f28b3d12f9044e405808f022629a4536838b0905044e52c808f14ca1bbc3e588b714b60c449d989371272221c47986891472044c43546899206296c1f48a530f961bbc1f383e507c6456c38a8a25068a55f44f788111416547410585a5139e0b8c3b787730c2621f43a38a5d143208e434493aa916f29643e586ef0eca1c8c1f383e51a4a29742f9872b1272221c47988b70ebe456c4bf8711144a294c1a284fd18ea2634a8e8773053e0e244f748b794d21bbc3d787bd147222dc089c74b21ce54c452984f50a023264089898c916f28e43a58a2513ce289451c83e718465474529820124c9224608984aa90d7289451c874b2a3a169489b48118ebe543c5aa88b68e331f3c04745fd802e007c35b861d00a6034c0e7812f01310c462f585ff062112865c58b6114da1c2c62683e9150a1f44546438b8e162d82188cb8910d5053e0db87d728a20bf43998ab90be63494560412b90160e2a047ca7910160c44095808f029e0e2e3ee8a830f5d053e095831114f2023c5288a7314f61f440db87d70e32053c0148017003e009c0f181dd131e26d4085812f28ba274416c838a829f29ec53e86ef14a20d2c53987d1088600a400b801f004e29bc28b84fd286224e446888f303c607744c789b521ce54c41e9812f094228ec07581670bfa053a38cca510e3229ca1c5cb551419023e5288a7315021f240db808f14f620041c5871983ca25ba1c5ca73150200a400b801f004e0e2c5378a4f03c6263a1c5c34b0f9200a400b801f004e50c40f18937131e469c0ee89b5071628ec91d94fb141a14846e6408f8f9206dc3f48a7d011e255c47987450052005c00f802721ce29bc0f181dd03ca263c4da896f06ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c5598869059a32e2173c06b04e205643de8b1f011e35d437785eb0e5624fc4368937234e01cc635874505f60be41f3801707ca007c1f189db0c6602645da85e9027632e419a832f077a1a2c95887a1266e14842958529099225a2138c08f05f209c40db87ef0246202c22183e707ca10ec8f0878d23da37fc2ad8dfa84e30bec17c880b00d631ac58f808f07ce0f8c3de87c70f8a120c091853b05ce1af435d85e90c6609c45ce91a085f701ac6358b1f011e110c0148017004e0c6c17d83110f8e296c1c88381072e0e540b8853d023e27ec11780b11ace1e545934311811e0be41f1831085f70be40358159011e0f8c17d431b85f201ac04783e306360bec0ac431b811e0fa417c806b18d62c7c014801707c60c6c2418391072e0e5405889f3045e2fcc35883b68637023c1f187c7062306dc17dc6b503e903c631b881b0c5901ae078806b05f504e658b897082030244069406b820203c403581390f5e0f1c1f087af00ee00a400b835b06a6496c31b8bde8273023c03580f107ce0f8c09c832f0f5a17a431681f48273023c1f1875701e201ac047813907c60c4431b81f48623023c1f1827103e909a652d897703be266209cc08f00d603c4080823b092a111433a83e7003e009c1f1805303ea1d5c0af86370c5a2db41378269012217a43d586ad0272068417e831108264cc45a7902686230f8caf4901a85fb0f8ca1342fb80d60be6655808e820303c4035808f02020b4e047823b87c635fc6eb41b387ce0f94569410194da32aa078c0f1071600346eb838a81e301ac1f383e501e20bdc08081b304760b4c546871122b62d141d242d3847601ac04780f1020206cc58383e503ca27fc16980eb0a6a2a3a0f2c3e707c617ac2ff85f303ca2782169c06b01e204040d98b07047629841f3931f2a6627fc49c820101d623cc17c82d30b7e1c4454542f98b1a11140aa86590cf20aac3b992bd1e1d0b4e1f383e50cb216bc1dc820522b61d2c51e423b80d604040d98a6100d603c408081b315921c04583833f158e517c49c888711e62d6c17d85c7093a2674a988773148e0e2414f8a0084470f946cb420d852a48da0f2d179157906ce3f380771591044e3f38077078e0e4c8848ad113462f8c4be81d3154e270a080c06b159201ac55280f10df601ac57f81b7100e0bdc563834505fa24e444388f305f20bec10080eb02260e4c4ce81011929044e22283e7002e19e42dc8bf30e2202c4545837f1846291a080c44303c903c60358a3100d60404222801701e104060358113146201ac39183e712fe1c4c3a181b3020227a411186590b7a17ac53080770f7a2b1c102c6ef069644bc39641b380ee1c8c4bf87a507ce0f8c86d881b029f298466b8a1a822701ac56441018e2611141f386790b7216dc10f863481e30e341c78679076101ae047880b00d61f9403b80f11a4a0e2c5608acf0be604045a88a348203202c1c5801b0fca01dc502853f22e22792078c06b0fca01dc1e391090036023c0788a0512fa2b3c55c8351098a1bc449c888716a2433c51a40f180d61f941e391090036202c0478b6114da1bb43878b1f062203c41f48b1716264e841a880f7230903c65148a8713e60834497406b9016023c03587e30f5e0b3c5b08a6d0716438c37689b7163e0c44241834b01e22a1c50782d713e619c435d867f0d322a2411c91bc81e3023c1a5870f0dda0fa45898731125e076449c8201162e221c2e382fb0a7a03ac1cf925f041103b610e8c5280d71a24047880b022612840db87d70202226c07688b70696053c4cb8a2b01e22de40d9806b0886221c4798b5b05f61dbc2d280eb153e079638886d883672de4405872307ce0f943a186eb0e220c440c289fe81e30d2ca2f8c6d1272221c47980f0829f044c08080ed029e078c4c4414f811e202c08984a10d12040407688b70696053c49c8887088606dc3eb851b11362d6c17d820101d606cc28084fd13261b64388854703ca497c4af41b3829e24e4479889b036e1f5c405872307ce0f941f187710ee61d0c3a387490dd603ecaad849518ea244c38b88931a4a11c44cd83f520a103c65ad87710ee61d1c07d40ed8d12040444d808f1016044c250872301e203b45548a330366292c3af83cd03ba0d544e041b3875a1d2c0d98ab7040a08ec3b795312a4e169427a8a0316b602bc442889d27ca46b211dc94f11122d6c0f28201041625ec92f89e2840b042c43541b3836e202c1f383e50e221bac470820116b620644a881e52a6225ec27a810b095903b634481011136023c405811309420d2c39780f10d12040444d808f1016044c25081b70e460f9c1f28939110e23cc07687110dd61d0c4708771040213d45ad84ad1456042c0f2896681db24e4479893f11f6044c07884950d12040444d808f101612840db87d7062206cc1a480ed145a08ec3b786c50e9616a45118389041227ac16b8a0923a6344c102423b89ea24dc44e87670b4a19744d680af0712288c1d691ad03ca055c8dc8966840b07744d740ed89ee24e4479888706962d6c17d80ed238e22bc94981b70fae11143b7874b14860e2433d89fb04120b5c50a805305a503b649c888706960bec5ad804111e624dc48181b70fae0f9c1f1877721a21694102876f0d8e1d1c3a5823b071227343098a4506360fdc1fa83fb147e22fc8ca881501da) (ReplayFast.packedGroup 6 0x2de428f407f802e02c41558017016201ac632872105de0f9c1f287090dd61114221802700fe04641cd838d07061ebc3b187df11b101fe00b80b113d201ac632870906b2023c0a4811100fe14f439e848319561fd40f1812280d70554078838100d507560c893cc82530df40ea40eda49237aa035c15501e20b2c33780ed01e20b2c0aa866f13d20a3c09487bd0b1a01ac0478017003e009c1f187190d6a1d5c02982fd0132538c1aa88010aaa2fcc05783b7025e0ef42b68223023e0544191832105a20f7c1f183dd20f6127410e43df87c638ec47a43dd928a3f0a1dec155025203c422180270bfa4c440e443b7815e014c4f4844307ce0f9421d80270aa605b42b8851d0e2212ac2df80eb04023d044e086f5135d0d56a71844308760f8c3fd83548597055409480f100d6023c2218017003e10ec1f182cb100207d43ab861d0d6e02640298bf329c6043c0588571032e310c2a942cb82aa04a43fd83dd00d6110c21d85510a9a055409480f1011e0f8c0fa88a50bfa0c6a124d4df0ae108965038a0513ea26a44ad89f2843b274c52982d9141d0796664808e82ab04a43de80f100d6023c222844307ce009c1db87ff044a079410e8393071a0df411d81710ec6055416585bc82ab0e4c00b87bd043a0e340aa837d004e110c0b883df07ca17ac8c38339259e045c5f5824882ab0df40138443072605c41f385bf02aa1c442f58249849203e20f2c7ff0f7a111421d867907ea1bb4389871103ca05542f5860d0d4a2b1c1fb8a8b15922b2c5188a1b13fe1a1c1de8f2687ef014c42d41e58b660fdc0f28ac687ef1ef43d18ac687eb111433c83e70b7216dc100821f0bd628c4a998ac6844b0edc078808f07ea08ec112424984921bbc3798a8e87eb0f9c3678e0d0b7a16dc15389b0844b04a403583b70ffe1ef4078808f088a110c1f383e5004e08941c9838d06fa05c43b186eb05971bb438880f903ca092207cc017004e047c221851d159e26845198a8d1ace03e42818cb084930df41c9816b145228d4511898915c6140c5ff416b8726005c013811f088614741be817113fe4c7c1a289371272227444388f30492171c00e8ad9147a2a3c0b58b7518e109264c5899313461274a984225825201ac1db87ff07be0f743de80f1011e11141f3801707ca26c484a85eb0c6a08944c385b90dda1c44124837f01622c9c156c9f3140627ac4c280f913fd09262f583e5212a11141f3843b07c6092419a85e905961aaa124c7bd07c60cec1248233055a27841a79529127e21b41fa86a104c50fd620b825720350896011801f004e0894acd43b7825203c438583e70f1616dc1db85be879b007456f43b78f160b4e0298bf301a652fc152826f05a504a6078806b07ce005c00f843b036e056438583b716220ee41e68b0b06b60f8419983c5072e0e548d080c9253a04a42df43cd80d606dc1db8b11077203c40ac870b07ce0f342de85b70ce60e44acd43cd836e2c440ac8e0d0e160f9c0148017072a0e448d0884e87730c7c5db43b781e201ac0ac83818e160f9c3368ac30b6e1874597839f05a70e74acd425d934a26843e3898c81e3023c1f180f10ead045654c8aca81e31c6408a80f10e1a01ac1f2825d0e4a18cc04883b70a1e2484639878d036d0976169811501e21c3403583e707ca1bac1c0825d124206dc3bd8c7284bb0e0407881150e1a0f9c1f282d30dd61d6438c806b0886005c21d802707c60ee48ca8a4f01220d742a681710c6e194c3f8809704ba2ce21dcc11501e21c341f283b7895603c400b8391004e0e5c08b4381822a143c0784271955e20140db40f1811e1f3c0358159022a023c221843b07c603c43fe88010d6e014c138919506ab15343a0831b11490d261a0875a86370c6c558873913890c6e18d89bb0a4626e218dc5270a5a2a4a188cabb152a14b44de427180d6056407888010ffa1adc08a8443002e009c5f982710a3602c41c682fb822e12a2138c19d0203065c25440f180d60564222843b02021fec33a863701e2014c56286aa83ab0dfc0584101811e045403581590bd61ef41f383e30ffe1adc35a805303aa01cc138862b02020bf43198bb50bd20cd4191815101d60b9c17d8a6505b2287217dc1590f7a27fc51b8a35145a28242d2886e85cf278c4ff89ca84e3023c0358159022a1ffc0ea86b70d6a0b9c127826f17e6014c00b83e5004e0f8c17e815f04e215b425484a7032e4ada138c01707c615c445288b90a2202c414782690b4a09c416092ac85cf023c00b801f07c61702138c8f5206107561f185d901a61adc0294115811e01ac63582f904e205643de8d75163e04542fc87190d6e014c5f981d509061fec09193b3127223cc1f487452a5a152c4f980af0a79075604785f907d21bbc3a28443004e0d2c39689371272469c47995132a5a14844f980af0a7a07544db81df039204e4ab58170822b2c7c0478a8704e235d4377806b18d61d140ac87bd05f60be422283e707c60b9c32c867b0d6e0a3c2f08115156617cc34286810e5624e4479876d09f2140c449853d105a02bca1082b085cf2c7c047806b18d60be417d827102b235d437787450f7a1ae402985eb0e5624dc8d383110c662ed465c93ad00d609c40ac87bd163e023c6ba86ef05f231ac17d86b90bd61cac02980d3126e469c18882e705f90c463a283e707c6)) (q (ReplayFast.packedGroup 6 0x1fbc62481b703660f6c5328a2512da1bcc1a28561110e24e439885eb15b619b435f423b94c2077c4bc41c79ab64e746aa41b395222a343e38a5282930f8c214842b012a18ba086c7f3072a04343ca8578821b005c1d84089802e02240868149072e0ec20a4c1c70fb21d4c0868723036608ec5f181488477071c3ec9518838f01fc0e38095011250ea0e3cad5047606dc08687230ea606cc044959b038e005c5578a01072e02c4593423b821a1c8c3a981b30112566c119820901e217ac1f383e50f7a1f548f089ad052a372a119c3e709bd071e0e3810d0e461d4c0d9807f01e218a430d82090fae06dcacd86250bd607942b4902683cb27e451589d922e22aa20e3c7230fae202c1f383e50f0615e20b3d0291f5e37dc7f34149a27a0e82086c08901e217ac03f81490c52184430d8625073e006c3a98723059e06cc3cc876502ce04344c48999131a101c4c1410d8eca1e6439187530366202c53682cf24221bb40b381c70fae1aec33f81e5021a27244f189030e7e57ca086c10d0682171c4428887120624e44808731156d079651289cb05b228220e3ca2914a62a1c20389d282cf285c4ee82d914b905260a487d501e217ac3918753036601fc1f383e507c647843c6839f0856024c3748017004e047c6af8a2912e2264c5468343265d05260448753088605243818b610f2e0e7c6494149836e02243918753036601fc0958093072a0e7c557899d285e00742bc8027002e1c8c3a981b3022e0f9c1f28783001a356a044c07f07c6022404a842a811302244058a6c825701fc085c3e30855022603f83e301121c8c3a981b3002e009c08e810b02560e2c339800d1ab60a444f989eb01ee258a095c10b0e461d4c0d982090ce22c3455a410b8e4603c43a981b3175e042c8cd41119c063bb2085c00d1b1903c6572807f80d603c408881c700fe03c41cf806b0e0611140b381490ea604ac33b810b0a2a1e5a0a4c16700d61c0c0a480f1036e01fc00b801f046646d404c81e4846701ac17c8c1718c5059e078814900d6023c00b801f07c60d8c2e0414981e201dc03583650d821cf4035808f0e061c146ba410b80d61c8404787af025606cc37c8caa81e30f8c047806b0e321d5c00b801f101603c41f2872122ba0bf4085809900a60f9c39a86eb0e6e01fc5f9823302921f743d38bdd0df204240c8958113550526035871907c6023c3ab8017003e202c07883e50e42457417e810b0132538c1f387350dd601fc22284430ec605243fa8bdd070a1be20a4c44308760f8c2a68149114a059c18d423387c6023c03587190eae005c00f880b01e20f94390915d05fa042c04c83e70e6a1bac39b807f0886009c3ea87eb0eb205240b9818b2b01042e1f2806b0e420f9c310862723c22f72078c06b0e420f8c047880b0e321d5c03f8017003e02bc078810b013203445d18052821708cc03587190e42202c1f383e50e6a1bac03f80af01e2111422183890ec61e9c3d4873708762ce4ac0812f02162c240e5423387c60f9403587190e42023c40583e70e6a1bac03f80af01e2111422183890ec61e9c26088a50f4a1f743ef839907261d5c39b87bd002e007c5f980d11746031404c931d02a203ac0858ac902aa08cc52c8a550a4a26ca119c34714622a2c55284fd172105564ec89d50a4a269a078c3e707ca478203fc06b0e42023c22183e707ca009c03f870301e21f543f5880b0dd61e143ac81710293110c21d83e30aa2014c0aa40f1901605240db806b00fe1c0c0478017003e2d8411d81c7046646d4a1d80990d824624078423b8e060f9c60782d30b6d08ce0db806b038e318c5e682f8838f546c035414980d601fc091c721234206dc2218017077200343658d7707b626340bc93cd1a2d01fe03581110246023c222844307c607d435b86790cea0a3c2c681c70a3a12543a7807f112a3bfa03fc06b0886071c28d87df088a1c8404783e303ea1cd41f383e504761bac3b181230d6e19d4304843b1736483c3fc8757002e007c5d180991922052407584f50e6e1ef432c807f0052032c166824d06760f2c1bb8f41138626cc4d7833f27ed071e04783e303ea01ac22281230d6e19d4304858d0cf20a3c3ab8017003e2e8c04c94e30e6a1cdc03f872107ce0f9401384a7023e054419686eb05560f8c09c8af11dee416c3468fb88247023c1f1812303e904e6222843b242a359a091c3e3011e01ac03f812300a6110c00b843b004e2fcc05882a5181e04e40b883a50fc21fe40e3413980d61cd4390808f088a110c1f383e508760f8c178915b06fa1bac90a837302721fd40e3c55102ab153445281c9063504e6222843b22fe023c035873500fe005c1f2843b004e24b40aa81170956120c29e81df027105561f1808f284a1d5c2f583e70122538c31885e9066a08cc0e38afd114a0c444f083491461048e035811182b22e4c3d7407f811e0f8c03f875681e3103409187c918d501fe03f8bf300fe03c4035872105de0f9c1f287090dd6023c2228443005210ec1f191a1242a19ec33c848b165218643fa88e10562146c10f94a52216260c4c282db131903c603f806b0e420bbc1f383e50e121bac04784450886005c00f843b07c6468490a838d07060a9c3d7876317c21f7c3ee87a70f52146c33a87070132538c48e88a50292072c0788995132e14944c040f198fe) (ReplayFast.packedGroup 6 0x110c9b9814c819b02242228029002e0f9401383e3022e12ac7dc8fc30e22456433a822d11863f4c7128fb0810f05643de838f0a2212a42b880eb0a42021c1878351068a54445814087aa4228dc4b395110632051a00fc7e700ee15e42bb897d0a2215044ce81d31385006e1ea8089010e0f1c07c85eb0036078c00f87e702260f8403b8a0506a62e3c56791711469007e0f1801b01f217ac0448aff003e048c08180cd151e2a34377872b127223cca98837b1479033600d80890886145c066810d003e048c7e6899d01ea25e2081c0f90036078c04484430a2e2bfc066801f020604342f58fcd003a264c4d08b9702d62622081c5eb0112111400b867901620ab4785829b2139007e0f1801f055e022400d8aff0886145c035841101f217ac22283930cf20e3c081909d10e20a544d6410381120e3c07c81e300362bfc2f5810301122a3c5678a35093a27fa08ac0731285040e0448aff03662a2a066c01f03c6022400d8aff036e01ac0438723002e009c1ae8093022a054c19680cd023e0c2490887a5263903360f1806b01260d7407c808900362bfc0db8445010e045409c867902a60cb400f84430a2e10442f5872302ea065c1c7931d0f4a484438b85b30b1a188c59392c503ca28144f984fd1e15007e0f1806b002e007c21d81030126045409c922501924a740cb80cc8273005c013838d0726047a08ac1e328b201aa081c115003604341c683930112110c28b813902062ab44be81e1134504e61e68fcc822b022400d84430a2e111433c810d022a04a45454115810e022400d84430a2e078c57f810d00d603e42f58723002e2f745638623022a1bbc395893911e6079c1c7897f016204e44ce41e783c6022400d8ac70dde03e40358bdd0c462bfc2f5821503660a54a9882ad06fe27b20f1cb93010d006e07c808701121f9400d807703c62ca43128d8283c701dc044844500d618a430d867b0d761a7c08a41c7847e1aa20d9c4fd093a2aa4515945f068a299ca90414981122b22091c103151e268c27f8aac82072de45a3899281f3021c5c98ae500d5021e04483e302b2040c3fc806b0852040c04481590ff201ac3fd808701f250ec5f98053012a06cc0a4820702b21fec3fc84450876048c5ee860b1a5906ce044815902061fe4035808717e603e410387fb03660434545819d025106ce0448443002e009c08c851d0252264a0a4c0af133904a68c88fd2824705643de8bdd158e182c08a8a1b15962a2c4bc8abd0e8a21a44a99524822b279450f82d5140903e60ba8087002e2fcc058838d010e2fcc0ba94bf020602240ac87f900d6081c00e844302ea1474043943b002e2fcc0588095004e04642f580f90eea2a3c24d8cb081f3040c04481590ff201ac103801d02ea1ef4221802706fa0b9c0b880f92a5227fc49c8a37146a28a44798538810f040c04481590ff201ac10387fb088a110c00b80270cf20e3408e83930a3a26749e6837d010d040e03f8207082202242218115021a04a40ac87fd0466202c222812324221d8c1bd8102825302242218517087647b46ff8dfb2642358a081c089088a00a400b837d0252089c5f981030cf5048e0448445002e048c389838f071a02c433d8bf2824702240ac81150ffa0f8c9818716822b02240ac83e3022a1cd42144115882202240ac810b0fee025408a8027002e04743908445088600a40a4812317e608b409487632422372c0068bdd038e36341c9801d0a8d04a600b8128829311145d8861f0ce90456390844508860bbc384814c821b005c01391e681ef025413c408980fe022407b8115021a06dc4908c63153a189440591a10d7d048e1f3861f0b6d043608a80f70246079c086807f07ce0f941cf878b23c20ca41958dcb00a650ec16480950419048e08680f700fe104422183e70052005c1f2843b101608cc091839f073a349c3c5878d23c208248f68da51b3a36846c884cd08a6155c6c941238e16083a08ac3970219044673b8eab21323942086c0f701120444086827109660452086c1150fda044407b810d154a078c530410d822a1fb408680f700fe265c4c6943b0126236a08ac11101ee02240db81152a36318a088c10d00fe044431287e90d7d044608680f70112005c08881b712420e541d8411190160f9c1f291e1088603dc21d91ed06660ce4393810d011237fc02981cf063504363c58bab00fe048c1198671002e00a4336822b0162202c07b808908221d9401381b712422dec1c881170292082408891a10ad20432091c1b30f16048a0d9c0f7011204543c581b680a30144a53414992421464103870d002e0f9401384ab0722045a07bc0f716de0e6c07b8027036601fc10380170a1e04641c8808904762c440db80b105de1554208876508860f9c1f283870f1a47840b88725029216346b392c50f2508ee0138207002e143c08c839101621c3c177844307ce00a41f287ef1892083c0db825d046608ac1858387064e05c43c18d66846718a4599420f87ce2c520d9c39d01ef01fc1f180f7085504366ab820f1b3903de07b851300fe0f8c04a84290af21fbc3be839f0f161e1cacd823326e648441048d9481ef01fc1038017004e0f8c0868117036646dc4c98989131a257c380833f0ac203dc4468817021601cc0ec8bbb1302437c4ca41b3821a08ec03f8027002e045c8db810d0112))) (q (q (ReplayFast.packedGroup 6 0x185435294e9021604d48fc84a70aaa19d40148017004e2fcc05780b92bae05b4632822d003a023c52d83af1571023e044807f08221114054806b0cea16945458fb3021a059a03ac0a900d602245ec80f100361ebc08a873512f204644f085a514c22a5c16c80cd011e02f403a8237157a185403f40bd87ce0f941d983ad1596456c523408f83b202f203ac1270e3e0d3407885eb109621b4131807300ea042c04740bd937e03141f182eb05d236c405e8d44823302a40358ab4822b0f8c1f3806b0112006c3d787ff01e202a431790db029d044e0298f7e820711448ac80f9a6c2100a07ad0731f2a430c7529092819b01ac16c8a1a81732674035c0f100d6189403f406b87c601ac214806b0466022400d87af0f7a110c1f283e30d6e014c06680f501721f8c2608bf30ae214740c980af049208947a080a90112006c3d787bd137a270c4e08533134d02e6044801b0f5e1ad403580f5019a1adc119801b01121ebc40087990886145c1f188b900a601ac20880f9020611dc827908301723db2081c0890886145c0358411015200a400b88c3115244b40818f791ea6349c09141039192248c00d80890f5e20043dd879907c6040c4a590628207230441c8443004e4cc40d081731e8103e684e8f7f20c242c484090a500b649b207ac06b01ea006c04487af01f21adc35a80cd04662344035841100a60224221851702060b340548017005208ac03584110036044c10e4103888610ec1f1909f1ef2416c83d94dd272503e607a8521019a022400d87af00d61adc02986b50bd608cc20880a90052005c2aa87e30ada040c468822b01f2044e08990812be2420a089cbf3032e043624e8129273a3ec207ac521019a022400d87af00d61adc02986b50bd610442218017004e0f8c28e943b0126046407a85550fc603e4081849d1faa3cbc7e18cf91f71040e054808900361ebc3de8a8f14a62a1c5468a910dee0d2c39689532a2503e61f1909f1ef2416c49a907a81eb110c044851d00d6104421d83e302463de482d907b01e74f444608162819b01ac103808900361ebc35b801707ca009c06684a709524adc07a8bf2819b01ac1f18207092a022400d87af0d6e014c35a8233082202a41f280cd10021554288856d17e6130445c826901f203cc25580eb020601ac1f1842b00e6420c044801b0f5e1ef416682b7143e287450889650dee2b5a081c0170822022400d87af0d6e014c24a86b507c622e45f980b1051e11d4ad188c31182001443988391b02443c7c04101a6d63fb2079c01701620a3c24a805300d6104405480290e2a129411680f306d2040423a95a3118600fc43993a71f6d04061f1902f2032495c7a840f9a60a169484040f3803602241d240cd8112006c3d786b708861f8c28d819d17e502a607880a90c32186c03540a981e20f940548711095603cc07580cd01122b2400d87af0f7a0f8c0358807158e081c5b1842b0dde25e454b807315ad03ce078808900361ebc3ff80cd8c3e01fa054c08900361ebc4b980f107ce0f9403f86230c3e182c40387ff040e2d8c054871312fe456c3a187a7019a03cc56389e90cb203c4044807f0c4617ac00d87af0f7a03e410289ce81f31bbc4f48659011203c42f5801b0f5e1ef4a94893911e61db427a857081e7331c044801b0f5e1ef45348a8f12fa27945678a9b158229341a586f311ae049c11b82e9286d0336044801b0f5e03c403f861f0ffe25cc054897f0f4e0f9c1f2871322b610442c684450b720c141d38175258a022400d87af100e1ffc3cc8555002e0f8c2b89553021e03ca054c3e70112006c3d780f100fe187c3ff83e50152456c3768807040e2d8c3de83e3022a10aa054c089003602a41d188d1074902a604484450cf203c403f802700361ebc30f8807040e005c08e87ff0f32155420883e305560e9405480d1019a4d94aa980f39dee3b4c77f8f0d1dc2114447840cd833e2c042b84087832e3cd203bc81f1181007e84790bb1f264264809401b81e6033403b87f700d60f8c214801b019a01dc07987f700d6081c00f808901f2110c28d8017004e021c17d40f981e6033403b86b700a6006c06880f591a203d2079c089003e01fc00d8443002e009c04380f30a3612a408b8093244a267455281d7137d03ce2228089003603cc388867500fe104424a8175228e0e4c5ee83931e2203d600b810f020103ce044801b003e110c1f284a70956066c28d40cd811203345678ac900360d7c3fb8858819b006c394806b029208cc0668223142602244f28ab90bf6472c51a40cd8112007c394806b029208cc4f284430a360e3c51a80cd28be4e845df85eb0bea2e2456040cd8112110c00f851b071e28d4394806b029208cc4f2834f07c624fc43684290856184430d807315822ae410593b6810f110c1c7851b1425007e00d808907c630f4035842b085201cc04a801f0bd61fec29d86110c362b4403b815915822ae460389e5046e0d2451a401f803630f45638089003630f4035820707c610a42f5801f02b21ef4215809500e610442aa81490dde1cac49b89391282469c4438817010e03d4066899d12f203cc51840f58112006c61e806b040e0f8c2158073012a10a42f5801f029205643de86ef0e5624dc8d38939110e250440b808711e6202c38a8a1309ea03d43b980170cb227a41d840f5888a) (ReplayFast.packedGroup 6 0x1c7c1ff41ad90e646ec14f81f30c82440cb0095bb24ba4f149ab85950b461d9c15984cf25c10516174828a82170adc99440758c96225a028c41308a201442b282f52792230c46088c5115220e4459882700ea094c02d8e27213202dc87c94b727aa50d40d081ad04721c740858e571d064df4735410b806a3544a3a810b028a518a129c8a900a6104c2288e491eb634ec69b8f2b00aa00d46a894752aaa01e41f7813b092a125c129831d08fa4d5c79e4075a79223044598839118622a4029841308a20974020934d0b2e0fb403a805b1c4e43e4a5b93d5286a042c47f871d0472362446e84d11212225c32285ce80eb01d47284051882609c433f826900a6104c7408f55006a0142138c0530536104c134c26900b6389c0b188c302d622a49a68eaa84d3014c05f8f8884bb104c9e480412ad90936235820b048d05ae01a80550826114446188c1118a22a4459882728ea0fbc9df95592586169c67f4085849a09a404280d500e64f2446588611192220446188a905ea193433f8413001a3c3c7778d1f1a36348476986b1008201141f783ed0b4e165c24a849702d63b0c04e806108de09741388ee084bb163442a88e70aca1964228817b09a64d5c28487470afa1d9440e88510cfa2524147876f07b607bc17194cb04aa051a042d3c905ea104c2288e35010a0972134c24d04d23c2a138c0e3031a00acaeb830122564bdc92086e684d3426c04d864d082600343588e350556334c93c87910f0216342d5824723ae456446188a907de010401f8fb2849b104c228824d04d20bd49e4808504d24f2446188731e2637b47774085918220e446188a91c6a010c15580b101960644042817f129a3cba134c41304e2032c134829ba086054c7aa42719de2338478d42698496230c4398ded213d093612682639c6a0352126c24d05ea09769e488c5104e3ec48898e5c849b40d412588c3118a21cc41391131bda3ab2125c4132726427a124cb0b07c20f14373424788d64fc489181e080eb45149b38074848b0a4497f416ba792230445988390826016c71380b721f24f540b594348487107c944423f8076107c6bc423d8f2a19d200bc01715c108ee00b866a826f005c09b4233802e1012116c0172251089600b92ca811b005c0464223802e354a10ec01721a5085600b9132841f005c9554105802e0412106c01723b5082e00b87548413005c9ca4207802e0912102c0172241079e00b911483cb005c56641e3802e12ba0f0c017089900ae00b802a83af0a7c11e41d3854e49ba0dbc30502b5054e22b815283670b049cd416d80b61144a62416ba8c60ae48b6890082cf12742834159a52a23020aac8c3118221cc41c910f00124462090c64d0d6604820a9c2e512a9053e6f688790311053624886048247005c32691290d6211bc04d808d024610f42e98675251a47ec5cd414989a64972093c451083624c441e95730296529c46188c1118a15ec2d0892724ba22cc4138905121611fc9df866311f2237c09392ee80d34bc40344139aae6052c37e929a8257114420d81632ae6052c41e88c1118a1bf42bd82371166209c2d4929b1ab2198c47e81271441048e00b864d08de02748e1921e82330b0c4ef9206822b1d34942410d845608a40fd87150dd5042e17582ed101103e6121860d22cd03c6246848f257e178a05ec19926fe139c05e40cda92e10cc9f040bd81c60124975816d1ba2073c0978383022d02e678891ef1d8502a69b791cc811f47f40684089802e091c125802a80ff005c89d8dab0f6d01d620d8e1a80d7114407c893280533ae412c8e84804733f4461401d8c762334330401b830e2baa00bc0170256025403f401781e201ac00e808900361ebc08a87351006005c22280a90cea25cc2218e092422008c3d38517214a42742ad8aa48047022400d87af01e2045439a83e500d6007422289730886008c21d80bc803b0f8c22280a9011201ac33a801720c2155400e8053210240fc7bf401d802e03c4044801b0f5e045439a8445015201ac33a897308860f94011843b07c6068400e802900ea130404780b902aa274c71880bd894e371c255408f811e01d401480170112006c22280a900d619d452c8525214902e6047807500d600a403f8411003a005c078808900361ebc08a8735088a02a433a844307ca0b6c5458aa527ea129c25585250a360664790408f87ca0f8c03a84c100d62a5a03ac01b011201ac3d780291006068407881150e6a25cc22183e508760f8c2a787a723fe0cb490840298112006c3d781150fbe068400b8445015201ac33a84430876023c2588028803b007403a808f8aaa0f8c22280a9011201ac33a801720c20bf402990811efe48e48ac4075803a125404484430a2e006c03587af1006005c07881150e6a1114054867512e60f941f1909d1c1248443d384c1153613f4549401d8342005c0448445015201ac33a8443087612c400e854f214a1494552401d803a13d425881a10112006c3d78115088610ec3ef85530ae1007625884950342005c044801b0f5e045422280a900d619d4221843b003a1f7c014c55300a6009e85281af1efd007600b8089088a02a403586750886145c84e4017802e081c03f4017815201ac0448bdd07ca0f8c078801b0f5e045403a91ff066a1114221873512e60cb490884c10f4e1d8c21d880300fe)) (q (ReplayFast.packedGroup 6 0x398a095c8c1116604e4aaa40f5a8fe014a05bc0b71f1251fc7c340bfa8fe427205bc05301960804116947f05523aa470f81ad0ad2157c8608ceb216d029602880bf016e03d4095815300b6426c2b291dd014a31ec80a415388a23e5c7c38af518f63d1a052c0a5291104ae0a982b90256054e7bc81530aca5224461841310e646ec228810b24ba580400284f90295054e17a93c91e72230c8dd81531ca609bc15283052932440a0a9d3c9118a209c46188a905ea3ce42099475092a357205bc051017e02dc07acf0b05723b0a05bc23702a602dc177841301e902de11e824b08a2104c17a93c9118220e4459818900b6426405b8e2721f24f5480881a11fc21a0c983937a83134f24460881f1f21054e11b81532172482c7c44153a58206ac0a984511f0a062432388c11c3a06447a14237a4a608dc15982ef219233e47ca42efa5820bbc17a8cf9010e4b02177cf9708260bd484c8fe303164052159c23d049604441378cf927920bd42288f37118621cc32382b7254e4d5c2658f4925d60c4413341118aca394481f841305ea0684088937d1cc9092e1598f9a847b16c411e856508a20bd49e488c311820c2c41c89551c6a31ec794423d8b624b042b2845105ea4f2446188c1061620e49418f3903163d2a11bc1ab02a63de20d5cf8b02574a0c41c88c1049502fe11b8051035602fc029823d1e260bbc266856502565222177cf1f1c8a0bd40db8ed6847b01440d580bf240108de02881ab1e1602fe3d980be82574a9c46140bf85de08dc09580bf01964f2403b8eb0817f08dc0298565258216c406582f52792230c46488c111ce248c11e80bf0316207c730412b84024514460881f025508de11b805305fa032c75c42fd8aca114496085b101960bd49e48e671186062c1858e78846f451446088b32aaa080409cc03508361144a53823702710bbe84f82ef08a2014c96080cb1d4e191c209855f26da13640c88e7285df4d448eb8055083611ec462882728723f320d5c7b303550436243810c8357014417e805105de3c2c228805305ea4f2445188c303563c9476c864726ae528477341ab801a0bd49e488c31e2621cc04e8451063638f4685804700c209bc0ad82a716e2004c17f83070456431c32382b725e207c49ab828d1d960da40d5431b88a25284182815b1c7e0c663239356862307c453542ef8f660bba187c6b725410c2e47392c102ea4d5c26986390a121d948e842ef85de032c2908201061e1594185430f82563aa2185c0cb0a4208048ac812b118623240298eb91d52248c17a8e632a82191c05f42ef81960bbc2b28e9d05fb1484100812a85df032c290820122b2230c46488e7124604ac02985b1047a31ec05f423da58205d421b863923a21d9428486471d5902fe45484130402114405f9357112e3ab467d8cf709ba136ca3b85cb1c6a397c01f93fb07de1bf494240bf9ce60bd49a88e5480a3014416880bf029d040e237864d0d6208b49f882ee817f040c05f8eee82073c3c20981030ad2157c786823d1d863c440908f14847b02740468f1082073bbc02084130cfe456408188c311520fbc2c68ec300a61934358823c85f30274046805285e3027404642efa63608f20a7c2d11dde053c78942d180a20b440b5c0c102d50bb604d808d207505ae0b580bf0cb2014c7a9419988d613848f6809b041219540cc84a3270105ae17882f909ea19fc17e816b08260bbc71a82ec82d705ac2af90a285fb104c00682fd1ef654e446188a9055a3dfa17ec12300a50bee326928c85f3026c046811285e3003481c903b02463d4a177c0531f290bb604d808d05ce398c7278eb1045a54e427388c31cea215498b412b806a04aca5342e5801a50ec06981238c9a1ac4091846f27e10b46168841305ca1ec4209865900a6343c7a942e5817e40f2168c05105a20b94858884120750b9e0218d0085cb0144168815300a240f4020841300b6389c1728789214e4d94907849503260fb48068d87114d0b9608182d98ad242d211cc0b324a506a69b78c4e8207104c02d8e27008240fc8ac81030352230c46088a9107222cc1f683ef21f250d42cb823911fe45b42e742d185a20b641728f7f01963a82172c08321610b66168903a829f11440a742d38abe429a168c413055a22ac4628162859f00fc7d842cb918622a4156416b8066015420d84511aa2040c8ac814111862304462816b115222cc4138b6728ea4efc03c85a70d4d0ab63ca82ab1a0206740168666851715a42af904a835b015420d8451006a45640818d51118623040a088a9116651d41f784010dfa234a0b7c795033a05ba042c76929d6530a028c2ad0516021402885651dde347c68d81ac855b02140288f0a851702140288f1080c71eac142855306d204cc0b94051855a0a2c0288063030315948f74063801a02fc2b2845108f2052417a8062829311442b288cf08f1018e46188730292018c165410580a63d5a031c0430136014c69e8f2b1eae06440c080e301620da41b8838306020a3c9e281172462018c0f881048293230c22881488597014c79e42ad85160ab415cc45102b2530a159c05b0aca104c17a903f1c4e42647f281a1218a4df480b42ad80a2032c7bf429b80a63d6a145c28b213a150c81a428b80a209c60658f7884d3032c7aa41ad88a211e40d688c284bb02cc06942538e3a) (q (ReplayFast.packedGroup 6 0x2524092876e828f07dc2e28591113104961ed81ef03d604940a3414585d6051212fc25f07b20b8a14dc2a7035109fe2ce849b07d509c612f83d900d509a635982fa847b19640298ec28257194409542378c8e4912044c08925e901ae13f82e280a30144573806a83db3c8c0468f1c80eb134403a41ab993602545fc4051abaa01420d4c6b328c901461f98ae700a1064ea67883510ee37b20b6c7790ffd05ae41788730901053e2b281872b3d05260148f12824300a4761411380523c3a05fc64d195101ae77780298052106411b806a805301ac01480431a0201ac01480cb029205b4a6a80a107e606a40a7402980d653540a4806b0242064c273811301420fcca1d814f0bd609dc01486bd0f12147424a84512baa0b3c0a5402987e617ac216806b0242064c089845117da00a405f85c9195a4faca55849505563a7a0a4c06b02d60484065819302924b040b68451047a3dfc0258477118646ec9f584950c8207b20b5c06b0242064c0a492c1287505260b6806b0292010c065816b1a0206a62f58f5910ea0a6a0a4c06b0242139c0a4822d287505260b6814915de06a2014c5eb04c200a20b6d39100d604840c9816d258205220b6c06b29aa01ac090819304ba010c058828f07e60284028858300b6446c713816d2baa41320b6c16d00d60bb4823414987e60284028406b829201ac63d81aa8497580427d8b36835b13342ab9227292906ae0d5814981420fcc0a441ab835a57540d541ada06a06b40d5824b08a2574c9b4424b822611441259369118622a406592871e55092e089845126d20bd420e8e56847b044c79740bf84c202fa11bc3f30142092a090c06b29aa0fcc05082d108a2048432c943b2bc20fcc05082d10bd6114423b88c11072044c11e8c4f04d1048603594d502420fcc0508aef05a1048603594d50242028422883f305a208dc1388d711fdd09c61f980a105a201ac04d845104e2032c6b88f3c84e3114402d911b1c4e09c40468d711fe109c66b88fec824301ac090827129aa01aa14dd5d51eb509c61f980a105a209c402983f301420b4422882cb02c909c60d480431a02575414d426981965754795412187e601ac050812104975354028416d84b205b211bcd711cd506a6aea8e4883471e2c35e4121989e20e4460893281eb0a445ea40bf84b2395a035c06b0352012c05083f3010e003404d8451017e00fca4081ad15de03d40658f431a9a3e240b292c1055255cc46188c90b1a215449193171f0a0444aed8f8a8223193405b846b0cf607841ce879109d2467411740f581420fcc043806b034617ac21680d303520aa496080bf007e114473981652ae6230c464858d124603d4aed8eac81eb21540ba864d19c608b433d8eaf09960e5c1ed889724420a0460f40bf822611447d28aef02ca397c46080cb1072313c798406b85ea01ac090824a80d70fcc0d480f508a24da446188a905ea15940508087022601ac717800107de163408880cb1e520c2c79b406b81420fcc043811303520bd4228936901ea232c43088c1116620e4461885511ce159408880cb1e5234cc69780bf1e6e134c0bd93570d1e0c2c284858d0e8e338cab98f3b0002000c0f7806b08024b7ca6585c51b11044605083f3010e044c0d482f508a24da420e88c11166230c42a88e70aca39540888ce519ce134c0bd93570d1e0c2c284849b092e16343a395730c9222ec000800311be1004a3d92df28c506a613880a107e6021c2f5811308a208dc01f81a904e202841f9808708a255cc577859f04d23a020d4c27101420fcc04384512baa3fac0d4816484e302841f98087022611449b482f51186107445492911f3e395c84c80cb1e55092e32c811300a6160c794423d9f3e35c47d342379f6635c47ec4113a6a20fcc11b811300a60284228805102ca230c46091bb10724c049418f5a846f08041f980a108a235c4168411382260124680411381420fcc08981498832021a089c149022638d402981ad1f12490c7c341ad8142054e1f99391010d044e0d5845126d2230c45481530225046e0cb83050122046a089c0f51c6a044a0d5c0a107e6021a0a9c59b07d646ec0a9411188a202841f9808703464da420e80531ca2044402d8e271d65068e57780531c9a160c75541898b063e1a0acd5af02c9054e320955f24b9052605083f30bd6021a05bc46b016d04ae27581e0824f1e541538a491f9e066c09c8305223a0eac223826d173902fe79c8c4f1f51029623692f2810f04ac05f8051014a021c0938f0e82730a9cabf41278dc604e42098126827304e40298ec8827306dc17a8ed282570144052808701a902fe02880a51e16021e20980bf010e049e33f845126d2230c92e84cf09a219049ab88c1116621cc8dd85652206580414a85a109f2568c0028001278a0a1c20183b52a2e1c7418a889e824311449b488c11166230c454885511ce15940bd937109a64d5c34781490a1218f431f865b07de00040018403080251ec38e81a31b1102fe04380bf0826160a05fc08704e219fc32c80531a96351c7268035024d021e04382b9017d03d6228815926d102fe05f90bf00b6104c71390b7044a048480790c1034a15a481f40b789d619540f0408781ea003405b812b1f2a4b0417a8086825751fc7bf40f5801a02dc07a80cb0bb211449b4867f0402014c71a812b05ea) (ReplayFast.packedGroup 6 0x1e401486b3210a409c01c83db04b2267a141c65900f21acc014829320f600a484283f3085215e42b382a7184d06fe05080d4837706ec0df836f24825734acb42818526521c41a888110260b742fd85f10c0230ea13fc3270e4237cca05809704fb0a4c610423dab2608f2138cc2105b6322c6888c8c84bf0e3c1e1949f0591094e2798589092200aa11ec6e509e61b542de41f9813e038c01541ed8fb24e5a0e9c1ed227501e603c81ab80523db20d3c6b30cde449a0b1d287115a44c442388a721e2127401f9321160a3dc41128f3e80f301e4014908080f3058c03c418f805239047828eed04b64b2441288631849058e71a80c4815b385c0b18e9880f301e405680c482c7385c12c8e7c82b700ac0a4c49101d102b611684cb0c9a00a41f982ab19c6032c21685d90292012c96080ad23a230a43c8839d045208bc0c791a30b0e074c6168c2b0bda4222056c0cb086a02b20a4c27717aa385c74c830d1cf902b6671822d099619340148c7b031e074c6f08fc521163ff40d1814107b602b484340c580523bfa03cc079051e03140a48ec90092065c058414980f203140148e351d8103160298e35018a00a40b140db863e0cac13c8e0a818b0a3c01483f31e0a0ac418280c500e601540d592770b1a12545d2822928aa07e448840c580523904147830507e60ac478080c5174a08a40ad8025049e02442b383db2572036c91e81751dbe125426993cf0a0e000c47588e5110243c4170827d24e90316720828f1a2e0c14a4f8f011e0a3464326846f07e605248b381a3018a1bfc0f6958d2731031668c8d1703463c0c1168305293e0134326846f0d6619b42ba81ef0d5e0b1c06281a70c0a0394244949d241a2e320d3c4f10ec23b7c1d181a709162c2c5e08bc50bea2e820f7c46f013a1a7c03f83d3011d068e11680170c2d058e1488eec80f3058c0148079034506a601a933b07dd01e6039805500520fcc2ec8e1700f20a448144079835200c4927807883530a447d741a383523dcc0d18f50835306a406582911cf906a67828eed03471054186416382c6015401481a91ee63dbc0d18f2c83db0cbc8b38aa28353015401481a900a601cc1f985d908de027402a8029258219340ba81e10996338c0e990891f8a422c13092c307b620944148c7b10aa22047fe922104fa0b820e9d2c102ea01cc1f985d900aa00a401a81cf246606ac93b88250b1a1274473923523a1073e6b08fc6835700d492c923283533c147688f010347127493b41638052058c7b78e9501963c020b1c02902c60fcc20a8f730bb2032c15841638052063c7608f2d1eea012c9438ce303aa22b47bb81631e7d063e01495771d25058e89885671be9056e78381a91e1105262b380cb1e0e3224784412781963b42090c2a724f104562378d49045900568a7801482270a4c2b540fd8d6e074a079c01529490216042928081832e645b240b9882209bc3588b6b0b620a9c0ad8c45254102160d1843e80a3230c4178de280532b9c20980b90f6200a47618029047a014c07980510b620214006812700a216c42f58085018205da079c0b902c6232449184512bb6044a060c639017211442098477118222cc12988c91246230c028820100523b4c68d803f27d60adc95394772ae6127c24c86930b96045205cc149082602e4014812100b603f205cc413018211ac090808509c203cc2aa80b3005202e20a3ccd50372341cae5412180523b0c060805281fb389c78640c181820144042802901fa228c326817681fb014404280fd005204840a38ec300a2021411684e502a71e540cd82a7060a0ea41d583c106f1051e273818f23ea08b4097cdd1039e04bc06d412189c208b476140fd8832114423b802900a2021407e864d001a051c090822d09ca138c273815310ae342c3028177854e3f3a0a9c0291dc1051e46488811186215446084f5001a3b1476b8d29013a08b426584e509c6139c44986051dca09a40bb81ed24420a0414191f281fb1384043c22d01a102160a980291d8600a4785808500e600a406a4085810a0fcc043841908a24da446489230052576c789408587e6021c07e8085083211449b488c3005206aa042c14701fa11441f9808708324da446088b304a600a49b488c3119222044738565010a125434794a11dc1051e07e83f3010e10642289369118600a4721814703573c442868f0c828f0fcc043845108324da446088b304a600a40a3849526d2230c47385650d1e232444088731e22346c7698ee1030a070466e914118b210dc26784d10ed651e414a82af0b1e0b7c14486cd07ae47da0a3c45108324da446088b304a6232444088c300520216290867f237615947888d1b00ea49743209479052a580426784d303de02142c7825f09f2207447c8ee11e2a24dc4ab87ab0e5e1e7425a8cc30fea331207ec3f3010e17ac21482b3083211449b488cb10c2230c45480510052035403091e9028e15c42f584290aca327435991bf054e0c1464f949f01fa125436983eb0bca17b42fd81aa81fb06e47868ee11e2a05ec07e4147856619641f98087083211449b488c3115209fc46088b304a6232c43088c9110223142b2802904e219240a3427180ea03ac4738d1b29423b840bd868f09a64d5c284849704e20492159c3f3010e106401482351da507be3b585990cbd0496366881d10a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c142843706d2463c96d8fd0836300dc8c981b1061a3c620d8c5651ada3c3a031c2af05223bdca678835110221dc8f982af038211bc276906503e6018a03ec0af006e06dc9d281bd21364e9402081e700be533c41a882d106620bc89888c3214622f40c3856500c211bc33f8453099a23b46b59539112655743a3849b092e0fa420894ad20de170c2588b410a5e06c438d879f12ae01f447c41e7a74a3c3a0dec0410b3e107c12188ab118a4ad45b391651e2d06de0d58007299e20bc461949320b906ae0038ef6827f107c18640af815e0b9c06840df84b20842057c0af20f6037c05793a520fe02bc813859f035604fc0578f6d1ff606944298e351f8506ae167813f815e41ec05780df274a41fc09f80af0356409c0c3803b1eda4ddc4168ffb0da20c5a09fc0af20f602bc06f93a520fe02bc0db813f03ce409a09fc4ed013e02bc06f846700ce19340ba8187030a34647688e11008a038c0de813e83cf167c06f80af08ce019c0d592bd258a1044a5680711f8617740ff813e837b0c046e8930b037a103c10385490d5d06de0579027015e3db405781b7030e3bfa0dbc59f008202bc06f846703564ddc962882d08224cb483e41ab9dfe02be06880431a0202bc06f93a51efa02bc0d48d6d1ea506a62b28f78815f03440218d0101a2037c9d28067035606a40db909b08ae193404d924d001a15948048e07034a42644a6817b0822557483790af0a6e151467580af163106de9d2804300ce03ae04d80ea8357115c0d48d71206a115c6b8841f21323fa2075c2ab01d506a616780d081d719349268467047a19ec10580ea831f114c2af95390a621044258906e82e700ec6bc9573051e34320b1c29d199903d602080f4827f01140fc4133808a4c2c0fc40f5883e4e3c12140df81920344021809b001a03d435880070c9a38d415582cf021e49e466985af0b56093406f412d856a5002091c5690abe41c2081cdbf057a35ca07ac007209e001c80d80071ec2001c82f8291000e096407a80430556338c680910d0af22f5c8c582b5183103d612c8cd11ded03ae12984f3091a04fa06fd05b1ec23fcc7dc8da920b903768e388e902cd035e22b8d708193001c82740c58ab213346ee40ad84d2238c2c6828f11dd029e153959681031e042794079891a13ca01bc4e70459001e01b800728fe0aa4025810f00f100f6025809b014e10d4040820c806f00f401b8e35000f001c062405d816e461c93c403d80ba00f4273822d035500f602e80070052193401e80c9013608240568e7d1b1a3d448158fe7024640e401a9233104a215498b8e351f5d02b61f98029007a001c02e80c90f2a0aac6698277015a176421680f4819300a47608eed1a2e040c148818e80bb02cc069803d800e0b9c06240078142034401e81bf000e00a417c9027042a017205cc22d09ca09a435985ad0b6a475202ec22d09ca138c050864d0f2a0a9c0bb88e30cf218140f7827e807b06fc003802907e60a7401e805d03ea202c57681031ed90176a67883111564a44014907f037e001c32686b1060500f6a67883111564a440df8007005200f48468de5020623547b8403d807606fc00380290c9a0be40f38ffb259a3db2003c00711aa06aa003c079006e0acc0038029036e409a003c04500c20804149846f013a1ac43268029000e1aa4064930b034200ac06b80e329fe3fea003c1870052533c6ec805f106644c441a887703e60804149846f013a03ac15782c7058a0a141b480071ff6038c96d802b20fa4c2c88881ff025a2e6c36f87650f6e4fe496b40078526533c41a887724c6192c324843703e60a140c38881106220b401e85a705ba07cc01c825104aa001c40480df01ba0daa003c8ab000e01741b58497090a0fe4a39403da99e20cc898883510ce00e43a790e90426126c24b8255280a142a01bc02920f600f446a8037007a0a0c9d89298806f00f4141807900524a6405c9027026600a401b93c3105a43c44188845106644c424e8b051ff504ce94c849d278620cc89883f3026635ac4524133853a4f0c41a887700520fcc23584ed1eda01840e081f301920abc9318285086e0da49f081730aaa04cc973403d807a0aca093c0b7048d00f601e825d007a031414182cf00b61174014883f1ff501562ac8f08807b01e4358864d005201547e28f011ede51fc814803d01963a5420b9113104a22a495282e280ab0ae41658127018a015401481631ea20b84725416380f200a40b182e10d62193423793f1045a12746798e6f01b2495474b801709d20baa0b1c029262639f202ac0790d6219340148e5b00523ebc12b8055082e06a42c682e2824f00a41f98127018a032c0af816285970b2c14182d100523db403c86b10c9a11bc11693f109de13c4014931319e60bae8c382e3855619da170c417249e444a168c02926263902165c02905963b04167c04303a90b2e0149576824f049c79642b980f200a4a3f8efe856700a483d428380523f0a03cc02920f600a483f807905060ac646a80c4850701e420a805b08ba00a471a949b107622a49438fc280f300a483f865900f20a0c20a8029256a409a141c02920f60fcc2148283082a00a4158865900f2022c2c6829a856315e4842856719390a260c394db106a20cc440885f03d70f6c16f92e503d50a0e014907f082a00a483f82830cb2) (ReplayFast.packedGroup 6 0x4afc26581850ace15ca019c03701a601f4016806b015e0aac71a809b257e119c055823d006607a4208820b00f25112055cde700da01f41558e3501364afc01b864d016e54fc2748b4906f2177498586eb0f2219ec6f7871301620ea419280ab01d200aa057c03701a601f40c8802d00d6026c95f82ab1c6a19346f380330822522c3e980a30f2219ec6f787130d360ea40b4905280d702fc6f44033861a00c60e79088805b00c403e802d006e0b92016c06b00fa026c018808d006e001c3268033207239ec80f842508a60aac0878fcf005a1634ab9403380d601f404d8031011a00dc32682ab021e3f3c016858d0bb200cc6bd957280d701f404d8031011a00343268467257e138c03586b103564fc4111826880d701f4018864d0136023401b806b20720aac671810f1f9e00b42c680eb015e55d2075c42505164392035c03700fa00c4035864d1c6a026cab7808d253e0c347588e7510ae398a035c07d006200ce32682ab1f9e163412b8291233100c6006807d006e001c0198e35055601ac80e8e7b1f5a00c4075903924f201742c687b5203d03ae67190251c6a3eb421293db128d01ae03e8ce30556003404d92bf00d601740d5406b824a00cc01b8e7f00fa00cc81c8ce31c6a00dc212806b1c1e3ecc8228569031e11ea035c07d0066003481c84251bce026c95f82ab006e19342b2847b00d6232405b84e910262d242e185dd1c2e180c375858d00f71e4433d406b80fa338c2ba80330aca40e4212803704ee01b423d88c5104e385c03d813f0aca11ec464888111861594473809b257e132c1558e350c9a08f4075867b01561d945958505093a01aa09fc47b118a209c03d88c91102230c71a819116560504035cfb527b2077c03540f5856a3d5a019c00d00fa00dc0038e350556338c07a822500ba00cc09f8e8b1cb23a4473685630bb237da09fc03300fa003415580f500ba338c01b80070bb204fc83681bd20d104fe71a813f22ca38b4461413f90923ef207cc7910dd500ce01980371d3a00dc069803700fa03d4006803305560174326809b08d6078427484cb016e38d46f38b49253e15942e185dd0dd61e440f4858d08f6230c46488e71152204c0db82590c0500ce00680f500fa0aac019805d8c9a026c23581e109d21ac49f8805c806703e484d813f00662b747bc413f80fa0aac07a80f9006e449484d84250c9a026c23581e109d202dc0068de71692170c2ee86eb0f2207a42c686031c5a243a07cc07d19c638d401b80f9253e04fc019825b2952167c87285631f0504fe09f92871156231466f89471f3104fe0198f35282a460207cc03700fa03d4326809b08d6078427480b7055600340368de71692177437587910cf21a6c8298545027d03d603e8ce3055638d401b800701f235f40b98e8b1d1a396426680f51d1e49e4669858d0eca1a5a0b9c03700fa338c07c8d7d01364afc0d581731ada3aa20b9c03700fa03e4671809b257e06ac6be8e3502e6062c0bc41b79cc6471c24e858d267e14120c5d4951186239c0c592731cc5062ea4a88c91102096412241799ada3ac207cc07d19c60aac0038033036e03e4833906d08a615740bc906924f2163422741799c6a3eec2128473118a209c0a0916881f306dc03e82ab000e062c93c858d01f21ee40bc40f9855649e43588ce30c9a11bc1168d490aea159407c860b284a095c5f3418b80fa338c0c541b780fa338c04d92bf035638d401b81b7224a10840f384531ae211dc0c78fd883cf42f485b81bd8ad235b20dbc07d19c6026c95f81ab031700dc2ba818a8357119c32686b10bae35220c5c565055609dc70b818a831f0504a23418b85222f5a0bcc42106da3d920b9cebb01ea3ada09fc43120dd049601b80d2816354fc6f384670bbe1a6c03440498092062c05840df81464afa05fc423061902be22984571d060bc472440ad8a92103a03ec03701a9017e217856f17cd00de05780cb006e409c03e803700be533c41a8867274a41fc14e803b01bd01f601b8efe80bf032401bc0af0196017c057809d0c9a01f49d29039083e02fc01b808d024a04fc7f68179289202b4417828b1b3504fe2298172824b003404e92bf09c6023401b93a52072107c6f3806108de3b7477984532a72157c42b88c11d9a22f429884b1288a503c10784a50612024ca1940bf80be01f49d280bf20710386229823e817f107c7778063206901f6003805f2035018e57b93d280bf02bc06580af00c6038409280391bce4e94030809d299e20b4418882f117a22ac4618243027e023476d9009213600e4a6788311156090c419913110be20d443b829d00be1964006806108de0274039864d0aca38dc26981b127be463c857849b092e3f4470286b3017e1eac022807d0d4904fe804818f2145049607093a5027e3c3a070c0af000e06dc17c905b008206ac00380af00c606dca6788311156090c419913110be20d443b829d00be0034030846f0aca04940d88ff3204237d4347849b092e11bc32686b127e20a74030809d00e619646da8fb920ca011405f87ab173601f698581f30056038403e41b18aca0a22092c00720bd01f60c382af25ee0a14143833d0ea219240924063815e001c01b804100fa070437382af00c64e940d881bd2656508441888ab0486426a0dec0410aca4ddc41a883110ee22ac121829d03e6)) (q (ReplayFast.packedGroup 6 0x27c207807901561e041ce958d1b664b049b1806a815719348e880711fae472478a409f809a00b409c82a70452003c14d8afb0aea000c023902d08ce019c075864f0c9a04d425e803d1b661e048e881e9011e1a7c0638763215e0e141ba8d67194d003e01682a7009a0a6c007407b8c9a1e041b9812480e319f434c811e80ab04fc02a406b9ace030465390ae809b000c026802d08ce019c075864d00f601ac02e950b249901360168003054e3224233864d00e20134135821716160f841e383c50d5e541c068826504d6019c11980f70811013601682a7191216d40388c5b0c9e000c02380df08ce1934026833106420f1c1e28bef2a0e19b405f8afb0aea019c0a88099082203a47a08bc9178e1efc5e2404d805a0a9c00180471c1632242da80710aea193c06f846700ce03ac0038afb15a20f84191833d29b20bfc1ae8021257e01fc026866d072e039408e8d67170101360e58073054e027c3028379091a1224026409f839601cc370827b0ec2130c026c04d0752067c0658f4117722ba45de8b95175101c601682a7000601c410f8217013e02ac8d2814881571e041b983a2813f00b410b84670c9a027c3c0866d2b1a02bc0a4409f805a0a9c10b821f07464694062407ba84608540684071805a0a9c64485750006119c326913f15f601ec038866d0156062c023864f0b6a037c7a08bc280e300b415380031912193c2da804701be44fc03d833115f615d40339399013e01c406380db015a0e8a06dc467005a0a9c6448003273201c40238e0b00ce03ac327864d02fa0f241b986af0c0a03c4204841101d202fe71a80d080f700b432785b5008e037c06d82a71c16119c03380eb0c9a01ec3c0866d2b1a181497c86ab0676039c1bc811d017e1104116821d09120e84a4e819e823b193406580be80f700b432785b5008e037c1538c8915f615d40338467273201ec04f8071060a086c08e8137018e102420880e980f2428411a8fd681b7019c02382a708ce0c84a6c82ff00420d9c03d92bf0f0213cc2468aaa818b4afc3b08148815b0c1408e409f93ee295c16d89d680f70a9c11383a300420de43b092be80f33f0c83d932120f901be6408c3305b62fea01ec64d27e219f400cc7911969000e016803d053615e4001802d054e193c326803d0cee19ec40587910f02006407486ea8033119c25d84e90a9e49342a68019015900f600180d5005a00f4069806b9bce068a02ec4e90b1500c61ad80a6801f24a48a48228800700b41538c890ade01bc007802d054e322432680d501364b040258e3501a64afc0ba839715a230c48e8939900f21634245821700ba1044001815b17a20314018826118221f043e58c12800701ac001814c80d700440b9405da45a5112008c003018a0984018400388f6230c42a90e5000600d401f8e5525be3982007c02d054e32242b7806f005a0a9c32680110cf6202c3c0800f00f50046037807b00221e040ef84f2802301bc03d8449005a0a9c069806d00221b84248821d013e0e8a008c02d054e01bc03d801101a601b471a844908ce13cc3b083a3043a22d40354011805a0a9c037801100f632242c680cf00ba0c141d18761013f05f41bc407b8c9a4934116918280df00b4153864f0c9a027c63d92bf01d213bc278806f0146181403d406f854e0bcc18f832b036e09e4a524011805a0a9c644864d01b619ec40587910f02071c00892bf001f13cc36d848d086241bc00793a900de48bc17f91071b7500460088021111e08ac883939681b700b41538c8908ce19340e687810dae19b406d93f103b2181495f81df891a32f406941cd84c600b41538c892732073495f85b501a606f40ef80c70442085c4b0807883bf24a439d83a306421d841bc41d9aa1a297a0e6c0110042208c0e6405d909a01720e7cc811786076458740c59d2e3a540628e5a838f24a48d1822882fb0f2ca8340c79842047c5a1827105b632143e58c8e80ab0a4c02a405d80ba05f40638ee9257a3eaa072c46700ce03ac95f820b0292181410d80e5091a024c83741ab8d3e06aa0dec69f26b244ea0adc6c3029b26447e5414988ce019c075804724c200ac0a692be823b08740a492be81cb019c02385b501ca04742448da7047610240108095044d037e233806701d6027c93080de80f30274036815b0459017602e807880fb441c1ad807c81bf027c06f407180ce119c34c81e3081d00ce0388032836f003468b8cf31ab6377c6608de8835731e416b8c50831f22d4015418b88ce02aca83417998ba2cec62f417398222fa45fe416d96562e145c18b87194e21bc5a5416988ce12ec274840f0d32154a09fc55d0ac60a4c78b412589d657f2056c4670d3202b208fcc87190a333c3e18c8281d71c9c6b740e988ce379c48640c982da4a3c3ff40bfa5f20b2435540b1900e1e9494740af88821aaa03ec96100fa09e2055c3d3079e1aaa03ed0e1038d01e6784908b257a3f2a02acf0100aa3c0a035c431081101769628f231e3a391c01a9582809b5154a4e920c806f038c0268d9f023d00ceac892d320dd00b601680c900fa00cc04d92bf09ca1934ab78e35055606743ca8fcf006e0de401b83210782457c1d5403787520e9c1a9915e806701f404d92bf005a00cc1558ce30356375c02e4033806e00b47498033207200b403e8ce3206638d47d790290136) (q (ReplayFast.packedGroup 6 0x1ae016804d000e000c010800f00d619c41148073073a4b02039c02d009a001c0018021001e01ac338922f00261934039809d08de08b40f780d5008e431c04486af055e08a4494870f004205dc09c839d00f615d457d80c11ace01e4051407f8bb210b46138c2d0fa2307a039c02d0006001c010800f00d619c402680cf0852011c11581fb06de08a449491eb20bd01be9cb83d307a21b9a035c04d005a0a9c88f404d8c9a001c0018021001e19b401685ad0b6a0134093809d00d5013600380030042003c336802d0dae19cc02e807300de07d406892c1012a024402694d30a2607248278123039d01be00180070042003c33686730f2a15d457d806e80e7000c0038021001e19b4069805d8c9a11bc11681d30dfd01362ba8afb193900860068dac801f000c326800f08d601fc016864d00e600b4010804d001e017403081a322a20c9c1f0408180c24544018c03107c10136007846b00061934026807f8d661eac37f8674809b00b4326804d00e70a9c33d40719df641a40088288809b00840078003005a001c02e804d0cde068c06587210e46374c13e8d14809b003c02e809d005a16d42d6804c80bb003c0688225005a16d42d6846b0006001c326809b011a078405b84e900ba35040818dae80d70344326809b024d0086016864d173e00b40078021013a023400185d9000e16340d18cef1b5e01946e980350ac64392026c64d024d0086016864d004247440674021805a003c235864d019e026c0f0890d00b9003e326800f0d6619d4016806b008e008400786b3000619342d685b50432013404e846f00c202e4116802b27e201c437f404d805a013401040718eba028c24884f280d700b401082a901a90086a0b800f805a003ca6a802d054e003c001802d000e193433d858d0b5a16d4068822d247e3454076808a801f003c001802d000e1934038809b25820aa48e880cb0aea4e642c68afb004201fc245825f00e605e4035817305aa30dc61c87bf186901ae04a806a80432bec82c90711ed6008487280011c4501fe038802d15f619348e88575000644fc21481f5194231e43e68c9e80e300b4153807080f334546d78dbf1b923714076803b0502560a038c0710c9a19ea035c1f500d5017e77e829300bd01c601685ad0006193403c80710cde034404e846f0afe01fa038c07914c600b42da85ad001e011c00180070c9a01c4068846f00c215d457d807b03de15fc66583e1221209acae7407b804201ea038c73b18b601c203cc0030852000c003913f0aea2bec03c806b00f7416483680631df901e600181f48043416420f9076801f003c01080d480bf416477e907701c241c2010d4d50059004682a856320d1003e016864d173e000c003858d085a176400780210aea00440698afb045a30c40354011805a03542ba82a927324b040ba809b000e000c2c68021001e176421685b50b5a01e4391869d03ca01fc051910715f6017c71a801080f3041c0358c8518f901ce61881e480e30bfc1d1406b994632843df8c9e804341648368e910f7241c2007c003005a176421685b518b60d8c007857515f6069c5f382db18f1003e016864d001e0aa433c400f800645ac3268115019d000e0168003001e202c23385d717361d4c358864d15464fc42d8864f004209cc3d582310c5e4a8438192d919b21baa010c6b108ce19342eb8aa317364fc42d890d50c9e4e5c0f68c610fb63864058826d046212f40b0400f80061ac4326802d0b6219d2001c003001e4694046400f805a003c0238003120e008419683290656003410a92611bca35dc6a1824103a20b240da404d8552034201ec09529590086233800f00ce03ac01680030c9e19340bb94d50b6a48fc043401995a2441c1ad90e11645003e016800f086a0352007c003005a193c233864d001e00648d2877e803300b4001864d173e00b4007864f0b6a48fc01e400f8666119c32683371bce0b24a044003805a193c233864d054e000c023806701d6013414d902d001e15e400c803107c20f1c1e28bef00f630540b480f8803300b4010826b008e0a9c816836f08ce019c0758019012a0cec25f906e804300b402382a7205a0dbc233806701d6029c009822b004200cc233806701d60344a9f92f1067649c425f8aaa80670a9c81681112581003e326802d009a003c038803105362bec2ba800300e6119c04b806b00660f140474071a5820e5c8e8406b80620a6c15382010c9a08a409c801312520e441bd838f23a207a433e81712366359c0b6400f809a000c03c800f0033019c2338095295a41bc00c848d007b4afc116950a803300b402382a7205a119c03380eb0c9e00f434d8019005a011c153902d08ce019c075864d23a2034404781bb02fa0e8ca7e83a6801f119c01682a700f2013400981390452003c14d8afb0aea000c03380eb008e0204204840f082212a407480710f020e746d992c1092603442779383037a01aa040c02d054e011c115802106621934261848d249901e6026800300f200ce0168047054e40b4233806701d65734135864f0c9a0254a56906f006612f401e869b011e026c63d91d101024afa03cc02d054e000c026836f08ce019c0758047205a029c19d807902622aaa03cc02d0006013409c8047054e40b4254836f08ce019c07580a70676004c114800f05362bec2ba80990822) (ReplayFast.packedGroup 6 0x160c7be4015854a099c0cb830503f60054114404f88ae0a44598811902aa170c027926b27250136026845500da044a079c5650abe3e1206ac11d1ef100d601a943a80bf21cc4ae404b88aa06cc000814a806b012c01a80f28097012c06980d500be535401a8e7f01e311545988ded0b8621dc3e988c92ae1017e01a8e9d01a6035422a94c31192248c02f823500db1044334405f9c6a00d472e404b81e200d601a804b026900d6036811708aa017c2c68421006a052c24a85ee822f012c03680290842000c71a81170243048483541179c6a0aac01480350842196422a939300be052c46188c9118a163437e8923104e049c1008c7b022e3eec6dc82b70299049e2109393118a209c71a8029024e08d40418fac824f4074a338fba822f00a42108565046a3e840bd811680db00a402581bf1ded012e069806d009610840018141024e38d4a6a82ad116222ac41588c508ee114c364946720910506025879508d2027403681bf006a108427081e1024605bc0ce8555220a1254ad14127800601b40df8f1280db115402f858d0096108401a814b092a17bc06a404b81a6000c025909f0096000c0368e3510923f52036c147009701b4234809d006a108432c84552726017c0a588c31192231437e88731246209c0ad80d51c6a0504100804b18f60adc3239477112e170c265847f0fa6103c0f088b5089607c414682e9024e04ba0a0c6fd02c212640418d9902820adc0a4416181063eca0adc4212726115446180350296035471a815b18f60c640bf415b884200d422a814b093a020c7d8414d893205040a4cd39025d051e0df8122827f000c84f41379da612747854135805204ce0019062825f04b432188970d261a443a6857b250904b638d871d0d29049e2f584308147028cab04125a38a3af2091c0031e25048601482351f7d047e7c7860f1ead045ea1f81171185047611a8f2e822f239c269931926ad045614b81f324fa5082088c3692435041e234806d013a088c25d8da32889040e7868b211dc103ee33d843f01d64aba07cc55f1e1903de2af90a481e700a474440f180063a8a051d2a9118100de18282a70372063401b8bd30da6028c1b88791075103761828197023603ca048c0d9007e134c0bd80dd238e214c0ed9152806f0c1401b4025854a010c0cb8305174a08a40128091022d03b62328427295a019c09940e980523be2009c26f002502fe22980be81cf406c6d8801c81cb1afc00186bc8073230c439803881c700a480d40e188ae114c76240dfa076035c85540db912a00a42c18ebe819f00a47b040c7883e3df2062c41f2159030620494b3031d02fe22b90fc81170b042318647052605ac0e1883b011502a60ca84e7015102e60fb9542805f038c863802e816f06bc096408d835e0232047c55f011d02c603f93a5216102be2aa91ee815b00a47a7815f273902ae8c98582815304bc8fa40a784de437204fc5a52bde4cca04cc63b01f5025e58e8913001244e2047c0a92911023615a80ba8117000488c4089a3ae47ba043c41f2135020641d80ba80ff00a4830407d8abe51e203dc0291ded01e615a81d680e74c3c8f74071883e160a00ec29f0b4a0072035c2c1057d01a669f88431699019600190ac80c70adc149816b2409017e01a84212ae501760bd816725fa476202acde71b9d006646488c1124622f400c40318062524a026c16b123d00e66f68eea80430adc32380211bd900ce0018f80806305ac461402d8072058a010d4af0d25000e0018021005900bea0981468023203400840218b62048200cc45f0405005e14a89148023066c0fe400f883e34c2003c45515e9000e00380030042003c3c5800700060084007802d002e00441cb92c08023001c0018021001e1e5400b800700060084007802d01a20274018802f010200b400380030042003c068809d006200bc00b846f08b219342ec842d0022013400c8054806300b400380030042003c00b80d1006600c402a835b049100c6237864d17de00c202ac671072208a2026c07d27d100ce336805c805f19342d685b50cda049a00bc02d002e012c02682a900aa026c00380030042003c960839d0452017c065802f0065017e02a80170c9a11ac04d802d009601344868032802f001c0018021001e1e5402a846b009a001c0018021001e00b432680d5008e034404e806100be01ec8a8806b00e201cc00b822d09d20994135802100c61e4403440639b5e019407680631a2901a603486eb0bce2bca039c26504d601848a8805f013a011c235864d27e257349788069012a23dc2c386a3026e154c153938280e301c433882290026089409c839d0112359c5964071898e161c037c2a7045501ae77d829300e100be193833704f1004682a8e8f20ee3bec008847b005e568202fd0ff22c2029a02ac007000600840078795005a01549608175000e000c010800f00d645843b2857500be01bc2ec842d220e4e5c57d807280df00b402a8afb00d6025400380030042003c3b292c102ea19340268d4f00be15d4154916103ea01e40d58c2680bf416483881ad20d9015600380030042003c3ca802d054e15d4068805500d6001c0018021001e017c57d806f000e000c010800f22c201e604a81f500e5015600380030042003c02f806b22c2441c9cb856f085a176403f805500e7327c63c87c7020d)))) (q (q (ReplayFast.packedGroup 6 0x4dfc0248109014e23d483590991fed007e000800f000e000c831803504de001c2d88229008e029c1ab80648033001c0258e350096001c0018001018a115c0358165009e230c45480190b1a0fbc01f8fd4803300d4000800700060314038806708ae01ac0b288c11186003c15492c10136011c059800d059e02140608095045608a42dd8307073a103c8e880fb0c7212ec44b8019099a007a038c029000e000c090406b800200b2027c007001e012c154804e8097001c0018f13000300d4007804b04de001c2d880470dc64b04154822900d6003c003804b0b6200d413780470dc60aa411581fb04520dbc2f580030bd201c4208800080e318c4187863280d7029c1ab810900cb0e740a8843f026229fa025c457006a0194035808f000210440fa80872146530c23288c90dba52b2000c6470582003c1008457000e19649c9804b0366230c4648009000221cc44b8923051a55cc23f82e90dfa04ba035c457083e558446188c9118221cc49188390582012c0d98d3f025a002400081a52aca16442ce8647014608dc146847f273e1d3417488a080cb00d400780070dc60aa413a404f84ea00d201cc0b3014100b60328006804704fc00340199072115c0038003011a42ea007c0190046003c22b80070006009c67a803b029e410a00cc023001e001c00180350032010c84f82bd03aa4032013c00700064792012c00700060b4a011c0b30142003c00c800705ce00d200ec0290266001a007c023001e008c22b803b029e007481a4023803a115c00380350046475c23c88c11072023c69f81a51e1a0b3c8034023803a115c01380250046530a012c029004a416a013c01d000e00d47778043206a0af40ea8fe8801f00b4a67829d106a20b44408839001d00760458007006a0b9c00e808f1e190076003803505ce0074012802908ae225401c8476804b1194027401d806a001c1738eee8033048c003c00700a63dfc00e8019011601aa00ec4570032001c149823f2155006600380531efe00740138bf3004a535401a805300324e94166935100e1009615294d5006a0064213846514fe52b425f84bb00e6009406e85b3094d01ce01a80070032014c9d282cd008e029ca6a826f00d604a425481510582315c30395a480e3001c07b8571025212a403582c118a901ae00380b10069009e00e8bf329aa001c01381291fa6115c00390b327d5009e01a94d5054a009469580dc803b001c0298f7f0032115c0038035003a03dc23c88c3118221cc41c8073274a01ac00380b7004d01ae0038071208d007601a801900d6001c039801d1fa6427407682bd201501ce00380de80d701ac02980071efd01c6047904c80d7001c00c801d006a40ec84e919101ae061446390ab214a4e94232804f2161007600e8018804f37b4862401d800e00d4029903b1e22035c021810f21560a3c9d290b1009e4b542328026803301fc003cbf7000d003e1608d3f03ba0b7a003c03500d6003c5f9801d00e601c403e83f3274a109c06580bf059a001c320829501e6524c97188c32376580437b801927b23e2a00cc2950c82230c4398145237658044648923056e497408580ef0032133426b84d50171001e01a91571f0a03cc0039489052a0adc7a288c31dea46ec1528191049501f60398053019d01ce035808900e30074a6a8bf280db032c01a401d803a01ac01a800f005201b402991572926230c8dd81431b6e3d72036c01d00a601b4a4988c323764c247a9406d80d60074ac28104803b336c035800f006a01b49d2801c80db01ac01480c3203d007685390371bfa0072007c06b00a601b400780711efa01ac0368cdb001d01c620f95af2a71003e007805300e23e3ca6a807280e300d4029800f083e166c03894d51f0a02b48b28f331186005445495ad0235003e0078453062601f2007c053001e40e40618f8e801f0c4c029841f01560264007939d1ead003e20f856508ae554407a800e815b107c11a40ab80a6047c22b8cf12bc2059400080411f6a230405e8839020102667c280af208101b6029806b01c23c340ac8cdb1d8d01ae0368053006a01ac2b2809900ce11949d284270816170c0c081171f01026601481811ec101ae04c806d00a600d4055806708ca4e94213840b0b863de484f829500d502ae01480d10b063d8a036c0530156159403691ef018d01b602980ad00d902ae04c8053010e06240558583035102b62b280abab5e11ea048c49d0121026601a800d013202ac029827529aa0a3c07380ad274a3df406380da81cf00d4a6a845701ce4e94189809681cf00a4061901a81b7026c1048639226a43b448c803f119211ec2aa81991e5d02ae04c805301b63b0c01a93a501550296052819503820444aca40af80824ffa04ccbf329aa0264029803501361384073846503c218e47c08457052a03ac21394ad0baa195c105819d015e146a075c313018a4d6a073c0292046030c7b44099a9aa00d404d800d09c209d40ce828f0196039c033846501d6078408e94ad0812170c2c284bb00d61e0c28e849501323d4a08ec0350822109c08e40e7806a032c01480e71e9e057c68740e78052039a035c455058201ac49289231106210c46482df1a7e077423c41279e1e4714777411d8626485a068c41320b5028605080d082332e942c094a4822f1154adc9488812f0ad404b910280db) (ReplayFast.packedGroup 6 0x535400340098012000c0224009802a00ec00e946d106a20b443b88390542057415a895d264e11841b480090da200d405a9419009d0056059800501a6006c00e93a50046166c32c80c3002e0044127801480370064158801b0032016c22e8003008a0074017804f189e20ec8dd8037003e001a01bc09b08d6202c0248003008a01a427086390caa128c57c402f803a016c001804526fa13b40d092eb06d2018a00fc64100a9006e00c805b08ba000c022801d016600d400f800500764b34901801b009e0a8c00380a90021007e0018045003a00d400f8065000d007e01a80b326fe02f4147805f009d00760018239001e007402088d500310076020800500d601140198041005e00dc00e8067003d00de0178543002100be00c805b08ba00fc02182a518f61e6c87b806d005e134c01b406d84de0ad414a9283107621cc454932503e208ac2c691c7000d01ae022806b0022150c00c4067893a027a020c06d001e4e94022801100463474020825900cd01b601c800f274a01b427a8045004600cc000859b007e0fc44578919260101b6003806ba9aa0012034c09b0411017e32082b500bd019e14f81f324a221949934065856a06bc23084cd0176497441d4063856a4d144ae405f88c2136486b91f080bb017c41d4055a6ae20ec9b5405189a60172026c45b2bb5012e2318050804b0014069802500220b3cac28044804b010c13a8d01051e0adc022887f08c6012c0268025269e025c0d2891310f6164c2d080691d6a47cc15d40518586445c71c400180020712027c0011ff501360008d8a809700046c740498002376a022c001210100de0009088806b000483e403380023f0a018c001210500be0008ffe805b0004842402980023752013c0011bb100960008fe68047000483f401f8002406200ec00120a10066000904e80230004813400f80023a4a006c0011ed9001e000907a800b3bfc000c01d0002001c001802327a620bc4618005292a429a002c01d0046001401a801100c20064213802512561f4c2ed85d5288a11a40008007000600a402a800f004e003425f84bb25e2361482982932af60f241e181b125b642d480686b70192007c8104025803a003c0008027000e000c0118fd5093a0332011c00f0002008a00fc7350eca1bac957802e801f00040038003003a00a40088055006a0184002800d0032109c3e985d50bb6003c012801f008a24ac09e9323014e04ec853885d2019007e0078001004a007401d800700063f54853818308a6567a007c005003200d421380110fa61754a2284690002001c001802900aa027400684e10976083c007819b0f1d003e00380030002006400782d9002200d4234801d007601847ea8293290e060c41a88331102217c0f590b4801f001c0088001000600a402a8005006a109c3e99445097612fc2ed800e803b000400f80108033000400e401180220006000802d009a0062017c4eb0ec500b6016800108aa00ec0a780d1022500b60168031000100b60008019009a00a482e8001000e006404e8455000a11b427081e10c720adc0318113022a0f6c07191cf0f1203f200cc0a10001003e0038005001a1adc3c4856d22ba0eec1c9920e800300d400080cb001e00d400091e308aa0064002400f806a0004065803500021154002800f01f2006623c88c9124601ec2138668801f001c000809d000a003401a846d025600a4035807b14fe041c25d80f11dde011c13782a71b650006000800f035200647bc8f7b00ee522200cc001001e06a422a8005006a00a4a448f611192019c2138465124657fa007c035000e0b9c0074005800a00b40028019005e107c01d8027006500be0028019083e00ec01780250067568423d402f800a001c0018019083e32fc16c805108f500660028019003f001c001806d1e2500660028011800200cc0034005800a004400f845502260012008c0a1000b00d422a8007001a00a40088019005e032c8c9806b2726230c46488c11246001401b864728ee225c2e18ee1006a001c153830500c2011c00684d3164203a478b84690fa6103c04a8093097604e4113860504f65152002c455002200bc01a80cb2326478c9c988c311ce232449188a910e604dc78793eb02960fac6848d051daa00142c8859d0c8e0adc11b80a300ea1a3c14684cf11424e7a017c0110002001c063800f1c6a000406a4019806a013c00380491c6a000406380d5002300a4003800d006a012c0238065013a0184065806b0032004423482a70f2a00ba008c0190052012c0328035019601ac00384551df6028c26582a70f2a066c18280110a360eac3fd80e48033012c03280350196464c0388029272601ac46489231182018404e8047000e11540068f0f1d9e191ca3b84690146170c26582a70fa6103c0f080950032194476b8b211d964aec1b0810c80e300a49c98035019601ac464892311820184003845527d63bdc24a84690c8e51dc2e192bb0fa6103c00c810280d7379c68a4065806a012c02380071a02003a025c0350096013e06581268097001c01a82e7009300040928ec6805f066c1828cd5005e00441d483ab02a603943fd86df0ec2081200fc04d03e9006600382a708d2027401a8047001a04ac25d8605012a36ca007cec3000300e40008035001e011c0038003005200642d8826f00964b041548229003e)) (q (ReplayFast.packedGroup 4 0x4c0058e350089002e002863b0582118c005804e8027004c00280b3008a00cc00b804f01b2069487d90ef1a7d005e16780d2802700142318013053e009c0148b3100960a64010809700f24b54a47805900ae0efc12a927e802700cc0098185001202cc16680050582004400b8191009d005e1528295166d004e002863b0582118c005400f856a13b49be92eb03420da402e80ba801706949ab8080800b0024018400180a60004002800f29aa002a007c001000a002c065800f0552001c71a8c7b0066013c6b0809100a221342c68567188a00b2005c0310002001406580110106003a000c7b3008a0274018803b002e11b40c980110c8e0a4ca43883510ee443c0f881bf00c2011c01580010016004c052804e802705ac48f887d05260adc0ab88b5054e004c011804d05be00641ed8409005a104465f40138b62004a005c09d08da04ac8cb81528003011c14980310076521c41a8877221e07c40058831108a20dc2368007030e006c00080330e9e03fc2c682f7054e08ba00dc04700c20a4c018910f03e207e402784d316be0a9ca528119007a006200bc03b008a00c401a845f002e00440df801b004605ac15b8293290e246c43e82dd106217c42fb88ab0971006e023803b0b6209bc1499487106a21dc88781f100dd005e0c98030802b) (q (ReplayFast.packedGroup 1 0x4002c00d00160014003800900620014059820100720092005c0110dc60054002c6e3000a004c231800b002e003c01a8065002f011471a80128017) (ReplayFast.packedGroup 0 0xa000400180528003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33534 : (runProg 6 (evenMask 217) (s33534,get4 s33534 0) p33534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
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
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h34 h38 h44 h56 h72 h80 h85 h94 h98 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,(R Z7374 u104 104),(R u1 Z3 1)⟩,⟨Z883,(R Z4356 u56 56),Z883,Z883⟩,⟨(R Z1787 u33 33),Z5402,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2668 u56 56),(R (R Z6637 u44 44) u108 108),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u72 Z173 72),Z3550,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u72 Z173 72)⟩,⟨(R u21 Z1051 21),Z4588,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u57 Z2074 57),(R Z5734 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2817,Z6800,Z2817,Z2817⟩⟩,⟨⟨Z485,Z3780,Z485,Z485⟩,⟨(R u94 Z1345 94),Z4986,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨(R u57 Z2956 57),(R Z7010 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z680,Z4124,Z680,Z680⟩,⟨(R u94 Z1530 94),(R Z5174 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u121 Z2516 121),Z6286,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u94 Z3193 94),(R (R Z7156 u44 44) u108 108),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3349,Z7535,(R u65 Z29 65)⟩,⟨Z925,Z4420,Z925,Z925⟩,⟨(R u34 Z1831 34),Z5461,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2688,Z6665,Z2688,Z2688⟩⟩,⟨⟨Z247,Z3596,(R (R Z7822 u44 44) u108 108),Z247⟩,⟨(R u24 Z1111 24),Z4656,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2140 u44 44),Z5772,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2845,(R (R Z6866 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z511,Z3823,Z511,Z511⟩,⟨(R u91 Z1379 91),Z5073,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R (R Z6076 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7028,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4180,Z724,Z724⟩,⟨(R u94 Z1547 94),Z5201,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u34 Z2558 34),Z6384,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3234,Z7179,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3388,Z7552,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z970 91),Z4488,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1897 101),Z5506,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6723 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z332 72),Z3689,Z7839,(R u72 Z332 72)⟩,⟨(R u24 Z1158 24),Z4704,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2217 u108 108),(R Z5812 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2915 57),(R Z6893 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z576 16),Z3863,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1396 27),(R Z5098 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,Z6136,Z2418,Z2418⟩,⟨(R Z3103 u108 108),(R (R Z7061 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z765,Z4244,Z765,Z765⟩,⟨(R u91 Z1580 91),Z5293,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2593 u98 98),Z6581,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3267,Z7264,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3475,(R (R Z7779 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z1008 24),(R Z4540 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1973 37),(R Z5582 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6759,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3724,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4918,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u101 Z2304 101),(R Z5871 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4060,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1428 91),Z5135,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2445 16),(R (R Z6207 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u121 Z3150 121),(R (R Z7138 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4300 u56 56),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5366,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2641,(R Z6608 u104 104),Z2641,Z2641⟩,⟨Z3297,Z7284,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R (R Z7379 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z896,Z4372,Z896,Z896⟩,⟨Z1813,(R Z5408 u56 56),Z1813,Z1813⟩,⟨Z2675,(R (R Z6642 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z178 72),Z3566,(R Z7804 u104 104),(R u72 Z178 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4604,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z5740,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2825,(R (R Z6849 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z497,Z3789,Z497,Z497⟩,⟨(R u94 Z1352 94),Z5020,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2353 u38 38),Z6035,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2976 121),(R Z7015 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z689,Z4140,Z689,Z689⟩,⟨(R u94 Z1534 94),Z5178,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u121 Z2532 121),Z6368,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3198,Z7160,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R Z7540 u104 104),(R u65 Z33 65)⟩,⟨Z931,Z4436,Z931,Z931⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5467,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2692,Z6672,Z2692,Z2692⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3633,(R (R Z7826 u44 44) u108 108),(R (R Z272 u5 5) u38 38)⟩,⟨Z1140,Z4664,Z1140,Z1140⟩,⟨(R (R Z2165 u98 98) u108 108),Z5776,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2855,Z6870,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z528 27),Z3833,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1383 91),Z5079,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2394,Z6084,Z2394,Z2394⟩,⟨Z3052,Z7037,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z729 16),Z4196,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u94 Z1551 94),Z5240,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2563,Z6394,Z2563,Z2563⟩,⟨Z3241,Z7186,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,Z7559,(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4502,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),Z5527,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6734,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z352,Z3694,Z7849,Z352⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4716 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2222,Z5840,Z2222,Z2222⟩,⟨(R u57 Z2925 57),Z6898,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z593,Z3873,Z593,Z593⟩,⟨(R u27 Z1400 27),Z5106,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,Z6146,Z2427,Z2427⟩,⟨(R u57 Z3111 57),Z7065,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4260,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1590 91),Z5297,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2600,Z6588,Z2600,Z2600⟩,⟨Z3274,(R Z7269 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3508,Z7783,(R u65 Z125 65)⟩,⟨Z1025,Z4548,Z1025,Z1025⟩,⟨(R u101 Z1997 101),Z5616,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2783,Z6763,Z2783,Z2783⟩⟩,⟨⟨Z455,Z3746,Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4930,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),Z5965,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2944 121),Z6931,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z660,Z4074,Z660,Z660⟩,⟨Z1447,Z5148,Z1447,Z1447⟩,⟨(R u16 Z2455 16),Z6232,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3172,Z7143,Z3172,Z3172⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4316,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u34 Z1726 34),Z5376,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2646,(R Z6614 u104 104),Z2646,Z2646⟩,⟨Z3301,(R (R Z7313 u44 44) u108 108),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,Z7389,(R u65 Z20 65)⟩,⟨Z906,Z4392,Z906,Z906⟩,⟨Z1818,Z5415,Z1818,Z1818⟩,⟨Z2679,(R (R Z6647 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z184 72),Z3572,(R Z7811 u104 104),(R u72 Z184 72)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4620,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u121 Z2109 121),Z5754,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2829 u56 56),Z6855,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z501,Z3799,Z501,Z501⟩,⟨(R u27 Z1365 27),Z5060,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2368,Z6046,Z2368,Z2368⟩,⟨(R u121 Z2980 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4152,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1539 94),(R Z5187 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u34 Z2544 34),(R Z6372 u104 104),(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨(R u94 Z3202 94),Z7164,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R Z7544 u104 104),(R u1 Z37 1)⟩,⟨Z935,(R Z4456 u56 56),Z935,Z935⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5477 u56 56),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2696,Z6678,Z2696,Z2696⟩⟩,⟨⟨(R Z298 u102 102),Z3641,(R (R Z7830 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4672,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2170,Z5782,Z2170,Z2170⟩,⟨Z2886,Z6874,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z548 91),Z3840,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),(R Z5084 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,Z6102,Z2404,Z2404⟩,⟨(R Z3076 u44 44),Z7047,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 Z734 16),Z4208,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1559 27),Z5251,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2580,(R (R Z6573 u44 44) u108 108),Z2580,Z2580⟩,⟨Z3251,(R (R Z7208 u44 44) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R Z7770 u104 104),(R u1 Z89 1)⟩,⟨(R u24 Z990 24),Z4516,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1959 37),Z5544,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2734 101),Z6745,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3708,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1199 u88 88),Z4726,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z2284 37),Z5851,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2931 121),(R Z6909 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3879,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1404 27),Z5115,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2432,Z6158,Z2432,Z2432⟩,⟨(R u57 Z3123 57),(R Z7087 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z776,Z4276,Z776,Z776⟩,⟨(R u91 Z1597 91),Z5313,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2618,Z6598,Z2618,Z2618⟩,⟨Z3283,(R (R Z7274 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,Z7790,(R u65 Z130 65)⟩,⟨Z1035,Z4560,Z1035,Z1035⟩,⟨Z2016,Z5690,Z2016,Z2016⟩,⟨Z2794,(R (R Z6772 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z469,Z3752,Z469,Z469⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4945,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R Z5997 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2948 57),Z6953,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z669,Z4088,Z669,Z669⟩,⟨(R u94 Z1476 94),Z5155,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6258,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨(R Z3181 u30 30),(R Z7147 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z830,Z4332,Z830,Z830⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5381,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2651,(R Z6626 u104 104),Z2651,Z2651⟩,⟨Z3305,Z7318,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7531 u104 104),(R u65 Z24 65)⟩,⟨Z916,(R Z4406 u56 56),Z916,Z916⟩,⟨Z1824,Z5424,Z1824,Z1824⟩,⟨Z2684,Z6657,Z2684,Z2684⟩⟩,⟨⟨Z191,Z3578,(R (R Z7818 u44 44) u108 108),Z191⟩,⟨(R u21 Z1102 21),Z4640,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u34 Z2126 34),Z5767,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨Z2837,(R Z6859 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,⟨(R u27 Z1372 27),Z5066,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2377 u102 102),(R Z6072 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7023,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z715,Z4168,Z715,Z715⟩,⟨(R u94 Z1543 94),Z5191,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2552,Z6377,Z2552,Z2552⟩,⟨Z3211,Z7169,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R (R Z7548 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u27 Z954 27),Z4472,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5493,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2700,Z6698,Z2700,Z2700⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3663,Z7834,(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1154 24),Z4688,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2195 u44 44),Z5787,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6879,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,⟨(R u91 Z1392 91),Z5089,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z6114,Z2411,Z2411⟩,⟨(R Z3099 u108 108),Z7051,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z750,Z4224,Z750,Z750⟩,⟨(R u27 Z1566 27),Z5278,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2589,Z6577,Z2589,Z2589⟩,⟨Z3262,(R (R Z7258 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z7775 u104 104),(R u1 Z100 1)⟩,⟨(R u24 Z1002 24),Z4528,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1969 37),(R Z5568 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,Z6755,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z411 1),Z3718,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1206 24),Z4908,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2291 37),(R Z5857 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2936 121),Z6913,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z621,Z3883,Z621,Z621⟩,⟨(R u91 Z1424 91),Z5131,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,(R Z6201 u104 104),Z2438,Z2438⟩,⟨(R u121 Z3138 121),Z7091,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4288,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5328,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2627,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2627,Z2627⟩,⟨Z3293,Z7279,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3525,Z7795,(R Z164 u8 8)⟩,⟨(R Z1040 u88 88),(R Z4576 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5710,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2803 u102 102),Z6777,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z478,Z3769,Z478,Z478⟩,⟨(R Z1329 u30 30),Z4963,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2335,Z6006,Z2335,Z2335⟩,⟨(R u57 Z2952 57),Z7003,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4108 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1499 u85 85),Z5165,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6269,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3186,(R (R Z7152 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z859 65),Z4344,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1774,Z5398,Z1774,Z1774⟩,⟨Z2661,(R (R Z6631 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3309,Z7369,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3314,(R Z7376 u104 104),(R u1 Z5 1)⟩,⟨Z885,Z4360,Z885,Z885⟩,⟨(R Z1788 u33 33),Z5403,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2670 u56 56),(R (R Z6638 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u72 Z174 72),Z3551,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u72 Z174 72)⟩,⟨(R u21 Z1057 21),Z4592,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2076 57),Z5735,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2819,Z6801,Z2819,Z2819⟩⟩,⟨⟨Z488,Z3784,Z488,Z488⟩,⟨Z1347,Z4990,Z1347,Z1347⟩,⟨Z2348,Z6026,Z2348,Z2348⟩,⟨(R u121 Z2973 121),(R Z7011 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4128,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1531 94),Z5175,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u121 Z2523 121),Z6288,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u94 Z3194 94),(R (R Z7157 u44 44) u108 108),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7537,(R u65 Z30 65)⟩,⟨Z927,Z4424,Z927,Z927⟩,⟨(R u34 Z1834 34),Z5462,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2689,Z6666,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3613,(R (R Z7823 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1114,(R Z4658 u56 56),Z1114,Z1114⟩,⟨Z2150,Z5773,Z2150,Z2150⟩,⟨Z2850,(R (R Z6867 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,⟨(R u91 Z1380 91),Z5074,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,Z6078,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7030,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4184,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u94 Z1548 94),Z5205,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2559,Z6388,Z2559,Z2559⟩,⟨Z3237,(R (R Z7181 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,Z7555,(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4492,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z5507,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2712 37),(R (R Z6724 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z333 72),Z3690,Z7843,(R u72 Z333 72)⟩,⟨(R u21 Z1164 21),Z4708,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2219 u108 108),(R Z5813 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2918 57),(R (R Z6894 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z577 16),Z3864,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1397 27),Z5100,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,(R Z6138 u104 104),Z2420,Z2420⟩,⟨Z3105,Z7062,Z3105,Z3105⟩⟩,⟨⟨Z768,Z4248,Z768,Z768⟩,⟨(R u91 Z1584 91),(R Z5294 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z6582,Z2594,Z2594⟩,⟨Z3268,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R (R Z7780 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1013,Z4542,Z1013,Z1013⟩,⟨(R u37 Z1974 37),Z5591,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6760,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3739,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4921,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u101 Z2307 101),Z5943,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2941 121),Z6926,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4064,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1429 91),Z5136,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R (R Z6208 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3155,Z7139,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z793 16),Z4304,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5370,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,(R Z6609 u104 104),Z2642,Z2642⟩,⟨Z3298,Z7288,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R (R Z7380 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z898,Z4380,Z898,Z898⟩,⟨Z1814,Z5409,Z1814,Z1814⟩,⟨Z2676,(R (R Z6644 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u72 Z179 72),Z3568,(R Z7807 u104 104),(R u72 Z179 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4608 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z5750,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2826,Z6850,Z2826,Z2826⟩⟩,⟨⟨Z498,Z3791,Z498,Z498⟩,⟨Z1357,Z5036,Z1357,Z1357⟩,⟨(R Z2354 u38 38),Z6036,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z702,Z4144,Z702,Z702⟩,⟨(R u94 Z1536 94),Z5180,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2537,(R Z6369 u104 104),Z2537,Z2537⟩,⟨(R u94 Z3199 94),Z7161,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R Z7541 u104 104),(R u65 Z34 65)⟩,⟨Z932,Z4444,Z932,Z932⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5468,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2693,Z6673,Z2693,Z2693⟩⟩,⟨⟨(R u72 Z284 72),Z3635,(R (R Z7827 u44 44) u108 108),(R u72 Z284 72)⟩,⟨(R u94 Z1141 94),Z4666,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5778,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2856,Z6871,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z531 27),Z3835,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),Z5081,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2398,Z6086,Z2398,Z2398⟩,⟨(R Z3073 u44 44),Z7039,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u16 Z731 16),Z4198,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u94 Z1552 94),Z5241,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2568,Z6398,Z2568,Z2568⟩,⟨Z3245,Z7187,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,Z7560,(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1903 101),(R Z5528 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6740 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 Z380 72),Z3696,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4720 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2276,(R Z5847 u56 56),Z2276,Z2276⟩,⟨(R u57 Z2928 57),Z6901,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z605,Z3874,Z605,Z605⟩,⟨(R u27 Z1401 27),Z5108,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2428,Z6147,Z2428,Z2428⟩,⟨(R u57 Z3112 57),Z7066,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4264,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1591 91),Z5300,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2606,Z6590,Z2606,Z2606⟩,⟨Z3276,(R Z7271 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3509,Z7785,(R u65 Z126 65)⟩,⟨Z1029,Z4550,Z1029,Z1029⟩,⟨(R u101 Z1998 101),Z5671,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2784,Z6765,Z2784,Z2784⟩⟩,⟨⟨Z459,Z3747,Z459,Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4931,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),Z5974,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2945 121),Z6950,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z665,Z4076,Z665,Z665⟩,⟨(R u21 Z1461 21),Z5150,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2456 u44 44),Z6237,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3175,Z7144,Z3175,Z3175⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4320,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5377,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2647,(R Z6616 u104 104),Z2647,Z2647⟩,⟨Z3302,Z7314,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7390,(R u65 Z21 65)⟩,⟨Z908,Z4396,Z908,Z908⟩,⟨(R u34 Z1819 34),Z5416,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2680,(R (R Z6650 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u72 Z185 72),Z3574,(R Z7812 u104 104),(R u72 Z185 72)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4624,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z2112,(R Z5757 u56 56),Z2112,Z2112⟩,⟨(R Z2830 u56 56),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z504,Z3810,Z504,Z504⟩,⟨(R u27 Z1367 27),Z5061,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2371,Z6066,Z2371,Z2371⟩,⟨(R u121 Z2981 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z706,Z4156,Z706,Z706⟩,⟨(R u94 Z1540 94),(R Z5188 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u34 Z2547 34),(R (R Z6373 u44 44) u108 108),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨(R u94 Z3203 94),Z7165,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R Z7545 u104 104),(R u1 Z38 1)⟩,⟨Z936,Z4460,Z936,Z936⟩,⟨(R u37 Z1879 37),(R Z5490 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2697,Z6682,Z2697,Z2697⟩⟩,⟨⟨Z300,Z3642,(R (R Z7831 u44 44) u108 108),Z300⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4676,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2181,(R Z5783 u56 56),Z2181,Z2181⟩,⟨Z2887,Z6875,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z554 91),Z3841,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z5085,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,Z6103,Z2406,Z2406⟩,⟨(R Z3077 u44 44),Z7048,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z737,Z4212,Z737,Z737⟩,⟨(R u27 Z1560 27),Z5253,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2582,(R (R Z6574 u44 44) u108 108),Z2582,Z2582⟩,⟨Z3258,Z7209,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3441,(R Z7771 u104 104),(R u1 Z90 1)⟩,⟨(R u24 Z995 24),Z4520,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1960 37),Z5550,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2738 101),Z6746,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3712,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1200 u85 85),Z4728,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2285 37),Z5852,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2932 121),(R (R Z6910 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3880,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1421 91),Z5122,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,Z6166,Z2434,Z2434⟩,⟨(R u121 Z3132 121),(R (R Z7088 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4280,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1598 91),Z5315,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2621,Z6600,Z2621,Z2621⟩,⟨(R Z3289 u56 56),(R (R Z7275 u44 44) u108 108),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨Z141,Z3519,Z7791,Z141⟩,⟨(R Z1036 u88 88),Z4564,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5699,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2797,Z6773,Z2797,Z2797⟩⟩,⟨⟨Z471,Z3756,Z471,Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4956,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2325,(R Z5998 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2949 57),Z6954,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z670,Z4092,Z670,Z670⟩,⟨(R u94 Z1477 94),Z5156,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6260,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨(R Z3182 u30 30),(R Z7148 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4336,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨Z2655,(R Z6628 u104 104),Z2655,Z2655⟩,⟨Z3306,(R (R Z7363 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3340,(R (R Z7532 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z918,(R Z4408 u56 56),Z918,Z918⟩,⟨Z1825,(R Z5427 u56 56),Z1825,Z1825⟩,⟨Z2685,Z6658,Z2685,Z2685⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3579,(R (R Z7819 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1105 21),Z4644,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u34 Z2134 34),Z5769,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z2839,(R Z6862 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z508,Z3817,Z508,Z508⟩,⟨(R u27 Z1374 27),Z5067,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2379 u102 102),(R (R Z6073 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7025,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4172,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1544 94),Z5193,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u34 Z2553 34),Z6378,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3219,Z7170,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3384,(R (R Z7549 u44 44) u108 108),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u27 Z956 27),Z4476,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1894 101),Z5500,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2703 37),Z6710,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3665,Z7835,(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1155 24),Z4692,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2207,Z5788,Z2207,Z2207⟩,⟨(R (R Z2909 u88 88) u104 104),Z6880,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨(R u91 Z1393 91),Z5090,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,Z6115,Z2414,Z2414⟩,⟨Z3100,Z7052,Z3100,Z3100⟩⟩,⟨⟨Z761,Z4228,Z761,Z761⟩,⟨(R u27 Z1570 27),(R Z5281 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2590 u98 98),Z6578,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3263,Z7259,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3469,(R (R Z7776 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1005,Z4532,Z1005,Z1005⟩,⟨(R u37 Z1970 37),Z5569,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2758,(R Z6756 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z415 1),Z3719,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1212 24),Z4909,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z2294 37),(R Z5863 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2937 121),Z6916,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z630,Z3885,Z630,Z630⟩,⟨(R u91 Z1425 91),Z5132,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2439 16),(R Z6202 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u121 Z3142 121),Z7092,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4292,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5341,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2630,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2630,Z2630⟩,⟨Z3294,Z7280,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3545,(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z166 u8 8)⟩,⟨(R Z1041 u88 88),Z4580,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5713 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z2804 u102 102),Z6797,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z480,Z3773,Z480,Z480⟩,⟨(R Z1330 u30 30),(R Z4975 u56 56),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2339,Z6007,Z2339,Z2339⟩,⟨(R u57 Z2953 57),Z7005,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4112,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1527 94),Z5171,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u57 Z2490 57),Z6273,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3187,(R (R Z7153 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z866 65),Z4348,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1775,(R Z5399 u56 56),Z1775,Z1775⟩,⟨Z2662,(R (R Z6632 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3310,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3315,(R (R Z7377 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z892,Z4364,Z892,Z892⟩,⟨Z1811,(R Z5404 u56 56),Z1811,Z1811⟩,⟨(R Z2672 u56 56),(R (R Z6639 u44 44) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z175,Z3563,(R (R (R Z7802 u44 44) u104 104) u108 108),Z175⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4596,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2086 u33 33),Z5736,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2823,Z6804,Z2823,Z2823⟩⟩,⟨⟨Z489,Z3786,Z489,Z489⟩,⟨(R u94 Z1350 94),Z4995,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2350 u38 38),Z6033,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2974 121),(R Z7012 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4132,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u94 Z1532 94),Z5176,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u121 Z2525 121),Z6290,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3195,Z7158,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z7538,(R u65 Z31 65)⟩,⟨Z929,Z4428,Z929,Z929⟩,⟨Z1837,Z5463,Z1837,Z1837⟩,⟨Z2690,Z6667,Z2690,Z2690⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3620,(R (R Z7824 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u94 Z1138 94),(R Z4660 u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2162,Z5774,Z2162,Z2162⟩,⟨Z2853,(R (R Z6868 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z518 27),Z3825,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),Z5076,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,Z6080,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7032,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4188,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u94 Z1549 94),Z5208,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u34 Z2560 34),Z6392,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3239,Z7182,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,Z7556,(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z4496,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z5508,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2714 37),Z6726,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z334 72),Z3691,Z7846,(R u72 Z334 72)⟩,⟨Z1193,(R Z4710 u56 56),Z1193,Z1193⟩,⟨(R Z2220 u108 108),Z5815,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2923 57),Z6896,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u16 Z582 16),Z3866,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1398 27),Z5101,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,(R (R Z6141 u44 44) u108 108),Z2421,Z2421⟩,⟨(R u57 Z3106 57),Z7063,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,Z4252,Z770,Z770⟩,⟨(R u91 Z1585 91),Z5295,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2597,Z6584,Z2597,Z2597⟩,⟨Z3270,(R Z7266 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R (R Z7781 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1018,Z4544,Z1018,Z1018⟩,⟨(R u101 Z1995 101),Z5595,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6761,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3742,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,Z4924,Z1254,Z1254⟩,⟨(R u101 Z2310 101),Z5961,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2942 121),Z6927,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4068,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1430 91),Z5141,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u16 Z2450 16),Z6210,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3158,Z7140,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z796 16),Z4308,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5372,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,(R Z6610 u104 104),Z2644,Z2644⟩,⟨Z3299,Z7290,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3319,(R (R Z7381 u44 44) u108 108),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z901,Z4384,Z901,Z901⟩,⟨Z1815,(R Z5412 u56 56),Z1815,Z1815⟩,⟨Z2677,(R (R Z6645 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u72 Z180 72),Z3569,(R Z7808 u104 104),(R u72 Z180 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4612,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2102 121),Z5751,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2827 u56 56),Z6851,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z499,Z3792,Z499,Z499⟩,⟨(R u27 Z1362 27),Z5037,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2355 u38 38),Z6038,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4148,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1537 94),(R Z5183 u56 56),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2541,(R Z6370 u104 104),Z2541,Z2541⟩,⟨(R u94 Z3200 94),Z7162,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z7542 u104 104),Z35⟩,⟨Z933,Z4448,Z933,Z933⟩,⟨(R (R Z1867 u98 98) u104 104),Z5470,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2694,Z6674,Z2694,Z2694⟩⟩,⟨⟨(R u72 Z285 72),Z3637,(R (R Z7828 u44 44) u108 108),(R u72 Z285 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4668,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2168 u98 98),(R Z5779 u56 56),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2857,Z6872,Z2857,Z2857⟩⟩,⟨⟨Z534,Z3837,Z534,Z534⟩,⟨(R u91 Z1385 91),Z5082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6098,Z2401,Z2401⟩,⟨Z3074,(R Z7045 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z732 16),Z4200,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1554 27),Z5242,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R Z6570 u104 104),Z2574,Z2574⟩,⟨Z3246,Z7206,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,Z7564,(R u65 Z69 65)⟩,⟨Z985,Z4508,Z985,Z985⟩,⟨(R (R u101 Z1904 101) u102 102),Z5529,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2729 101),Z6742,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3701,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4722,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),(R Z5848 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2929 57),Z6903,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z612 u80 80),Z3875,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1402 27),(R Z5111 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,Z6148,Z2429,Z2429⟩,⟨(R u57 Z3117 57),Z7067,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4268,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1592 91),Z5304,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2615,Z6594,Z2615,Z2615⟩,⟨Z3277,(R (R Z7272 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,Z7786,(R u65 Z127 65)⟩,⟨Z1030,Z4552,Z1030,Z1030⟩,⟨(R u101 Z1999 101),(R Z5676 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2790,Z6770,Z2790,Z2790⟩⟩,⟨⟨Z462,Z3749,Z462,Z462⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4932,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),Z5994,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2946,(R Z6951 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z666,Z4080,Z666,Z666⟩,⟨(R u21 Z1467 21),Z5151,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2464,Z6238,Z2464,Z2464⟩,⟨Z3179,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4324,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R Z5378 u56 56),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨Z2649,(R Z6618 u104 104),Z2649,Z2649⟩,⟨Z3303,Z7315,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z7393,(R u65 Z22 65)⟩,⟨Z911,Z4400,Z911,Z911⟩,⟨(R u34 Z1821 34),Z5417,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2681,(R (R Z6652 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z186 72),Z3575,(R Z7813 u104 104),(R u72 Z186 72)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4628,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨Z2117,Z5759,Z2117,Z2117⟩,⟨(R Z2831 u56 56),(R Z6857 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z505,Z3811,Z505,Z505⟩,⟨(R u27 Z1368 27),Z5064,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2374,Z6068,Z2374,Z2374⟩,⟨(R u121 Z2982 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4160,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1541 94),(R Z5189 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2548,(R (R Z6374 u44 44) u108 108),Z2548,Z2548⟩,⟨(R u94 Z3204 94),Z7167,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3378,(R (R Z7546 u44 44) u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u27 Z941 27),Z4464,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5491,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2698,Z6686,Z2698,Z2698⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3645,(R (R Z7832 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4680 u56 56),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2193 u44 44),(R Z5784 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2890,Z6876,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2408,Z6106,Z2408,Z2408⟩,⟨Z3089,Z7049,Z3089,Z3089⟩⟩,⟨⟨Z739,Z4216,Z739,Z739⟩,⟨(R u27 Z1564 27),Z5255,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2585,(R (R Z6575 u44 44) u108 108),Z2585,Z2585⟩,⟨Z3259,Z7210,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3443,(R Z7772 u104 104),(R u1 Z92 1)⟩,⟨(R u24 Z1000 24),Z4524,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1961 37),Z5552,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2740 101),Z6748,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3713,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z4732,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z2287 37),(R Z5853 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2933 121),Z6911,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3881,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1422 91),(R Z5123 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩,⟨(R u121 Z3136 121),Z7089,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4284,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1606,Z5317,Z1606,Z1606⟩,⟨Z2623,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2623,Z2623⟩,⟨Z3291,(R (R Z7276 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z161,Z3521,Z7792,Z161⟩,⟨(R Z1037 u88 88),Z4568,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5703 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2800 u102 102),Z6775,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4957,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,(R Z5999 u104 104),Z2329,Z2329⟩,⟨(R u57 Z2950 57),(R Z7001 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,⟨(R u94 Z1483 94),(R Z5161 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6261 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R Z3183 u30 30),(R Z7149 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4340,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1771,(R Z5386 u56 56),Z1771,Z1771⟩,⟨Z2656,(R (R Z6629 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3307,Z7364,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,Z7533,(R u65 Z26 65)⟩,⟨Z922,Z4412,Z922,Z922⟩,⟨Z1828,(R Z5439 u56 56),Z1828,Z1828⟩,⟨Z2686,Z6659,Z2686,Z2686⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,(R (R Z7820 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1107 24),Z4648,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u34 Z2135 34),(R Z5770 u56 56),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2840,(R (R Z6863 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z509,Z3818,Z509,Z509⟩,⟨(R u27 Z1377 27),(R Z5069 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2380 u102 102),(R (R Z6074 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7026,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4176 u56 56),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1545 94),Z5195,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u34 Z2555 34),Z6380,(R u34 Z2555 34),(R u34 Z2555 34)⟩,⟨Z3232,Z7171,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R (R Z7550 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z4480,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1895 101),(R Z5504 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2706 37),Z6714,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3668,Z7836,(R Z326 u5 5)⟩,⟨(R u24 Z1156 24),(R Z4696 u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2211,(R Z5807 u56 56),Z2211,Z2211⟩,⟨(R (R Z2910 u88 88) u104 104),Z6887,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z566 16),Z3861,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1394,Z5092,Z1394,Z1394⟩,⟨Z2415,Z6116,Z2415,Z2415⟩,⟨(R Z3101 u108 108),Z7054,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z763,Z4232,Z763,Z763⟩,⟨(R u27 Z1571 27),Z5285,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2591 u98 98),Z6579,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3264,Z7261,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3470,(R (R Z7777 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u24 Z1006 24),Z4536,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1971 37),Z5570,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2771,(R (R Z6757 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z417 1),Z3721,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4915,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u37 Z2296 37),(R Z5864 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2938 121),Z6918,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z639 u5 5),Z3891,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1426 91),Z5133,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2443,(R (R Z6205 u44 44) u108 108),Z2443,Z2443⟩,⟨(R u121 Z3143 121),Z7093,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4296,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 Z1636 94),Z5356,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2632,(R Z6605 u104 104),Z2632,Z2632⟩,⟨Z3295,Z7281,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3546,(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z167 u8 8)⟩,⟨(R u21 Z1044 21),Z4584,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2067 57),Z5714,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2805 u102 102),(R Z6798 u104 104),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,⟨Z1331,Z4979,Z1331,Z1331⟩,⟨Z2341,Z6014,Z2341,Z2341⟩,⟨(R u57 Z2954 57),Z7008,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z676,Z4116,Z676,Z676⟩,⟨(R u94 Z1528 94),Z5172,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u57 Z2493 57),Z6277,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u94 Z3188 94),(R (R Z7154 u44 44) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u65 Z872 65),Z4352,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1784,Z5400,Z1784,Z1784⟩,⟨Z2663,(R (R Z6633 u44 44) u108 108),Z2663,Z2663⟩,⟨Z3311,(R Z7371 u104 104),Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3316,(R (R Z7378 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z894,Z4368,Z894,Z894⟩,⟨Z1812,Z5405,Z1812,Z1812⟩,⟨Z2674,(R (R Z6640 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z176,Z3564,(R Z7803 u104 104),Z176⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4600,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z5737,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,(R Z6848 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z495,Z3787,Z495,Z495⟩,⟨(R u94 Z1351 94),Z4999,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2351 u38 38),Z6034,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2975 121),(R Z7013 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4136,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1533 94),Z5177,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2529 121),Z6366,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u94 Z3197 94),Z7159,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R (R (R Z7539 u44 44) u104 104) u108 108),(R u65 Z32 65)⟩,⟨Z930,Z4432,Z930,Z930⟩,⟨Z1854,Z5466,Z1854,Z1854⟩,⟨Z2691,Z6670,Z2691,Z2691⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3632,(R (R Z7825 u44 44) u108 108),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u94 Z1139 94),Z4662,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5775 u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2854,Z6869,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z522 27),Z3830,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),Z5078,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,Z6082,Z2392,Z2392⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7034,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4192,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u94 Z1550 94),Z5235,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u34 Z2561 34),Z6393,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3240,Z7184,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,Z7558,(R u65 Z64 65)⟩,⟨(R u91 Z977 91),(R Z4500 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R Z5517 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6730,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u72 Z335 72),Z3692,Z7847,(R u72 Z335 72)⟩,⟨Z1194,(R Z4712 u56 56),Z1194,Z1194⟩,⟨(R Z2221 u108 108),Z5829,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2924 57),Z6897,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z589 u44 44),Z3868,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z5103,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,Z6145,Z2424,Z2424⟩,⟨(R u57 Z3110 57),Z7064,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4256,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1586 91),Z5296,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2598,Z6586,Z2598,Z2598⟩,⟨Z3271,(R Z7268 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7782,(R u65 Z118 65)⟩,⟨Z1019,Z4546,Z1019,Z1019⟩,⟨(R u101 Z1996 101),Z5602,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2781,Z6762,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3743,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4925,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),Z5963,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2943 121),Z6928,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z647,Z4072,Z647,Z647⟩,⟨Z1446,(R Z5144 u56 56),Z1446,Z1446⟩,⟨(R u16 Z2451 16),Z6230,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3166,Z7142,Z3166,Z3166⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4312,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5375,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2645,(R Z6613 u104 104),Z2645,Z2645⟩,⟨Z3300,(R Z7312 u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7384,(R u65 Z19 65)⟩,⟨Z904,Z4388,Z904,Z904⟩,⟨Z1817,(R Z5413 u56 56),Z1817,Z1817⟩,⟨Z2678,(R (R Z6646 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨Z181,Z3570,(R Z7810 u104 104),Z181⟩,⟨Z1095,Z4616,Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z5752,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2828 u56 56),Z6852,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z500,Z3794,Z500,Z500⟩,⟨(R u27 Z1363 27),(R Z5038 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2367,Z6040,Z2367,Z2367⟩,⟨(R u121 Z2979 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z704,Z4150,Z704,Z704⟩,⟨(R u94 Z1538 94),Z5184,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2542,(R Z6371 u104 104),Z2542,Z2542⟩,⟨Z3201,Z7163,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R Z7543 u104 104),(R u1 Z36 1)⟩,⟨Z934,Z4452,Z934,Z934⟩,⟨(R (R Z1869 u104 104) u108 108),Z5472,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2695,Z6676,Z2695,Z2695⟩⟩,⟨⟨(R u72 Z287 72),Z3639,(R (R Z7829 u44 44) u108 108),(R u72 Z287 72)⟩,⟨Z1148,Z4670,Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),Z5780,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2858,Z6873,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),Z3839,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,Z6101,Z2403,Z2403⟩,⟨(R Z3075 u44 44),(R (R Z7046 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z733 16),Z4204,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1558 27),Z5244,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2578,(R Z6572 u104 104),Z2578,Z2578⟩,⟨Z3247,(R Z7207 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3437,(R (R (R Z7769 u44 44) u104 104) u108 108),Z88⟩,⟨Z989,Z4512,Z989,Z989⟩,⟨Z1958,(R Z5538 u56 56),Z1958,Z1958⟩,⟨(R u101 Z2732 101),Z6744,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3707,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4724,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z2281 37),Z5850,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2930 121),Z6908,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3876,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1403 27),Z5113,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,Z6154,Z2430,Z2430⟩,⟨(R u57 Z3118 57),Z7086,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4272,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1596 91),(R Z5308 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2616,Z6596,Z2616,Z2616⟩,⟨Z3280,(R (R Z7273 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3515,Z7789,(R u65 Z129 65)⟩,⟨Z1031,Z4556,Z1031,Z1031⟩,⟨(R u101 Z2000 101),Z5688,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2792,(R Z6771 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z463,Z3750,Z463,Z463⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4937,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),Z5996,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2947 57),(R (R Z6952 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,Z4084,Z668,Z668⟩,⟨(R Z1470 u30 30),(R Z5153 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6257,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3180 u30 30),(R Z7146 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4328,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5379,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2650,(R Z6621 u104 104),Z2650,Z2650⟩,⟨Z3304,Z7317,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,Z7395,(R u65 Z23 65)⟩,⟨Z913,Z4404,Z913,Z913⟩,⟨(R u34 Z1822 34),Z5421,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2682,Z6654,Z2682,Z2682⟩⟩,⟨⟨Z187,Z3577,(R Z7816 u104 104),Z187⟩,⟨(R u21 Z1101 21),(R Z4636 u56 56),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u34 Z2122 34),Z5760,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2834,(R Z6858 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z506,Z3813,Z506,Z506⟩,⟨(R u27 Z1369 27),Z5065,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2376 u102 102),(R Z6070 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z2998,Z7022,Z2998,Z2998⟩⟩,⟨⟨(R u94 Z714 94),Z4164,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1542 94),Z5190,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u34 Z2551 34),(R (R Z6375 u44 44) u108 108),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3205,Z7168,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R (R Z7547 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u27 Z945 27),Z4468,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z5492,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2699,Z6693,Z2699,Z2699⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3661,Z7833,(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4684,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2194 u44 44),(R Z5785 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2896,Z6877,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z5088,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,Z6113,Z2409,Z2409⟩,⟨Z3096,Z7050,Z3096,Z3096⟩⟩,⟨⟨Z742,Z4220,Z742,Z742⟩,⟨(R u27 Z1565 27),Z5276,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u98 98),(R (R Z6576 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3260,Z7213,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,(R Z7774 u104 104),(R u1 Z99 1)⟩,⟨(R u24 Z1001 24),Z4526,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1962 37),(R Z5555 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2748 u85 85),Z6750,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z406,Z3716,Z406,Z406⟩,⟨(R u24 Z1203 24),Z4905,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u37 Z2290 37),Z5854,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2934 121),Z6912,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨(R u91 Z1423 91),Z5124,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,Z6180,Z2437,Z2437⟩,⟨(R u121 Z3137 121),Z7090,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4286,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5320,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2626,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2626,Z2626⟩,⟨Z3292,(R (R Z7277 u44 44) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3524,Z7793,(R Z163 u8 8)⟩,⟨(R Z1038 u88 88),Z4572,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5705,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R Z2802 u102 102),Z6776,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨Z1307,(R Z4962 u56 56),Z1307,Z1307⟩,⟨Z2332,Z6005,Z2332,Z2332⟩,⟨(R u57 Z2951 57),(R (R Z7002 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4100,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1489,Z5163,Z1489,Z1489⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6262 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨(R Z3184 u30 30),(R Z7151 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4342,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1773,Z5388,Z1773,Z1773⟩,⟨Z2657,(R (R Z6630 u44 44) u108 108),Z2657,Z2657⟩,⟨Z3308,Z7368,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3343,Z7534,(R u65 Z27 65)⟩,⟨Z924,Z4416,Z924,Z924⟩,⟨(R u34 Z1830 34),Z5454,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2687,Z6660,Z2687,Z2687⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3593,(R (R Z7821 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1108 24),Z4652,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u34 Z2137 34),Z5771,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2841,(R (R Z6865 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z510,Z3820,Z510,Z510⟩,⟨(R u91 Z1378 91),Z5072,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2381 u102 102),(R (R Z6075 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7027,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z719 u80 80),Z4178,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u94 Z1546 94),Z5196,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u34 Z2557 34),Z6382,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3233,Z7174,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3386,(R (R Z7551 u44 44) u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z967 91),Z4484,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),(R Z5505 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2708 37),Z6715,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z331 72),Z3670,Z7837,(R u72 Z331 72)⟩,⟨(R u24 Z1157 24),Z4700,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2214,(R Z5811 u56 56),Z2214,Z2214⟩,⟨(R (R Z2911 u88 88) u104 104),Z6892,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z570 16),Z3862,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1395 27),Z5093,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2416,Z6134,Z2416,Z2416⟩,⟨(R Z3102 u108 108),(R Z7060 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z764,(R Z4240 u56 56),Z764,Z764⟩,⟨(R u27 Z1572 27),Z5292,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2592 u98 98),Z6580,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3265,Z7263,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z113,Z3472,(R (R Z7778 u44 44) u108 108),Z113⟩,⟨(R u24 Z1007 24),(R Z4538 u56 56),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u37 Z1972 37),Z5571,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6758,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3722,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4917 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2299,(R Z5869 u56 56),Z2299,Z2299⟩,⟨(R u121 Z2939 121),(R Z6924 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4052,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1427 91),(R Z5134 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2444 16),(R (R Z6206 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u121 Z3144 121),Z7094,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4298 u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u94 Z1645 94),Z5358,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2639,(R Z6606 u104 104),Z2639,Z2639⟩,⟨Z3296,Z7282,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3547,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u72 Z172 72)⟩,⟨(R u21 Z1046 21),Z4586,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u57 Z2070 57),Z5716,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2806,(R (R Z6799 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z484,Z3776,Z484,Z484⟩,⟨(R u94 Z1344 94),Z4983,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2342,Z6016,Z2342,Z2342⟩,⟨(R u57 Z2955 57),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z678,Z4120,Z678,Z678⟩,⟨(R u94 Z1529 94),Z5173,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2511 u33 33),Z6285,(R Z2511 u33 33),(R Z2511 u33 33)⟩,⟨Z3192,(R (R Z7155 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R Z878 u85 85),(R Z4354 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1786 u33 33),Z5401,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2667,(R (R Z6636 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3312,(R Z7373 u104 104),Z3312,Z3312⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33534 ok33534)
