import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s30598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 7449468943) (lf 1144024269602144328) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785989) (lf 131953476337716) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089207) (lf 122059079008326) (lf 2089207) (lf 2089207))) (node (node (lf 1812111379) (lf 1035935127148740636) (lf 1812111379) (lf 1812111379)) (node (lf 8120639529) (lf 138554572824700) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 1080990366486544436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634616894) (lf 846761396367736846) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025429) (lf 1144021519011135528) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341791) (lf 9150341751067296202780) (lf 4228341791) (lf 4228341791)) (node (lf 7449927751) (lf 12013748250) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 8191237164420267802660) (lf 3375385) (lf 3375385))) (node (node (lf 55528894308389) (lf 1116991672963498036) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399365) (lf 8486529181489698734110) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735727) (lf 120955675049996) (lf 140203907735727) (lf 140203907735727)) (lf 3375433))) (node (node (node (lf 1138823) (lf 878300893584719896) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 117660831187030) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 963886880033259604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114833147) (lf 130857722298476) (lf 17114833147) (lf 17114833147))) (node (node (lf 117108525703317) (lf 864777999202385950) (lf 117108525703317) (lf 117108525703317)) (node (lf 94905178124558541550665754) (lf 756688306724732952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 9371846814931498893376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 1071978764487606286) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86322065875085) (lf 126455381057638) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575929) (lf 7084360458003596869660) (lf 4362575929) (lf 4362575929)) (node (lf 8120999977) (lf 14898937907) (lf 8120999977) (lf 8120999977)) (node (lf 3178789) (lf 8191345268403510935620) (lf 3178789) (lf 3178789))) (node (node (lf 125906229436549) (lf 1026927929907249210) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 9150368779262130241576) (lf 1925259) (lf 1925259)) (node (lf 1153054011731837136) (lf 17180917774) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408215))) (node (node (node (lf 4630683653) (lf 1035935126880305176) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 126456924258400) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711852185) (lf 8486313017503677579310) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419804) (lf 8117261023746805940236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 1135014319085289502) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 9150422813661565763608) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922192) (lf 9150620998433449492552) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224751857) (lf 7305793440084505690132) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8117414155484147122316) (lf 900827139535339566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1080990364875931676) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 1153057303689166860) (lf 16040943843) (lf 16040943843)) (lf 3391797)) (node (node (lf 15503581351) (lf 963877535526600768) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 8486403086197690269736) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 114359544709146) (lf 2056403) (lf 2056403)) (lf 3228009))) (node (node (node (lf 1269899) (lf 878297595318222876) (lf 1269899) (lf 1269899)) (node (lf 1466519) (lf 1117018065000661092) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 9150620984139798331438) (lf 14832853147) (lf 14832853147)) (node (lf 141304224653501) (lf 8191246158425383026700) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 963862688562855976) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 9298275989428408090648) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076771388835266596) (lf 1144052852273938528) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 8117414153830718210074) (lf 3383707) (lf 3383707))) (node (node (lf 12953313437) (lf 878304193998700596) (lf 12953313437) (lf 12953313437)) (node (lf 118210990497927) (lf 1080959578684112926) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399416036) (lf 1112510067393658948) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375425)) (node (node (lf 1342130966965370914) (lf 954873085252239432) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698586323) (lf 9150611973642008690728) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 108864268189756) (lf 16980582645) (lf 16980582645)) (lf 3539315)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 15973343398) (lf 1026937276360065108) (lf 15973343398) (lf 15973343398)) (node (lf 16443482325) (lf 131953878990906) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 120960238452816) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403111059) (lf 1116999920441557020) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 1135043458626453624) (lf 12416622745) (lf 12416622745)) (node (lf 121510666338460) (lf 8412616119798322495546) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304358887647) (lf 1153006175592333326) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51131384569883) (lf 102266125246522) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341855) (lf 837764099160358940) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846534) (lf 13154803780) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3522841) (lf 7305793462074738245692) (lf 3522841) (lf 3522841))) (node (node (lf 10773348927598900822020) (lf 1144013270727770164) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 745539) (lf 9298275992726942973982) (lf 745539) (lf 745539)) (node (lf 9372026984762366017742) (lf 140746884644876) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3260747))) (node (node (node (lf 1204363) (lf 878307490654584856) (lf 1204363) (lf 1204363)) (node (lf 1466515) (lf 1035945575126450262) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 117659287683158) (lf 14967038103) (lf 14967038103)) (node (lf 17114816747) (lf 1152998479010840588) (lf 17114816747) (lf 17114816747))) (node (node (lf 6641530511650192507012) (lf 954849991749959710) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004373065261234) (lf 131952939302936) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088654) (lf 1080990367291850816) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70927023611969) (lf 6936669407425293664276) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 121506572230797) (lf 16107724972) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559295) (lf 8486340029205837201436) (lf 17248559295) (lf 17248559295)) (node (lf 1621361843262521384) (lf 15838666860) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3326245) (lf 8781713136357328388164) (lf 3326245) (lf 3326245))) (node (node (lf 8412526037914533249156) (lf 131954483085370) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 9150395800859894513704) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 107762072190996) (lf 958547) (lf 958547)) (lf 3277149))) (node (node (node (lf 13221601413) (lf 1116999920173121560) (lf 13221601413) (lf 13221601413)) (node (lf 9002839869819446395028) (lf 136348770959456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136353804877976) (lf 8412553062806469427246) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852565098911132447113276) (lf 8117306059743079727116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7895918115861830975622) (lf 107213927809064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187765) (lf 9371846792941266337816) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772459235) (lf 9372062992111659581512) (lf 15772459235) (lf 15772459235)) (node (lf 1157564759124410608) (lf 8781532965983954173972) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 52228882915343) (lf 95666840535086) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953868501719538221060) (lf 9298275991627431346204) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639378441399517284) (lf 846758101792555028) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031)) (node (node (lf 2751782949) (lf 1026927930309902400) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412361) (lf 954855486422417448) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 130852219371546) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3244397))) (node (node (node (lf 17985404941) (lf 878304192388087836) (lf 17985404941) (lf 17985404941)) (node (lf 1368215) (lf 1144039662764933220) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 7822257255745224917044) (lf 14698569883) (lf 14698569883)) (node (lf 139104664395965) (lf 9445669791436188024844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10404368998033204142098) (lf 1026913083346157608) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905971869) (lf 7895918118056491204636) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079493) (lf 1117024664419237990) (lf 134706081079493) (lf 134706081079493)) (node (lf 3260685) (lf 9445615755937240875034) (lf 3260685) (lf 3260685))) (node (node (lf 1286297) (lf 900827139937992756) (lf 1286297) (lf 1286297)) (node (lf 8486430125394151096454) (lf 9150395795362336374814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399366828) (lf 1112519962998456388) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522881)) (node (node (lf 130304812884109) (lf 109964249792584) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 1117024660258488360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 129754989428796) (lf 16980549861) (lf 16980549861)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 711652313336627224) (lf 548883) (lf 548883)) (node (lf 4362461225) (lf 131955624009812) (lf 4362461225) (lf 4362461225)) (node (lf 16443416725) (lf 131954281644096) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284664) (lf 140751448047696) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004497941) (lf 756691608145297438) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 1144052856904466556) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1035930175722487866) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 936856480001851406) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51131384569869) (lf 109964250415176) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114341567) (lf 94568469757980) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 13288529990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293467) (lf 8117459208518689669180) (lf 3293467) (lf 3293467))) (node (node (lf 125906229436579) (lf 900822189384204346) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695939) (lf 94569275064360) (lf 1695939) (lf 1695939)) (node (lf 9372026984762097385646) (lf 12616957966) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3211601))) (node (node (node (lf 1597587) (lf 954870333587488792) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337380) (lf 1117010368419266646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150857) (lf 126455380754528) (lf 14430150857) (lf 14430150857)) (node (lf 16846119099) (lf 7231790286609372577804) (lf 16846119099) (lf 16846119099))) (node (node (lf 7822230220957683957892) (lf 107212987695134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 7084360455804573614104) (lf 1548349) (lf 1548349)) (node (lf 1144036915261587614) (lf 1117002666804510792) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70926620958785) (lf 8707556838504631844884) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14832345237) (lf 138551552737404) (lf 14832345237) (lf 14832345237)) (node (lf 1153027620231151800) (lf 1080973872201269276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960547) (lf 17181335680) (lf 7449960547) (lf 7449960547)) (node (lf 3309867) (lf 8191345269503022563398) (lf 3309867) (lf 3309867))) (node (node (lf 3154452519) (lf 1135014320964337722) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 8486340035802906968104) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 122055723565076) (lf 2056437) (lf 2056437)) (lf 3318163))) (node (node (node (lf 1105927) (lf 1144021517937393688) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123072213014) (lf 138551552344160) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 1080969475362652206) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768189) (lf 7305757406889440149516) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1261038683667218452) (lf 837761898996252712) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 103916399665309) (lf 9298122867041077215256) (lf 103916399665309) (lf 103916399665309)) (node (lf 8634112179769926238370) (lf 1080990368768245846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564758855909568) (lf 8707800032884510294036) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 10671579287) (lf 1035923581135798318) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696404162) (lf 756691605259616286) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 200119438647396) (lf 1112496870435356698) (lf 200119438647396) (lf 200119438647396)) (lf 3522871)) (node (node (lf 101166412513444) (lf 131954483134528) (lf 101166412513444) (lf 101166412513444)) (node (lf 184724396580942) (lf 1026913080728879144) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131093) (lf 108862657576996) (lf 8121131093) (lf 8121131093)) (lf 3162479))) (node (node (node (lf 774704907278172292) (lf 954848892238331932) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362543157) (lf 1117019164512288870) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 8486340042399976734772) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 8707863078881247084556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 102815008792731) (lf 131952670761000) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401632412) (lf 6641584557038233780252) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008066820260036) (lf 16577036300) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211535) (lf 8191291202118238208026) (lf 3211535) (lf 3211535))) (node (node (lf 105563720745112) (lf 98965375418420) (lf 105563720745112) (lf 105563720745112)) (node (lf 44535120453701) (lf 837756398552432670) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 9395355660) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3227973)) (node (node (lf 129754989961356) (lf 1035937878545055816) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327672045637) (lf 900815594529030190) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547829) (lf 114362363281476) (lf 16443547829) (lf 16443547829)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 94568201674776) (lf 1138821) (lf 1138821)) (node (lf 20401618984) (lf 1135023667417153620) (lf 20401618984) (lf 20401618984)) (node (lf 9003002017000365523092) (lf 109962706288712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 140752253354076) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980732527781374738436) (lf 783713205909569566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9150449853405299277976) (lf 711652310450946072) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332689936415) (lf 9298194943326812946490) (lf 53332689936415) (lf 53332689936415)) (node (lf 9445881518900173848766) (lf 1153029265336860686) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10537361557) (lf 11543863392) (lf 10537361557) (lf 10537361557)) (node (lf 12819226783) (lf 7822203199355556839452) (lf 12819226783) (lf 12819226783)) (node (lf 8121016393) (lf 14764703795) (lf 8121016393) (lf 8121016393)) (node (lf 3359007) (lf 9445624786226239815748) (lf 3359007) (lf 3359007))) (node (node (lf 125906229469349) (lf 963872584167505978) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794243) (lf 6862972514117985091624) (lf 1794243) (lf 1794243)) (node (lf 141303419363537) (lf 14764703758) (lf 141303419363537) (lf 141303419363537)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 107212585041944) (lf 1409392645) (lf 1409392645)) (node (lf 101716973625493) (lf 1144031966183538774) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430052505) (lf 139649520484448) (lf 14430052505) (lf 14430052505)) (node (lf 70926889492573) (lf 6936669403027247153164) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838675991) (lf 131951999672350) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 7822257240352062128152) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 1080989268317077576) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002305) (lf 7674584206371291693076) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 103914386137229) (lf 878300895061114926) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 1035913683048071196) (lf 1614019) (lf 1614019)) (node (lf 1007723) (lf 882803942651101196) (lf 1007723) (lf 1007723)) (node (lf 3260721) (lf 8707854109065387671632) (lf 3260721) (lf 3260721))) (node (node (lf 11745435815) (lf 900827140743299136) (lf 11745435815) (lf 11745435815)) (node (lf 7449731087) (lf 864783493874843688) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 90170288537626) (lf 2056439) (lf 2056439)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 878294296783290396) (lf 13355901063) (lf 13355901063)) (node (lf 1515671) (lf 1035953271707844708) (lf 1515671) (lf 1515671)) (node (lf 8255135771) (lf 9150485876150976970798) (lf 8255135771) (lf 8255135771)) (node (lf 141304224719085) (lf 8191237151226128269324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253527) (lf 900812293779554344) (lf 1253527) (lf 1253527)) (node (lf 106115557138605) (lf 8486529178191163850776) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315693605) (lf 136355548954720) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 9445723839029763080212) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1116999921649516590) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 9297915704756752678942) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1112496872717058108) (lf 139104396091621) (lf 139104396091621)) (lf 3506491)) (node (node (lf 163831125229602) (lf 1135014321366990912) (lf 163831125229602) (lf 163831125229602)) (node (lf 16174948553) (lf 1134999473396383784) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 129753378816036) (lf 8389566517) (lf 8389566517)) (lf 3309935))) (node (node (node (lf 9961593105864873598982) (lf 107212853477404) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543145) (lf 1144040762276560998) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 9371846808334429126708) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 693635708220506126) (lf 2089087) (lf 2089087))) (node (node (lf 8043618171440365453450) (lf 1116999921246863400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592303) (lf 756690505747988508) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 2023438) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 7231970443788607258660) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 1035926879670681652) (lf 15235063971) (lf 15235063971)) (node (lf 1477224663142154308) (lf 9371846796239801221150) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203907735783) (lf 103363488743436) (lf 140203907735783) (lf 140203907735783)) (lf 3162439)) (node (node (lf 385063) (lf 1117002671837872200) (lf 385063) (lf 385063)) (node (lf 12544308438262509879316) (lf 837768498280611892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040503) (lf 130855037943876) (lf 1040503) (lf 1040503)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 7449468943) (lf 116557561462868) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785941) (lf 1135006073687605300) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023655) (lf 129755660517446) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 131951865454620) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 139654083993726) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 9150620987438333214772) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138711701987074490430) (lf 882790193923571726) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129237069845) (lf 95669055479854) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 9297915703657241051164) (lf 8523341883) (lf 8523341883)) (node (lf 131407143526599) (lf 16577151002) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408153) (lf 8117504231320823922724) (lf 3408153) (lf 3408153))) (node (node (lf 10773132748219717271556) (lf 1116999922052169780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114362699792580) (lf 9150611968144450551838) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507191861423) (lf 122055186694156) (lf 132507191861423) (lf 132507191861423)) (lf 3539273))) (node (node (node (lf 1204359) (lf 837753102903230488) (lf 1204359) (lf 1204359)) (node (lf 1482931) (lf 1026938372113596502) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 116559776055380) (lf 14967038163) (lf 14967038163)) (node (lf 16980599019) (lf 140753327095916) (lf 16980599019) (lf 16980599019))) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559963) (lf 8486258962213521129496) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 1116998268757999680) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 1153043558988234766) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 103914386186389) (lf 126456924831846) (lf 103914386186389) (lf 103914386186389)) (node (lf 8657575997) (lf 8486313007608072929308) (lf 8657575997) (lf 8657575997)) (node (lf 6778593321) (lf 14899142750) (lf 6778593321) (lf 6778593321)) (node (lf 3195173) (lf 8707854102468317904964) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 1035930178205564986) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173398139018) (lf 6862999535715749363752) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 140753663541456) (lf 84672327663636) (lf 140753663541456) (lf 140753663541456)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 131951597019160) (lf 4630814725) (lf 4630814725)) (node (lf 6936804533563976614036) (lf 16107266144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711753881) (lf 1080962878292787246) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 8707556834106585333772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10671546503) (lf 1144001176099864606) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311901) (lf 9297996766251510611992) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088905808) (lf 9371981927318366765128) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304224751809) (lf 7674728321559367811092) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1302559) (lf 954858787842981934) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 9150620974244193681436) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846282987) (lf 114361222430734) (lf 16846282987) (lf 16846282987)) (lf 3424565)) (node (node (lf 15503515783) (lf 105562445185088) (lf 15503515783) (lf 15503515783)) (node (lf 16040714439) (lf 1080973873006575656) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 120956614574106) (lf 2056371) (lf 2056371)) (lf 3309929))) (node (node (node (lf 1155085) (lf 810733704162213916) (lf 1155085) (lf 1155085)) (node (lf 1564839) (lf 1135032459752079460) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 9298194936729743179822) (lf 14967070931) (lf 14967070931)) (node (lf 141304224522429) (lf 9445624755439914237964) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 32437673631771) (lf 963877533915988008) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472861) (lf 6198817663272125448220) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681093) (lf 9150621013826612281444) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178765) (lf 8191201130125690634266) (lf 3178765) (lf 3178765))) (node (node (lf 1302681) (lf 864790093830291508) (lf 1302681) (lf 1302681)) (node (lf 127008023044231) (lf 6862999530218191224862) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080994218402152620) (lf 1112511166905303108) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408193)) (node (node (lf 103915460010125) (lf 963880280748900424) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 9298185926231953539112) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 114361826410556) (lf 16712114405) (lf 16712114405)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 3277185) (lf 286727) (lf 286727)) (node (lf 15973466287) (lf 1035944471856726100) (lf 15973466287) (lf 15973466287)) (node (lf 14832803989) (lf 1135009372222488634) (lf 14832803989) (lf 14832803989)) (node (lf 17249018101) (lf 122059750096976) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161240211) (lf 1134992877333479452) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1144050654123114616) (lf 16711622837) (lf 16711622837)) (node (lf 138553297944732) (lf 9371846811632964010042) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304358887615) (lf 882808885621522446) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 33537050976269) (lf 107214867365946) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575611) (lf 864785696924631068) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 16577495108) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162395) (lf 8117450201319434911804) (lf 3162395) (lf 3162395))) (node (node (lf 10773348927599102173188) (lf 1144021519816441908) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 876611) (lf 783720904437121064) (lf 876611) (lf 876611)) (node (lf 9372026984762366017710) (lf 9932275726) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293515))) (node (node (node (lf 1335435) (lf 900803497686532120) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 131955757768790) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 131955758039126) (lf 14430036119) (lf 14430036119)) (node (lf 17114816731) (lf 5682263784414951669772) (lf 17114816731) (lf 17114816731))) (node (node (lf 7822122132367603810436) (lf 954870333990141982) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150620029082) (lf 6862972505321892069400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1004422578034032798) (lf 1080980472223924296) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70926889590881) (lf 7231817312605183361044) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 121508719730843) (lf 136350985707640) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559225) (lf 9150422815860589019164) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 16577822828) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 8117504250012521594950) (lf 3162411) (lf 3162411))) (node (node (lf 8412526040113556504708) (lf 1116994971498381370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 7379535391378320605224) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 108861583835156) (lf 1007699) (lf 1007699)) (lf 3293533))) (node (node (node (lf 11074183301) (lf 1134990678310223896) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 136352529055840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136353804779672) (lf 8486340039101441851438) (lf 136353804779672) (lf 136353804779672)) (node (lf 114852675792886373586534460) (lf 8707601870102859120652) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1253401) (lf 783718703467708456) (lf 1253401) (lf 1253401)) (node (lf 106115557187757) (lf 9298113859841822457880) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 9372081006510169096264) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171700928) (lf 9445615752638705991700) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10551816850382935736334) (lf 107214061436974) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940559313576148996) (lf 774711505487986718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 200118431989860) (lf 1112496870032703508) (lf 200118431989860) (lf 200118431989860)) (lf 3408183)) (node (node (lf 335909) (lf 1035933476740448320) (lf 335909) (lf 335909)) (node (lf 1513262256791076936) (lf 1080980470076440616) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 140747824168986) (lf 2007157) (lf 2007157)) (lf 3260781))) (node (node (node (lf 147336437276676) (lf 878307490923020316) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023591) (lf 131956831510630) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 7896044232040197341236) (lf 16846119067) (lf 16846119067)) (node (lf 139104127525053) (lf 8191345237617185357836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404369013426501156891) (lf 1026927928699289640) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905906333) (lf 711654509474201628) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079461) (lf 1144046262183510118) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293453) (lf 7674737332057157451802) (lf 3293453) (lf 3293453))) (node (node (lf 12953297049) (lf 954862086377865268) (lf 12953297049) (lf 12953297049)) (node (lf 8486466154191170060422) (lf 9297969747952281223198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 936857586157355078) (lf 1957999) (lf 1957999)) (lf 3547567)) (node (node (lf 103365704188044) (lf 1026930675532202056) (lf 103365704188044) (lf 103365704188044)) (node (lf 1744981) (lf 1135039058768003112) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 130854501072956) (lf 16980549845) (lf 16980549845)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 878288798956634136) (lf 548899) (lf 548899)) (node (lf 167130062766120) (lf 1117009265149542484) (lf 167130062766120) (lf 167130062766120)) (node (lf 134705007206597) (lf 1116998272247857216) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 122060555403356) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 878294296917508126) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 6862891440528599253016) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701915) (lf 8486529196882861523002) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099734106334) (lf 990899676335603726) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10478164998020038606868) (lf 116559776407636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819325103) (lf 1135001674567352348) (lf 12819325103) (lf 12819325103)) (node (lf 8121016421) (lf 16577511494) (lf 8121016421) (lf 8121016421)) (node (lf 3326235) (lf 8117459212916736180292) (lf 3326235) (lf 3326235))) (node (node (lf 99517413531813) (lf 900827140340645946) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794255) (lf 1026915284315570216) (lf 1794255) (lf 1794255)) (node (lf 9372022478413690945710) (lf 13153894414) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3244369))) (node (node (node (lf 1597603) (lf 963853892469833752) (lf 1597603) (lf 1597603)) (node (lf 93091568025198314593337364) (lf 1135024763170685014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868629) (lf 16107536480) (lf 16711868629) (lf 16711868629)) (node (lf 9372081034554964132026) (lf 7674512144379207122956) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7822230220957885309060) (lf 1026907585788018718) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026805) (lf 810731502253277208) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 1135017065582428232) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238421467200) (lf 9445426601454356086804) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 12684861581) (lf 139649520590974) (lf 12684861581) (lf 12684861581)) (node (lf 1597507) (lf 9371846795140289593372) (lf 1597507) (lf 1597507)) (node (lf 8255299691) (lf 1112470481216372748) (lf 8255299691) (lf 8255299691)) (node (lf 3326251) (lf 9445723866517553774662) (lf 3326251) (lf 3326251))) (node (node (lf 6912548903) (lf 1144016569262653498) (lf 6912548903) (lf 6912548903)) (node (lf 5302181903) (lf 1080966176425066536) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 129752305074196) (lf 2007267) (lf 2007267)) (lf 3375457))) (node (node (node (lf 1543626759) (lf 711654512359882780) (lf 1543626759) (lf 1543626759)) (node (lf 1515699) (lf 139647305891936) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 900815589428756526) (lf 6241869851) (lf 6241869851)) (node (lf 139105067180253) (lf 8117414146134136815628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 153935386189846) (lf 878304193193394216) (lf 153935386189846) (lf 153935386189846)) (node (lf 103916399599773) (lf 131951596666904) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 1117018059967332448) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 8191345242015231868948) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12819095707) (lf 131953073414190) (lf 12819095707) (lf 12819095707)) (node (lf 954873085387358340) (lf 8412471989217083588638) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132507057873125) (lf 936847139119169562) (lf 132507057873125) (lf 132507057873125)) (lf 3359035)) (node (node (lf 11342758052) (lf 1116998270033264704) (lf 11342758052) (lf 11342758052)) (node (lf 184724396580936) (lf 1035920280117837864) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131061) (lf 114360215797796) (lf 8121131061) (lf 8121131061)) (lf 3211631))) (node (node (node (lf 1216014782356905990) (lf 954870333855924252) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3825639465) (lf 1135033559263707238) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 9150422829054728552500) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 8781650055176219508748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6862900449933387776138) (lf 131952670171176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298010295745849426076) (lf 6862945485923151052828) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260004) (lf 417806) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244303) (lf 8707800036183045177370) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 107214464090164) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 8486340030305348829214) (lf 4899528773) (lf 4899528773)) (node (lf 13503584176538449985582) (lf 81373255860236) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3260741)) (node (node (lf 1062952877763625100) (lf 131954818244680) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132995510293) (lf 95669055127598) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443416757) (lf 120959433146436) (lf 16443416757) (lf 16443416757)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 783709907374686232) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1144030862913814612) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 131954818515016) (lf 1761367) (lf 1761367)) (node (lf 8523833435) (lf 129757271130206) (lf 8523833435) (lf 8523833435))) (node (node (lf 83418980840616371454885892) (lf 878297595452440606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 9150296712871999160344) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 9298276008120105762874) (lf 69825498701855) (lf 69825498701855)) (node (lf 9408965512754617893054) (lf 936857579513495566) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537361549) (lf 13087637600) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 783712103512260636) (lf 17114325167) (lf 17114325167)) (node (lf 8121016361) (lf 14765416540) (lf 8121016361) (lf 8121016361)) (node (lf 3408159) (lf 8117504248913009967172) (lf 3408159) (lf 3408159))) (node (node (lf 125905424130181) (lf 102263910301754) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925315) (lf 783718700582027304) (lf 1925315) (lf 1925315)) (node (lf 141303419347153) (lf 14898937870) (lf 141303419347153) (lf 141303419347153)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 1026904287253135384) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 125353654517856) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868569) (lf 1144039661221429348) (lf 16711868569) (lf 16711868569)) (node (lf 70926889492541) (lf 7231817308207136849932) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838725143) (lf 1116979578335592478) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 7896044216647034552344) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 9150611991234194735176) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969585) (lf 8117306064141126238228) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 121506572181645) (lf 837765197531136046) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1144000075715575836) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1112496869495832588) (lf 16040960235) (lf 16040960235)) (node (lf 3309873) (lf 8707863116264642429008) (lf 3309873) (lf 3309873))) (node (node (lf 11342766215) (lf 954868683447631936) (lf 11342766215) (lf 11342766215)) (node (lf 14027448519) (lf 1080969474959999016) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 103364428267546) (lf 2023651) (lf 2023651)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 94568470110236) (lf 13356032135) (lf 13356032135)) (node (lf 2023609) (lf 131956697292900) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 9371846805035894243374) (lf 14967087323) (lf 14967087323)) (node (lf 141304224719069) (lf 8707745985290935238668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393365) (lf 900827139132686376) (lf 12416393365) (lf 12416393365)) (node (lf 106115557138589) (lf 1080990364607496216) (lf 106115557138589) (lf 106115557138589)) (node (lf 7852564549) (lf 139654083887200) (lf 7852564549) (lf 7852564549)) (node (lf 3416479) (lf 6936714446720102334490) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 1135002772938129454) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687899719) (lf 963864888861179934) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823917) (lf 1112497972765573188) (lf 132507057823917) (lf 132507057823917)) (lf 3178813)) (node (node (lf 163834346455074) (lf 1144019867797536832) (lf 163834346455074) (lf 163834346455074)) (node (lf 131955422773448) (lf 1144006672785342504) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852564565) (lf 130852890460196) (lf 7852564565) (lf 7852564565)) (lf 3342703))) (node (node (node (lf 1712269) (lf 1026906486276390940) (lf 1712269) (lf 1712269)) (node (lf 4362543129) (lf 136355549110392) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 9298122882434240004148) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023726687) (lf 882786895388639246) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8043618172539877081226) (lf 1134999474403246120) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 8412471988117571960860) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820014244) (lf 12013699092) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195157) (lf 7305757420083579682852) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 1035935128759353396) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 1035914782559698974) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192058063) (lf 107761535320076) (lf 132507192058063) (lf 132507192058063)) (lf 3211591)) (node (node (lf 516143) (lf 1135017066589290568) (lf 516143) (lf 516143)) (node (lf 14832804051) (lf 864790096044884020) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 140750642741316) (lf 974951) (lf 974951)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 12752117926) (lf 116561319559252) (lf 12752117926) (lf 12752117926)) (node (lf 117112149942421) (lf 864793394579767354) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 130855172161606) (lf 2023639) (lf 2023639))) (node (node (lf 10403094675) (lf 131954482839580) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 139654084452478) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 9298194940028278063156) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358985967) (lf 990876586591076366) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537051025421) (lf 98967590363188) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 783720903631814684) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526567) (lf 12013830180) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424537) (lf 8191291207615796346916) (lf 3424537) (lf 3424537))) (node (node (lf 10773348927599102173218) (lf 1135006071473012788) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 745551) (lf 9150620975343705309214) (lf 745551) (lf 745551)) (node (lf 140203773452495) (lf 129751768203276) (lf 140203773452495) (lf 140203773452495)) (lf 3162443))) (node (node (node (lf 1335431) (lf 878304192119652376) (lf 1335431) (lf 1335431)) (node (lf 1532083) (lf 1026938375871692886) (lf 1532083) (lf 1532083)) (node (lf 14430134471) (lf 131955623821396) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 140753461313646) (lf 16980599003) (lf 16980599003))) (node (node (lf 117110136348821) (lf 900806796221415454) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001394393243) (lf 1080956279746527256) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579599) (lf 1135012667535917120) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023808609) (lf 1153052355081388046) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121506572230805) (lf 16107536523) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 7379535384781250838556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8120770601) (lf 15838576691) (lf 8120770601) (lf 8120770601)) (node (lf 3227941) (lf 9445723865418042146884) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113757855906) (lf 1035935129162006586) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695823) (lf 8486313014205142695976) (lf 1695823) (lf 1695823)) (node (lf 140753663525072) (lf 90169885884436) (lf 140753663525072) (lf 140753663525072)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 131954482806808) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 16106913859) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136353804878024) (lf 9297969756748374245422) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658288700) (lf 9445426597056309575692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429708439) (lf 1144021518340046878) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 7822284261949826400280) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 1117024662405972040) (lf 6913040483) (lf 6913040483)) (node (lf 141304224686273) (lf 8117450179329202356244) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 52228882915351) (lf 954870335063883822) (lf 52228882915351) (lf 52228882915351)) (node (lf 55530236715013) (lf 9298194926834138529820) (lf 55530236715013) (lf 55530236715013)) (node (lf 1126030764565946594) (lf 130853897093134) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3506485)) (node (node (lf 8486285992611741450374) (lf 107215269396544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 9150485872852442087464) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 122056126218266) (lf 1859795) (lf 1859795)) (lf 3178861))) (node (node (node (lf 147336437276676) (lf 878300893853155356) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564823) (lf 1135032463510175844) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 1135039059170656302) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527069) (lf 8117504218126684389388) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 50031738724379) (lf 92368305651752) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996946589) (lf 6641539521041959993372) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681061) (lf 1117024664285020260) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195149) (lf 7674728324857902694426) (lf 3195149) (lf 3195149))) (node (node (lf 12953313433) (lf 878307492533633076) (lf 12953313433) (lf 12953313433)) (node (lf 8486466157489772093634) (lf 810734800788160542) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399415980) (lf 1062957276212330564) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440961)) (node (node (lf 130304812884133) (lf 963880284506996808) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 1080990365681238056) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 120958896275516) (lf 16712114389) (lf 16712114389)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 702645114081869848) (lf 548871) (lf 548871)) (node (lf 130854635823270) (lf 1035944475614822484) (lf 130854635823270) (lf 130854635823270)) (node (lf 16443416773) (lf 900825490133680192) (lf 16443416773) (lf 16443416773)) (node (lf 16712114361) (lf 129756331606096) (lf 16712114361) (lf 16712114361))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 1144050657881211000) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 8412670162993851039802) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304358756543) (lf 1071960072789655566) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 51129237020685) (lf 105564660129856) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575599) (lf 900814493943660572) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 13288128563) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195163) (lf 8781532987974186729532) (lf 3195163) (lf 3195163))) (node (node (lf 95119098552483) (lf 864793392365174842) (lf 95119098552483) (lf 95119098552483)) (node (lf 876635) (lf 810742502201393192) (lf 876635) (lf 876635)) (node (lf 8855513644349823500462) (lf 10334978062) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342667))) (node (node (node (lf 1597579) (lf 900827138058944536) (lf 1597579) (lf 1597579)) (node (lf 33538661720085) (lf 131955758227542) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 1144031964640034902) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816699) (lf 6051198665889813790732) (lf 17114816699) (lf 17114816699))) (node (node (lf 7822230220957885309074) (lf 963877533244899358) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126003273486450842) (lf 1080959578281459736) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144036915530088606) (lf 9371900862525073948744) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590849) (lf 7674539170375017906196) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10537312397) (lf 136352529481848) (lf 10537312397) (lf 10537312397)) (node (lf 17248559293) (lf 9297996768450533867548) (lf 17248559293) (lf 17248559293)) (node (lf 7449976939) (lf 15973376110) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 8191291226307494019142) (lf 3195179) (lf 3195179))) (node (node (lf 8412526040113757855876) (lf 1116999922454822970) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465167) (lf 837761896110571560) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 114359142055956) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342685))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 13221666949) (lf 13221666949)) (node (lf 466967) (lf 138547794247776) (lf 466967) (lf 466967)) (node (lf 136353670561944) (lf 1080966176827719726) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224768237) (lf 9445471633052583362572) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 153933305790484) (lf 810740301231980584) (lf 153933305790484) (lf 153933305790484)) (node (lf 139101174472891) (lf 963853889584152600) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 131955623198804) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124410560) (lf 7674737328758622568468) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10551960982613777399830) (lf 1026916381881040942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910645915652) (lf 6641584558137745408030) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 200119438647402) (lf 846761400327438362) (lf 200119438647402) (lf 200119438647402)) (lf 3424567)) (node (node (lf 466985) (lf 1035935129564659776) (lf 466985) (lf 466985)) (node (lf 1513262256791076936) (lf 9298113868637915480104) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349)) (lf 3309933))) (node (node (node (lf 11610988677) (lf 900805696709787676) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361316282518) (lf 131956831969382) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 837768493180338228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 8707854071681992327180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10404369013426366930962) (lf 1035920282600914984) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 7084401006900703232156) (lf 9150296715071022415900) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497435301) (lf 9298276032309361573990) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326221) (lf 9445624763136495632410) (lf 3326221) (lf 3326221))) (node (node (lf 1581213) (lf 954870335466537012) (lf 1581213) (lf 1581213)) (node (lf 8486466157489704943750) (lf 7379535385880762466334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 990906279244038224) (lf 69826438291503) (lf 69826438291503)) (lf 3178821)) (node (node (lf 129754989961380) (lf 1026930679290298440) (lf 129754989961380) (lf 129754989961380)) (node (lf 51132995625029) (lf 1144046258022760488) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549813) (lf 140750105870396) (lf 16980549813) (lf 16980549813)) (lf 3506553)))) (node (node (node (node (lf 9518817198302440767492) (lf 756688309610414104) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 20401471528) (lf 1117009268907638868) (lf 20401471528) (lf 20401471528)) (node (lf 121510330671253) (lf 1135012670757371968) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523849851) (lf 129757136912476) (lf 8523849851) (lf 8523849851))) (node (node (lf 46732801155093) (lf 94568604327966) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 7084252369413516525592) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 9150611983537613340730) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 1062957271447273486) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10478164998020038606860) (lf 116561320181844) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819325087) (lf 6641611578635998052380) (lf 12819325087) (lf 12819325087)) (node (lf 6913040457) (lf 13960110160) (lf 6913040457) (lf 6913040457)) (node (lf 3440925) (lf 8191246189211708604484) (lf 3440925) (lf 3440925))) (node (node (lf 95119098552453) (lf 954865384912748602) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925327) (lf 131952939434024) (lf 1925327) (lf 1925327)) (node (lf 141303419363565) (lf 13288128526) (lf 141303419363565) (lf 141303419363565)) (lf 3293521))) (node (node (node (lf 7158066364012550996100) (lf 963877532842246168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568007182266614972436) (lf 1135024766928781398) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150809) (lf 136350985551968) (lf 14430150809) (lf 14430150809)) (node (lf 2072701) (lf 8117234002149041668108) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1026927928028200990) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 8486313005409049673752) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 1144024264971386952) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002361) (lf 6936714443421567451156) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14832345229) (lf 139651064365182) (lf 14832345229) (lf 14832345229)) (node (lf 565315) (lf 963856088607408156) (lf 565315) (lf 565315)) (node (lf 909419) (lf 1112473779751305228) (lf 909419) (lf 909419)) (node (lf 3178801) (lf 9445732873716808532038) (lf 3178801) (lf 3178801))) (node (node (lf 6912598055) (lf 1144021520219095098) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 9150422822457658785832) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 130851816718356) (lf 2007251) (lf 2007251)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 878288799225069596) (lf 2617368583) (lf 2617368583)) (node (lf 1564857) (lf 139651063988320) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 8412616113201252728878) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180221) (lf 7674728317161321299980) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 153935386189844) (lf 864783496760524840) (lf 153935386189844) (lf 153935386189844)) (node (lf 139100906021037) (lf 1116976278525444120) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778806341) (lf 131956831207520) (lf 6778806341) (lf 6778806341)) (node (lf 3195139) (lf 8707854076080038838292) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 131954482987054) (lf 14966579355) (lf 14966579355)) (node (lf 1026930679425286276) (lf 8486258965512056012830) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091627) (lf 882803944261713956) (lf 139104396091627) (lf 139104396091627)) (lf 3391803)) (node (node (lf 12349415590) (lf 1116999922857476160) (lf 12349415590) (lf 12349415590)) (node (lf 14027448521) (lf 131952670408744) (lf 14027448521) (lf 14027448521)) (node (lf 8389566565) (lf 120957285662756) (lf 8389566565) (lf 8389566565)) (lf 3244399))) (node (node (node (lf 1216014783430647814) (lf 963877533110681628) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639449) (lf 1135033563021803622) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 9297996781644673400884) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 9445732841830971326476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8043492070650799079562) (lf 131954482937896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808193998979228) (lf 7379454319987958022172) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1062975421309026468) (lf 1466382) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260687) (lf 9445669799132769419290) (lf 3260687) (lf 3260687))) (node (node (lf 303139) (lf 1026919680415924276) (lf 303139) (lf 303139)) (node (lf 5436416071) (lf 9150422816960100646942) (lf 5436416071) (lf 5436416071)) (node (lf 13503584176538181550126) (lf 84671790792716) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3293509)) (node (node (lf 1062952877763625100) (lf 131954818703432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327672045589) (lf 1035923583350390830) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040562678857908) (lf 122058944790596) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 878297595049787416) (lf 1335429) (lf 1335429)) (node (lf 434227) (lf 1144030866671910996) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 1117002670294368328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833403) (lf 130856782774366) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136283283) (lf 810734803673841694) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124059) (lf 6641584554839210524696) (lf 4094124059) (lf 4094124059)) (node (lf 69825364451359) (lf 1080973874617188416) (lf 69825364451359) (lf 69825364451359)) (node (lf 2105473) (lf 1153030364848504846) (lf 2105473) (lf 2105473))) (node (node (lf 12684861595) (lf 125355869429860) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 1080959578549895196) (lf 17114325151) (lf 17114325151)) (node (lf 6912811049) (lf 14764925020) (lf 6912811049) (lf 6912811049)) (node (lf 3440927) (lf 8191291225207982391364) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 107214866743354) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925339) (lf 8412499016312405999656) (lf 1925339) (lf 1925339)) (node (lf 140753663541484) (lf 15838576654) (lf 140753663541484) (lf 140753663541484)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 1026927927625547800) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460773) (lf 125357412614240) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711852233) (lf 131956831780966) (lf 16711852233) (lf 16711852233)) (node (lf 70926889361469) (lf 7305604284502109274124) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429659287) (lf 1116999920575774750) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 837753100017549336) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457348688) (lf 9371972920119112007752) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358969537) (lf 7231970434992514236436) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 121508719730837) (lf 864786795295408174) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728707) (lf 8486529180390187106332) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 1112510063635562508) (lf 15906726115) (lf 15906726115)) (lf 3326257)) (node (node (lf 15503532199) (lf 954870336271843392) (lf 15503532199) (lf 15503532199)) (node (lf 14966989007) (lf 9371810772940340330536) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 107762474844186) (lf 2023603) (lf 2023603)) (lf 3539297))) (node (node (node (lf 108862792450183) (lf 107213927710748) (lf 108862792450183) (lf 108862792450183)) (node (lf 1564851) (lf 131956697751652) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 8486529190285791756334) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719037) (lf 9445615748240659480588) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253525) (lf 954855489308098600) (lf 1253525) (lf 1253525)) (node (lf 139101174472885) (lf 9150620972045170425880) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778560549) (lf 1135043453861691488) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 7674584209669826576410) (lf 3514795) (lf 3514795))) (node (node (lf 10671595673) (lf 1135014320159031342) (lf 10671595673) (lf 10671595673)) (node (lf 98530627489893313900199942) (lf 94568603975710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091565) (lf 990899676335603763) (lf 139104396091565) (lf 139104396091565)) (lf 3309885)) (node (node (lf 163834346553390) (lf 1144021520621748288) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167571) (lf 8486529186987256873000) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 140748495257636) (lf 7852564533) (lf 7852564533)) (lf 3359091))) (node (node (node (lf 1704076) (lf 1026927927893983260) (lf 1704076) (lf 1704076)) (node (lf 8120705081) (lf 136355549569144) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 131953475715124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711704186634747998) (lf 990873288056143886) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 8486258964412544385052) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 9933086740) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 8117414159328276348964) (lf 3227925) (lf 3227925))) (node (node (lf 1017911383462019235) (lf 131953476067380) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490512069) (lf 1116979577060327454) (lf 13490512069) (lf 13490512069)) (node (lf 132507192058031) (lf 108861046964236) (lf 132507192058031) (lf 132507192058031)) (lf 3227975)) (node (node (lf 385039) (lf 1135017070347386952) (lf 385039) (lf 385039)) (node (lf 14295916741) (lf 900818893063913524) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 114362497499206) (lf 974935) (lf 974935)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 130854635823270) (lf 1026937272601968724) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832804037) (lf 900822191598796858) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 140750776959046) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1116978478823964700) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 1135043454868357240) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944788) (lf 9298276004821570879540) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304358985951) (lf 1071941381091704846) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 51129237069837) (lf 107214464712756) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 810742501396086812) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 12617932860) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490073) (lf 8707854084876131860516) (lf 3490073) (lf 3490073))) (node (node (lf 10773348921001831055364) (lf 1135014320561684532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 876623) (lf 9298194927933650157598) (lf 876623) (lf 876623)) (node (lf 140203773452463) (lf 130851279847436) (lf 140203773452463) (lf 140203773452463)) (lf 3195211))) (node (node (node (lf 1597575) (lf 864774700667502616) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 1035945571368353878) (lf 1466531) (lf 1466531)) (node (lf 14967038151) (lf 1135023665873649748) (lf 14967038151) (lf 14967038151)) (node (lf 16980598971) (lf 936825693675831308) (lf 16980598971) (lf 16980598971))) (node (node (lf 117110136283269) (lf 900827138461597726) (lf 117110136283269) (lf 117110136283269)) (node (lf 855787295844221082) (lf 9150341748868272947224) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 1144019866924875840) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 6051225691885624573972) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 103914386186381) (lf 16107536451) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575613) (lf 837755299040804892) (lf 12953575613) (lf 12953575613)) (node (lf 1621351947657871400) (lf 15839158380) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3309861) (lf 9445732872617296904260) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 131953878720570) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465223) (lf 1080962877890134056) (lf 5436465223) (lf 5436465223)) (node (lf 1007733) (lf 103364025614356) (lf 1007733) (lf 1007733)) (lf 3195229))) (node (node (node (lf 11074117765) (lf 1116976279800709144) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 16107724896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117661972889752) (lf 837765194645454894) (lf 117661972889752) (lf 117661972889752)) (node (lf 114852675792889672121417788) (lf 6936714439023520940044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 94569275416616) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696767516) (lf 9298059816646293913624) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15504023779) (lf 1144046260170244168) (lf 15504023779) (lf 15504023779)) (node (lf 141303956250817) (lf 8707745989688981749780) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 34636696870927) (lf 963865987097739310) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953940565910847266882) (lf 1117024659453181980) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941613) (lf 140746079264782) (lf 1941613) (lf 1941613)) (lf 3522869)) (node (node (lf 1384489) (lf 1026926277485690944) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 9371846801737359360040) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 129752707727386) (lf 1859763) (lf 1859763)) (lf 3195245))) (node (node (node (lf 17985282052) (lf 837755301926486044) (lf 17985282052) (lf 17985282052)) (node (lf 2023615) (lf 1144039659006836836) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 7379535397975390371892) (lf 14967070875) (lf 14967070875)) (node (lf 139104664527037) (lf 8191291194421656813580) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10404224882845128286226) (lf 107213658783784) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905971885) (lf 6862900449926877265948) (lf 139100905971885) (lf 139100905971885)) (node (lf 125909316706469) (lf 9298276031209849946212) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244301) (lf 8707745992987516633114) (lf 3244301) (lf 3244301))) (node (node (lf 1581215) (lf 900818890849321012) (lf 1581215) (lf 1581215)) (node (lf 7896134315035445444742) (lf 8412526032412612132894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598572) (lf 1071964475467087940) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506497)) (node (node (lf 130303739076749) (lf 109960491696200) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 9150620980841263448104) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 122058407919676) (lf 16712114357) (lf 16712114357)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 878287699444989976) (lf 286739) (lf 286739)) (node (lf 130854635823270) (lf 131955623551060) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295802005) (lf 105564659777600) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 130855843250256) (lf 17249018041) (lf 17249018041))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 1144052853146370172) (lf 12953526425) (lf 12953526425)) (node (lf 138553297895580) (lf 8486457139288823463994) (lf 138553297895580) (lf 138553297895580)) (node (lf 140204578824415) (lf 891820483057057806) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 51131384569877) (lf 107215270019136) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575583) (lf 954857689472204828) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720617126) (lf 13289021510) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277083) (lf 9445615774628938547260) (lf 3277083) (lf 3277083))) (node (node (lf 99517413499043) (lf 878307492936286266) (lf 99517413499043) (lf 99517413499043)) (node (lf 1486246157188972610) (lf 900814494748966952) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9372026984762365821102) (lf 11006148622) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3178833))) (node (node (node (lf 1335443) (lf 954846693215076376) (lf 1335443) (lf 1335443)) (node (lf 93089501971846011145191444) (lf 1117010364661170262) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 125355869110368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 6936642381429482881036) (lf 16846250171) (lf 16846250171))) (node (node (lf 7822230218758660702340) (lf 86870747512862) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998078618) (lf 6862999526919656341528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144036915530023070) (lf 131954817892424) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70926889394241) (lf 8117261028144852451348) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 12684861589) (lf 138550008963196) (lf 12684861589) (lf 12684861589)) (node (lf 17248559289) (lf 7822284264148849655836) (lf 17248559289) (lf 17248559289)) (node (lf 893035) (lf 16577839214) (lf 893035) (lf 893035)) (node (lf 3244331) (lf 9445669823322025230406) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 1135009370007896122) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 8412553059507934543912) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 120956211920916) (lf 2023669) (lf 2023669)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 1143997877564981272) (lf 13221798021) (lf 13221798021)) (node (lf 516119) (lf 138546787385411) (lf 516119) (lf 516119)) (node (lf 1794139) (lf 9150422825756193669166) (lf 1794139) (lf 1794139)) (node (lf 141304224768221) (lf 7231970430594467725324) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1261038683667218452) (lf 878300894658461736) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 103916399665325) (lf 1080981568514342936) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772442787) (lf 131955757416534) (lf 15772442787) (lf 15772442787)) (node (lf 1157564759124345024) (lf 8117459186528457113620) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10551960982613777367054) (lf 1026927929101942830) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 6862945487022662680606) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441399517284) (lf 882803943590625306) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506487)) (node (node (lf 101166412513444) (lf 131954281373760) (lf 101166412513444) (lf 101166412513444)) (node (lf 184723389923400) (lf 1080981569588084776) (lf 184723389923400) (lf 184723389923400)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109)) (lf 3342701))) (node (node (node (lf 11611119757) (lf 900827138327379996) (lf 11611119757) (lf 11611119757)) (node (lf 1515577) (lf 1117019160754192486) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8412553066105004310580) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 9445723834631716569100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10404369013426501148690) (lf 1035935127954047016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298023808194401697948) (lf 9371657643955939688476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705543946405) (lf 12013633548) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 8117504225823265783834) (lf 3162383) (lf 3162383))) (node (node (lf 1581209) (lf 963869285632622644) (lf 1581209) (lf 1581209)) (node (lf 1646665) (lf 7822257243650597011486) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182222) (lf 999913478498795600) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195205)) (node (node (lf 129753983254668) (lf 1035937874786959432) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995624981) (lf 9372080988917983051816) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547861) (lf 108864805060676) (lf 16443547861) (lf 16443547861)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 878294296514854936) (lf 1106053) (lf 1106053)) (node (lf 20401618990) (lf 1135023663659057236) (lf 20401618990) (lf 20401618990)) (node (lf 134704470204565) (lf 1144019870012129344) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615723) (lf 130856648556636) (lf 8389615723) (lf 8389615723))) (node (node (lf 46732801187861) (lf 107213927727134) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 6862900447727854010392) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 9150620990736868098106) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 1071964470836232206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164998020038557708) (lf 117659288035414) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325179) (lf 6862972507520915324956) (lf 17114325179) (lf 17114325179)) (node (lf 6913040425) (lf 16577593424) (lf 6913040425) (lf 6913040425)) (node (lf 3490077) (lf 8707755023276515573828) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 954870335869190202) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695883) (lf 6641611585233067819048) (lf 1695883) (lf 1695883)) (node (lf 132507192107217) (lf 13959299086) (lf 132507192107217) (lf 132507192107217)) (lf 3342673))) (node (node (node (lf 1089541) (lf 83572212629528) (lf 1089541) (lf 1089541)) (node (lf 103916265447573) (lf 1144031962425442390) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868617) (lf 138550008840288) (lf 16711868617) (lf 16711868617)) (node (lf 70926889607261) (lf 9445399575458545303564) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 2080579607) (lf 1035914785042776094) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 7379535382582227583000) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 8486529204579442917448) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002353) (lf 7231862348601457147924) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14832607389) (lf 810743599766863918) (lf 14832607389) (lf 14832607389)) (node (lf 581699) (lf 9371909845535072895004) (lf 581699) (lf 581699)) (node (lf 876643) (lf 1112492471449255948) (lf 876643) (lf 876643)) (node (lf 3211569) (lf 8191345275000580702288) (lf 3211569) (lf 3211569))) (node (node (lf 11342766243) (lf 900825487919087680) (lf 11342766243) (lf 11342766243)) (node (lf 6375989263) (lf 9297996775047603634216) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 140747421515796) (lf 2007219) (lf 2007219)) (lf 3440993))) (node (node (node (lf 4764852231) (lf 756690508633669660) (lf 4764852231) (lf 4764852231)) (node (lf 1515687) (lf 1035953267949748324) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 8486403089496225153070) (lf 6376087579) (lf 6376087579)) (node (lf 139105067049149) (lf 8117450174931155845132) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10268893333) (lf 878307491728326696) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021021) (lf 1134990677303361560) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 1117019159478976608) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 8781641052375011262484) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 1116988374428614702) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 9150341752166807830558) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104127639781) (lf 882808893070671932) (lf 139104127639781) (lf 139104127639781)) (lf 3440955)) (node (node (lf 12349415588) (lf 1135012668542779456) (lf 12349415588) (lf 12349415588)) (node (lf 16174948559) (lf 1116985074618466344) (lf 16174948559) (lf 16174948559)) (node (lf 8389566549) (lf 122056797306916) (lf 8389566549) (lf 8389566549)) (lf 3285391))) (node (node (node (lf 1216014783430770703) (lf 85771235885084) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 1144040758518464614) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 7822284277342989189172) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 9445804899425009385484) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618172539944263818) (lf 1116985075893731368) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592315) (lf 7822176177757792567324) (lf 4362592315) (lf 4362592315)) (node (lf 1099004218327990436) (lf 974862) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293455) (lf 8191345245313766752282) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 1026927929504596020) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 9297996769550045495326) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735787) (lf 90169349013516) (lf 140203907735787) (lf 140203907735787)) (lf 3342661)) (node (node (lf 1433647) (lf 1117002668079775816) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 1116988376643207214) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991351) (lf 129755526299716) (lf 991351) (lf 991351)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 810731505138958360) (lf 1597573) (lf 1597573)) (node (lf 483379) (lf 117657073090646) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 1144024268058640456) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8255266875) (lf 140752387571806) (lf 8255266875) (lf 8255266875))) (node (node (lf 99516339658901) (lf 878300893987373086) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341787) (lf 6862945483724127797272) (lf 4228341787) (lf 4228341787)) (node (lf 69825364418591) (lf 9150485886046581620800) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 1153042459476590606) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14832345243) (lf 125357413204068) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 6862999529118679597084) (lf 1581121) (lf 1581121)) (node (lf 8121000009) (lf 16577691740) (lf 8121000009) (lf 8121000009)) (node (lf 3490079) (lf 9445669822222513602628) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 1026922978950807610) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794187) (lf 1080959579355201576) (lf 1794187) (lf 1794187)) (node (lf 132507124990160) (lf 15972810766) (lf 132507124990160) (lf 132507124990160)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 1035911486507892760) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460757) (lf 126453166162016) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295834777) (lf 136355549380728) (lf 14295834777) (lf 14295834777)) (node (lf 68726792364093) (lf 7674539165976971395084) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671546515) (lf 1134993976845107230) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 8486340027006813945880) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337444088922204) (lf 1080990367828721736) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358904001) (lf 8117414150532183326740) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 121508719730829) (lf 900815592314437678) (lf 121508719730829) (lf 121508719730829)) (node (lf 1859779) (lf 9150611967044938924060) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 1153019920293822476) (lf 16846266603) (lf 16846266603)) (lf 3375413)) (node (node (lf 15503515811) (lf 963875882702389312) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 8412616109902717845544) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 108861986488346) (lf 2056419) (lf 2056419)) (lf 3539301))) (node (node (node (lf 1155211) (lf 783712106397941788) (lf 1155211) (lf 1155211)) (node (lf 1466535) (lf 1117018061242564708) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 9150611976940543574062) (lf 16846135515) (lf 16846135515)) (node (lf 141304224653533) (lf 8117459182130410602508) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1515673) (lf 954870334661230632) (lf 1515673) (lf 1515673)) (node (lf 106115557073053) (lf 9298194924635115274264) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162274341) (lf 1144050653250650208) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 7305757414586021543962) (lf 3547567) (lf 3547567))) (node (node (lf 1302685) (lf 837768496066019380) (lf 1302685) (lf 1302685)) (node (lf 98531217785703672605851654) (lf 1144008873956327454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 990899682174271556) (lf 139104127590573) (lf 139104127590573)) (lf 3350935)) (node (node (lf 163834346553378) (lf 954873081494143048) (lf 163834346553378) (lf 163834346553378)) (node (lf 14430150867) (lf 1080989266169593896) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 107764756545596) (lf 7852433461) (lf 7852433461)) (lf 3391859))) (node (node (node (lf 1204243) (lf 1035913685531148316) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 138554572365948) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 1135006070466150452) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138711704186634747966) (lf 1153002877057400846) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15944730714125) (lf 1144006673658003496) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 1080956280014962716) (lf 4228341807) (lf 4228341807)) (node (lf 6913024071) (lf 16577101844) (lf 6913024071) (lf 6913024071)) (node (lf 3277077) (lf 8117450188125295378468) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 131954483036212) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1134993975838244894) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735759) (lf 114358605185036) (lf 140203907735759) (lf 140203907735759)) (lf 3342663)) (node (node (lf 909359) (lf 1144024265844047944) (lf 909359) (lf 909359)) (node (lf 14295916693) (lf 98967590010932) (lf 14295916693) (lf 14295916693)) (node (lf 2040055) (lf 120959567364166) (lf 2040055) (lf 2040055)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p30598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x254c4508963103e1aa405b89891f7a2272450c019005a0d4c01485ff0c220a2c14b80af0522096412a8061115226ec41389b7012a02dc4d988a0917326640ad48a9803200b41a980290bfe18441458297015e096412a80610d5223dc05b88b911523ef450d48f7852e23dc28e882a9173018405b8095117227fc46189b382b636a44ccc42711b122e631086950d2e129c45288b90a3a15e445b495380520064057839f00c23eb424380b7126e25bc04a895313ae22fc354815b094e2a3a4b7ca170d5e26ea49bc9850d5e258a470c0b50bc6179c470896f12ea10dc291896691c300ac2f380190bc606a42f285e1016a0e7c01488e1086e10ec24380af1f9224dc503852313bd24de49b81811076298c04a895388e636ba49bc9371076148c4154937812a369247fc84f0d42212a476c02b00421a5434b85810af210a47e248e18bc617842d885ff016a288c5198a1f0d5e1a844df8a2b146e0c4428b86950af2289a210c5ff016a09541488421086623364df8a1f0d5e1aa45158a33146e188434a85810422251a210c0b5119a0a4412a85ff084226ec50186af0d52283c50b8a1b0c421a542c08211128523361458297052209bc12a82530bfe018440f896312e21abc354897d130a262406986210e020abc34a86e112be16042bc8749043e0bdc49b897903621c1e2fd8250884300a400c828b052e02bc21085fb11ee025467e44fb8e821b6c38180ce88430a4412b8255016a1c1c27d89bf11da10840d88947041e15f451544fb816a1c1c00c828b0c1a0a44016802b086e0d4c27d89b70a46273c4e384c70b0f13dc278855b034513ee00c8021052e10dc05a870709f623dc04a85df00520a2c057826f04b2095c12a85ff072e018401685870b7e143428586d902b6238435788cd0c4215e453f48e19f9622ba466c6af0d521b743138a8e8e0f13ec014801905160a5c057825904aa0184466815b11c1161e12a825300c20abc05a84fb11ee02542ef826f04ae161c36e899b0842290c0d889490afa083a36ec21d0d5226cc06782b30e0e08cc36e87448b0f09541298061055e17fc05a86950af2161c4d389530362108247bc297052209542ff8827107e20ce41b8fad0d52210c42786210af21a5227dc1b309f6108441988ed84aa094c0308999055e18b43138a370d4628ca470c83f116e237604a8fca919b00a400c828b052e02bc01688cd107e289c04a8437084e0d4c4f78da911b30dcc6d548cd836613ec210883304aa094c1cf839700c22664157862d095120ce12a825300c210dc28e89e713221aa4157862d13fd13ee14889bf086e14744db44218bbe087414b860d052209bc016801905ee0acc12887490dc21cfc1198231012a05fc0c08833103220ec21b83531f5a157c27d40b580c223dc2ff88f111ca02d446a8faf0d52178447f86110c42094c12a826f052e0a2c34b8695055e205446684910b0215e4468821d119623b417b85fb036a10844708433094e23744488095016e033c3a7c2511eb61c02210c5fb017209443a786dd0f4a3d1421088dd06b610f446c40b591ca23c42ff80610056008414886110b6216dc2e585e30bc217942f388e911f6237446686a1043a23fc18886970d2a0abc24885810af2234447681c50c3217ec262826d016a10a44708f6187ba3d847a24fd7838215f42874fd58bc218427e9cfcf0d2d032601480210852055c0644fd18c4217227e7c39f072e05942554fcd8be209227e5c0611b1636c40a48da29f9300640168355140628ec4b889e7068606046e74fc7873e0e5c0b1843b09553f160e2826c9f871abc5214fc18dba1c1a7dfca871f3e26aa7dec4a702b53eee21c8fb994920e7c1cb89d31f0a1abc3008a870c421a4c34a831d09553ede11286010c5a17227dac91d030224127d9c2230489092611182489f6310cc2554faf91f6235435788e49f5b20dc42586af104d3eae02f802b003207c40f781a905b20b9c4e98fa98d5e2a1a7d3c05f00f93e96297854c9f4720043cf420b8c421a52104c20904c6082a37fc7d70dfd3e8623080f48487088c12146778cee16c43394f9f844a189c1564f9d8b7e13ca7cdc225054d3e662f586749f2f180c0df84cd0a1513d627a85b309f53e56098841509113e4e2f784f08f870a4c0ea46d9884e0d9a293c7750a4e1b643e14f918f921dc63f187709f1f0a340ea8f8d84c60cc27c5c5fd08413e2602483549f0f1fac3a6436986760da27c2ca8b14921aa44e941d383a6095c0eb4f838382131c28549219242146c4634f8180763dfe03382151efb1b943f987369ef71fc439546d780ce1b9c36b877106953de626b854a9eef1ba47bac7d70f511cc636c87309ee71dd4393c7b10e4d3dc623185c89edf165c29d85628e5b1fcc3964f6d840201d27b5c0751e9f3d3c3964f6988ce0e8a7a5c03b1e96019a7b3c53503fe076a7b2c043039613740c34f63883a3d862d687a10ff21f7a3bcc7f10ef13d7e297854a9ebb094439f8f5b90021d227acc72b0fe21b8a7abc05700e93d5603a838703b51bbe3f886ee9ea71fc43854f518e1a3d3e3f986f09e9b1f343d886ea9e97061c37387258fc61c927a4c24d049e0c927a3c4730bae19123dcc7bb0f713d161ee841c9e870c5c31682aa9e8307042884f3f8a2e2fa279ec42f017a11320cac06f03e906360c681950069) (ReplayFast.packedGroup 6 0x32447f88870262032447f8887025e05b44b749798bda19c24b7ca4913a63e143578a870bda188433849638dbe1da247fc0cb0052006407e88ff12a3037405548ff81fa032c1cf84890192032c5098951019223fc4fb80cb1426088c015802112c6211c144843901b225bc0b28fbb1f0a29ec300831d0af216047e2496f945e29241cf839700c2017c45d84ab092e3b4c77b80ff1cd5258e0498dae92a311d4524494385ce24aa47fc0c9016a032c47f493f898e13c249bc88714260e7c030805f150e123423c8dc31b0203fc6d748ff86de006401683530a46297c2f8851d14de131c27b819f1255213e3f5870490670c2c15347078a46297a065c5f30446032405a8a49019628bc302843107be27dc38389d31f0a1abc54386210b9214742918a6f098e297a383c0b50192032c5178435108e09fc3028a7b149217cc1118285109e2a1c3508a8b062223b431689ab119a22ec05b80d30e021b843a487070d3215e42c08a6f12ae17ec41947078c5a26ac46688bb0602087c2df8605084e10a4347850904da29bc0d78706919b01840628fbc909f0a142f982230056006446640cb819229ec0648a490be6088c05a802b0032032c142884f15161a8454388cd85ba0914123840b0cee22862ac855d034d20ce10f827f050a088c0d882ff04a21d2437087011066091c04780ce909f0c444198843850a0cc2419c2d91255032e20d8f851f7215e453780cb108e143e21f851d13ed032e20d80cb0896108602f83d900f9032605a8397005a00842ff84210836032431b8833087a17941b389670c2225c412b82910a3a258c4bc86a90a1e25f42bc8988906718dc06484210bfe02d44b888430bc618441488963126e1aa44be89890ab2188433688330cdd210e31b8971083600b4014839f07d217fc1d0802b12ea210c308825304aa0a444b189370d5225f44c486210b921a542bc84d0908717fc2d885e1126e2614350897d13120c4434a85790a2e25e236ec5ff0bc6254c12b86108c6f17fc2f3828b0c210326015822b003217fc36e86110bc606a42f285e10b9616c405a8421114218dc0648a17140e1a845078a1b06221a542bc85171415032605a84210bfe1b7430885cb0bc617842f2802b045600640d48637114216dc2d8841b0042210c53186a114b6299c18886950d2e15e42c08fcf038a03241364843873e121c20d85ff0a46210c22189fb0d4227fc1888fd290870604139822b00520064057884f11fe0c4434a88430a2e15e441f484f843a17f405c8095046a3aec39f84b70dc2213a31bc39f090e00b400c835704e608ac10e85fd0052280c51d8a4d07ba060429189e7088602bc41b8095046a3aec75b873f0c6e13543ee48a184e6087445088cd140628ec5268181058208c43a086db0e06148c4f384431f5a02e4470c095019d233645082730d5e25bc5318181119a3eb4221852313f5233610e80b9012a13ec11a48a1873e121c016801906ae08ac01489bb1386271c4eb818108e63bfc1a189b7088602bc7d680951d751e7e3cf86e10e02033a3eec6e10fba16b2427c79f1e8920ce1cf88e08dbb108420d802d00520e7c466843d07d20a5c306829104a602d413985ff07420e5c01580210dba0db441988a11f5a20dc3548843109e18842e484d10ab219b433788e1826e1222450c25504a609cc10e85fd00c202e44708a03114225bc35480d314361c0431086e1055e1d244ca82f704a1238605c821d0bfa01841ee85df012a034438087030dc21b6c3cf87410f363d1411983f905620acc25b8f9b133520ce2fe89bb1386209c1ee85df012a02e406887010e061b8436d879f0f363d1425b83f88dbb233421e82970c1a0a4412b80b5045610842ff88330db9230e45c8702906700ac00c8953098e0df427b84f10346157c2ad8a7f1f86273a36ec41b005a00a41cf83e9003208ac057825904aa094c01581a911c21b7441988c311ba140c2bc85c90c423f0c53f48dd84ae095434a85bf0a15230e1cf839700c212a40ad88c30d52280c46e88ae9187286c46e88c28dbb00b400c835709fa00a411580af04ae095412980610a1a143c1c185bf055e1b7441b86a9108623dc42746dd805a00641ab82730bfa02e44a18a071476177c04a86dd127e296a4a1c1811b9e369426b8095141e165c6ec48e18052006411580af1376209c4e3809503023692466c2970522095c12a84210bfa106c2ff80b5072e00b40108367119a02e4470851d1286272c4a98523138d250e1cb8021005a0d9c12b8943127e25444a98a3f0d5229da4a9c4c70a1925462918a670d5228ea4a1ca6b0a1a131c2918a5a927f095c12a825304e6087403088f7147e1abc0698a730e02188437082af0d2a1d244d1858105ee25440d8825091ef15e428748e1936e279c35786a913f627cc4ff86210d2a1604108893e919b209c7d6883710561aa4421884f0c421a542bc851d107d22e63fc8740915318b434b48a1836606c450589431fae283a40fc6e10e920942210c5ff11c218441488255016a108421b88cc884317fc470861108420a4412a80b5103e10cc4df8a1f13c61abc3548a33145628dc31086950af21474513481f8bfe1844145829704b20954030802d00520064057844706a6207c4b88a03106e279c04a80b71b5222e4457481f8bfe184414b844705160a4412c825500c2)) (q (ReplayFast.packedGroup 6 0x7261888330819708bc310866f01960326521855d123102d606480b5039208bc310883311ca290c300851b0a4228fc4f78a3a906702d435881c9019208bc4e7862111a91e6e0a682511f0e1c72117c9c3141507260b781c8838b043c72040c9839202d40b0822f136e278c1478601062220cc06c81650f36071413682230191071605a89b713c607240b0831102ca26ec300839f072e00ac01081c5137e1a6434a84ab0b7e109c28448338622180414780d910663f3c34b86990b8626fc1364833805a006421a843906a51e6e300839f072e16c42db869711da12aa3a3c317053d1b7e36f87468467087411947418c02188434946738ff21e6a287c60312a50a7e030821b844a18b415741f380be07c402f802b0032156c0d481ea839302d402f802b003207cc10d88e5106e2464140829f115e143c0b089b7062226ec4a481b1039207c40f583310ab60a140d441c9949a17340b085f705620b6416f82cb039221dc4cd821d01220bfc7ae82328a1f246414f883711ca00ac01480190c42290c2ae86730cda1b6c28785e912e221dc05481a9147602440c08740853f278c52989c3053e290a10dc1f3016a1aac35289db1066086c4ef893305c22622419c8fb118e23c414fc2e10aba19da10dc9db062202d435585f700c20a0414f892f136e212c4dd895b0362161c10d80d30e021b843a4825105fe26bc11282cb054d086e030821b043a087c0e489af05b20a9a2c3c0b9016e28cc46688be853f276c0f9806100be00ac00c8621120a249417088330cee0a7c3388141134e157c2f688830352296c4be82b90302161a482c9db06221804310869503e602d43038579120a11242f5867105c22482482c9db0622180431086950af207cc05a805f119a244c48285eb143719b42cb807c92270c443008223050a23b2482c029003202bc48286770aba2482482c0610a1e0b34170891310b6242444a8905141f025c23a80e31d5d276e05a86b10d4a07cc3038161121a273c4ed855d0c4219cc33682eb0bd6112446681709417276c3588a5293ef1d944f9c7eb0fd1235646a86010a3614844e589c713df15e4263850b04c61a52457c0b9016e287c46688ae93c7277c529869f1499277e35586a5151d26fe01580210af216040e249b794861aac53f474180c2017c75d8ea7020e38b22c3c06100be3bf476d81071c8d0a7e01480190c4219c42f585ed015d07ce05a829f073e121c244850f02da017c0f989b7123107ce02f802b00321ac4065890d0bda17a433281a903e5143e17182eb0b0d0b6e7e087ec8497088c125429f816a102c20384090e8204dc14f8657137e05c44e1850f0d6223544e789db0c020c7434a857905b5143e05a89c311ca294c300831d14861a542bc850e93871a9435389c293af0f642d249bf816a0b8419389190d4a249449986010d2a15e449049bb8b020822419c061044a20ca49bc6210cdd1d0602f893712321d040b089b792de290a3a0c05f005600643a081eb03e206a42ad8a42926f0e7c35586a501961d0449b80fd091601847cf802b00322624310866f136e231c40c8909124a24140d18091057215647da8eb4936f017c015801903d6157c0d4498980be2a0c4b789328e83088c142824681971d04065493780be24dc242888310b625be2ae81f0926f017c0158019125e29fc0f581f10ab606a23a0c6a50d62276c48689cf0c42157433747078ab219ba36dc2dd05ce161e48686b11231143e28d8a3e85b7146c4e5429f873e122c0b0822f05b60322117c8e50d5623ea0e4c9710d5626120b0c0cb149a1ab44e140cb8d561ac44eb40c98a36148406486ab1476290c2c38a3e819329fc531858714e502d605a80c90196260428781c902d229244238161012a284c242822e82c329240b0822f950e1abc0b689d282c3211c09b8273043a017c2428a130892177c0b088bb016e033c38186db0e8208d40bf81811256297c2af81f28393143c05a80c901962604139839f110e24dc244848b080e10244b78847012207244c487410db61c0c06a41c993020244139821d00c23e7c4d582b91a923aa4383829f13ee10c451780b9019e1c0438186e10db61d243a08251039208ba4b7c50f073e032c2448409080e032405a843f0e0e27da49bc0290032102c05847078a3a148c53d8a6f14be161e263802b0032161a287c0c9016a00b400c8a4912de03742878435087227dc1a98707126e26dc53d4937950e1abc4e9816b126d26de2f4855909e216fc336450f92de032405a8a49072e00b4010816f13a63e147dc86af14f62a1c2bc862114de0db42878445133219b42f48fab1255266601680190ab2165c1ab838292df032405a80cb12de221c524806100be00a400c899902da274c3578a870c4226cc0a08671082202ba4d9c2eb125526660b68f8482c305844cc496f908e260413980fd012225bc4c487410db61c0c06780b9016e28bc45d816713333e14466c31d119926261588273043a017c117823302fe06042ec892b14be2a1c2af81ee92df221c4c0806112de0b1415c8fbe92df221c4c0806100be00a400c88470152024471788ff9d52041c75f40cb8192018402f88ff110e25bc065814105d20b6c54389d311431abc52440cb92de032447f88870196088c1cf802b003204dc24385ed048e092c1428f8514f61884450866e92df) (ReplayFast.packedGroup 6 0x3d342a6499589a6260239dc7b10e751d4e01e8752932300a400d80709313013420a8352930300e40358f4d0a9512c63d887cc895b12c41c984ac92df0e541ce84aa92d715fc2bb83a29153180418b88a88d2f180434b4967852a07524afc223013e0a24123495b80c20a9e11282a6919705d47a54161919605847d48a4892af096412a815a8f1b1e341c749518ede1e424a3c6ed0ebe1e5a153c315054d250e31b80a892770a740828866925f08140e0858892571bc447dc7f30f8d032634e80c891ef1aec22548e58bca23b2150c21f01c60a8246ac21f054123463b087ff90021ffa465c16113a5229622b814901d1228604080e891231c14033476f8fe61dba42bcf91069520be335848a9037020403280e91ea61b8a3a9c75300c9205620584888ea70d24382c6ed0ebe1dda36dc77d0fc61bca308c1370915083e10780b5137618443a388a5073e017c36d893b1196087c15b861904f20c943b287610fd6200438287530542205442f80e3113223344a381630916252440d8477017239bc07f80ce902b26ec40a482b878e01f240ac16902be206c44c80b701a51b6e10888d1043e0adc4158891105e038c42b8169102a09ec19287650fd61d340fc81fd1a8e1b6c128482f80c207f4744482b873e057c245885711ca11dc3b4c1fd1d3d1b6e05b80e3102a05a442b461191f608444ad44218ed21dac3fe420f88423e9c1078601052a18442f285e3114200b400c83570b62172c31b8747073e017c0158029078e121c0e981d502fe06ac13186970d2a12447e38597015e07c4158882b14062654417896b0982087c13d86da8e871fac3a1482b91ee24ac4f389fb105623544b3492b868637ea47bca3b14c620ec4ba88d588e6025476c48a1841e3e9c1ec8601052a18442f181d5037a22844f38a3f0a2a28ea450c6af13f6298c28a8a728fd30254119420f8fd22a1c450820e908f20043a9420f9b42083c0fe89568fd309f42fb8747041e22944238fa707b223544d789fb11ee0c943b287eb0fd2182428f85d303a6298c0cc898491ef017c15882b3130a22dc49748d584fa17dc02f85cd0c121fa43f58765064a0ac415b82c112be242445bc19303d5229617b82f91275211e18f8160907f0c6410247b5820e3aaa3cdc5190a3e295a3a4c1bd0a190bb6014801912a10b8e186897c845f02440ebc4fb0465032605a81d70192248448240c983ae02d414680c90bd222bc53d88d5051a0e841cb86010622082c4be858d037a0752064c0c903ae02d4170801905ba00ac0d5828d045e0742149c5ff1fa908be1d0839704c609ac0dc81bd0b1a082c46a8fd514f5075e06480b500560064117828d05c20b74149859d0ab206ac0eb4293819208bc16e82e1016a0a341d0839f072e00b401580190526195433385590356074412f826304d606e40de859309a21a5c2e4842302ce12aa149c0c9045e0b8c16680b5051a0a4c1d083970b4a0c9c0ea81af04d606e40de85930c421a5c24883d905d91b6e11888b90f690bb60b781670db60bb443f851910d91b6e4c8851913450bb61768245116e14644524245843e0c04071824485db20ac28c883e848b17dc14180b70f3508be14980b512420324117824504c60c7436d82ed0c020e7c1cb857911ee1d04370c4270955091605a8921045e1884300829301920e841cf805f005a00ac34a857905da17b41748749048a286a176c921045e1d1c310805f108e0bb42ae81ef032e1b82423c13711761b823a4c6210c02088c2f687490b92156426847498c42180411185ed05d2172433684d10912101c0cc84f48dc31b8435889c70a26272a370ca3b0a2628fa14fc3fb0b910a4e05a89210192250c05a89211256274c117820f12ae0be431080c90562017c4c0821d04e226cc14988cd063a3ee4517829f0af217f41768a6f0aba07bc0da817f032e297c2ee82310e7e1b843a482510172058c42348bb8bd215643364293917626041178601149202d41cf839700c2221c4a981710526075412f8263055e1a5c4b784ab086a12245078a12925702d449080c905c224aa4bec1b90409254e0148019019509161cf83fb0911083e18d85810372083a064c0c90c6e02d40648223050e17b4123839f048a18844a9867092df26ac4c686b11335091606480b504460a1c2f68245032624cc49586a51231254e205892582621222064c0b5019224862ff82951fa9244e18d858c819302d40648905051a29ec0e488d4920b290c53d86b1139d1c1e2f48706819302d4064888384c609540ea45b980be25ba064c0b50b721884064839f0056006444184890ce219dc2f4855d0356074a441c5b90c42180434a8697019205a42268449084e26644eb45b9816a3e3c117c22f1f09032605a802b003217ac06484850ce219dc2dc86211106244c117828d11aa15642ae81ab0662098c0e848d594861a94541488391aa02d2064c5eb00c23e7c05a80c9110618843378905122729ec2ae892a920b180446a4883816a220c7c288ed8bfe235614a8610910702d41468883115f17fc3084883851a0e7c1cb8061149226ac4c0888715160ae4198830f117612bc24d80e31dc5032e06e80a8819317ac06586710cee188406440cb80be032c3108653110607c448c488380be1a940f88932819717ac065866f1106032606486a51311220e05a8833851a))) (q (q (ReplayFast.packedGroup 6 0x3ea41d184e309d20f8423285c8a08f0fcc04c504586e640fa821c6590b911fde37586e30e621bbc3fb5041807605d40358f591ecd40fe26e834aa07b0fcc1a4503b8fe61bc43728068a02f405c03a50398dc601aa81bc04f09da0d5a81ac6d30da2188434d5033862e18b434d5031898e142a7f1c3b11fc540be2078356a05b18d4240502b8a7e14f4814c3fd081a1722813c777204b1bb403250238ef21db2810c4e90ace17ac1ab501f8bd619c280ec567090a0d5a80dc36f06d11c2e38580c29fff01047ff501986fa3e22074c6890951030e040810301d102fe05f80c30069405e7a781da9f7f01247df50158bde1062809c6390aa11c2e3858fe8a02305d40ed4f69878a3da2807c5ef09e5403601f818b0136134c1f58356a01718e42a65009884e0d92803c1fd200a1bc403a50058e5a14bc0fe87850026076a801c52f0f093dae0fe8f6b14ad40063a587c49ffb3ff40ed4fff8a963e447f44d498e9635227fec7330f193fee08380689ff304647f04ff78406076a7fac5010ae13fce228878c9fe305dc01a4405880a17227f7c10d007201aa7f6c04d06ad3ee608c8fb89fd7139c27785c88cbb119c32e4fe987e60d327f3c5e3098e13ca7eac04b1fa93f963ec85709a8f114c6a34fe38a020d7a7f0c08501e93f7e026841506ad3f76297874a81b7035c06d826c9fb70f0c1b34fcf884219127dcc08501553d1622e845f09ce172279fc067000201d279ec06300f9295e2978a4383fa0772505c52d0402200403a8077093a00343a548dd8c5a0c5c154481b84023d5a405c149114a002403948018a5a08042b94079801601e23fcc52f03fa1fde03a800b03b51fce0fe8f568fe307f403a4527866a149a3f5c3c514151b5e01e86d68fc7181479e47e18072206a0d6c3a703591f7e19a8fb88cbb0f1432e47d7878a295a3e8c60111b91b661e086d886930cd41a4434d866a0d321a3c335068d0d2e19a834a883b17f420e47bb8bfa3d12304c5f70c11107e2fe841e8d0317e434046838bf21a0a33ec5f90cf919fe2fc867e86bf0cdc1af476b8a263cfa118c21d046108d610e823486bb0cdc1ae475f844a290a384c76b0e1109463f582508e671d7c39947298ebe1ca2389c75f0e251be63af86f88f0b1fcc3c240158fe60052391c7f30e451e963dd87a48f3b1eec3ce47178f761c5a3e0c7f90fbd1ec63fc87f68eab1fe43aa471990021c623aec7b10eb91e2e3eb880a8f131f8c3e0477d8fc61df23a5c7f10e951e1e3f887d08b5b1f842d6438f8f120e3a3c2c787071d1d363c5838e8e971e141c742518e9a094236ac74b04a1005636a80149eaf0ecc7ab47498c061d22105c601041520ce35f88329f4301847d04f838c063e0a07bc06101ed03ce03080f281f3018407c40fb80c203ea1b6c33b06d90d9619d83648d27180434942af844a0aba156c22505591a6e300869a8d2b180434a40f580c203d21f4c33d07d101c602f80708d33180434c408d84520232123c223048d1436301850c9e83180c7a045118c061442284c6030a11142e301850a86d70cec1b5436786760d9a268c33f09a10d4619c835086af0ce41ab435586720d520bec22702f910be302842e93b70ce47e745bd8b7a276a4c4c33913113f663608920816b1a7405a4f8986723e227ebc3eb09111ebe3eb87ae9fab09b406d823901513f4e2308a1e9f9f013c20984ef06ad3f2e1e183a29f5b117c7d64ea9866a3aa27e4c33b06fa26227e3c45b1f8b0f043704fc3872612223ecc7b10fb13efe19c840706ad3ef629789809f7719ec2b94fb9807a137c36b4fb58c6a134c2a84faf878a116c25543539f22152a0d6c375079d069619c8407009e0d4a00ec1ad003a0692147c285051e02a27d6c45d0b913eae39887108ea309443b587508e1b1fcc3864fa986720d4a372c7f30dc93e1e0cb81d29f0b0cf41d14f0f8672013c1aa4f0b9e1618e47874f43844a3d0a7bec9c513ba1a944ea47a98f521f5c3b94f5b88b612227a5c62b0d2d3cb631f854c9dfb3df410b42ab844a0c541554ef7844a0aaa771c323058d1cf63af873c9db70f7c2e447df8fbe16b276cc0ed001e077a75fc29d1b813ad601281a68e3f1eec38f4ea9807a135c36b4ea788fa3a7e3d387908f8f1f1c3f987908df71fcc37d48579ef2135c42b4e9b8826100453f4e2d87020f6a6a4c7c51ef11bf63f186fc9a8f02040764cfd93e61eda385c70b0fe21db23d1c7eb0f450aa611282a8951f3cb41db8e9a9517116c2454a83874629fe2a185410b9129ee0988a778816123a537c017004a29ba539c4330d9929be0f881a68f9b1bac3d887cd1ef1282e22d8a0b126e12ba535c0310745295e34884ae94a71a242c74a4990aa059c4354a438c4e0aa251fc3a3146f0cfc2e44a33896e11fa517c28d066128ae7bd87c4944f0a7416346ed8ebe1bb250fc4070911286e22d813b1029284e39b82168e571cac3f887348f4f1fcc3d34a0b88b619724fdc5eb0cdd27be1e989e78432278e39d879493bf181430084a893b7097c2e3850a8a4f149c1a548a181fe228240dc0ff1035274e0b4844c8e1f1f5c387465d8d1212ba328c6510cba17224e7c2050b25272e0e58f80938705fc0f749999332019a4dfc40f015526de31f81110a9a3d3403447ab89621eaa194c329065e09b24d9c229044e00d24d1c0651333) (ReplayFast.packedGroup 6 0x472637291c78f222cbe1bb83ce96432a545908095165d47161d683cca387109c2244ff988c23fe260ac10b00d5302e09e80ac97f717443044b0b827e01c2584cfeb009e0d5a583cb0917f62c1c1598b0a97f72c2415a82b917f52fe60a4829d16d92c265848bf9057e3012601d1c3182a300c1598c0aa387470c60282bb17f5470e15b82c117f1470601e8066a37f0eb403a51bd86ee34228ddd13319e946e68ca8df0a36f04dc8dac663091d46ce0e58bdea3631e3c1e7480b9ea61bbc1db880aa35f072c116818aa35b135c1bb834aa357165489851a98e76469e0e58214a34b015c6be51a3807a41da8d0c0c10069467e30186010b25467636f85aca33712543dd51998ffe1eca8cbc3ad00ed46561bb83751bdd464e1d683cea32325441e7518f80820d22672c3cf0082455a65ccce5197146360e58dd8a3170e742ca85609683146c5a0505f807a417a8c4c39d0726461e30186010b11461602c8368a307012c0545181810602a236bc3350dad45fe26b84d91aa945f60409178a2f702040809179a10245de7a888a4a1d3012c05680ab044643a2672d17717d2148c67251778a4a147c5ef4cb9978632e42908cc4a2eb1b8c0335173877e16641ed51718a5a0eac3a5516f828612aa7bbc10d1fde3ddc23e516d88a611fa8b5c45107521e128b4c43306cd459e3738771069245961f5848e86bf015c1af44a18cf612821aec05706b9458e2338155095545866a3809b05761202061c4530185457e3d48480a2bb0a743c6873303b9251e4a383d0a2b708dc05451598a5e077a8abc951069145560839153807a01927d0c0170046118409480f91f4201c4245831505aa1d7a8a8c4fb0469453e31b81a2a29b15f40e0850aa297034c26087090f79452605c8275019e1c043818fa3117210742d48232a28f119c07b46238c4618941d150b9809a42e28a2c3070cfd450e0ff81dca2830dc41e6513f826a1222882c03b09b2441289ec61d11a944ee30a867ea273175c13d82c10fd144de351913585fa0c92660c5790d3132ee17d8324996f25ac34a495f85d2257a5e2c0b711c10aae07882aa978332dc5e28bc10a262efa65bccbb0a42146c65b4cbb9982145c65d49f78d5a09f430489f7064944ce1d683cf0f2e01d2898c53b0ac944be31086969467114451950ed8292115c8768072a25b116c895c3c5074544a67d68653090d449e01d8066a24b0eac1e74f578f2e3d5a1e5c4b50795448e18e869aa24318d4243511f8a5618d42b2511d8912123c227863522371d2c3e2854ca1870e544b7c96f09520c7434a4fe1a1863f8288cc39d0ac5445e08f8461091144561ce8488882f011409d8070880b105c202511382423f8206cc0df01b209b2074c3c501d14446083845308f9443e1c7910d9eea11ea839c11902aa3f82837c5690ac6188c839441388ce41ba200c53f0a7a104c20085c88f2f1be43cb47298e521f3a885c6890959442632f8486a20f40ac2b151058a96440e7a68066a203251c03350ff88a61e1287ec03900cd43ee10a807721f31bbc39a50f783fa1bbc7bd8f6d21eb002c8674a8386762a0a7b2c175008613747b28f73069543ce2978857866a215a878c19f015943be1d98f6aa1db1be43c650d78be2435a875c175030d43a6041826c9fcb3f943a650e789a618d42b350e58c4e3bda871c4d31f1143260ba8043219142d629690012169418e1d89062a047408c1a550e188ca118c85f50df8a5e40042a550dd8086137c1a650db80ae0ecc03950d988560d9a86bc19f1f6542e620790b895070f0c54150d5840201da869c1fd03b143460fe90cf8a5e076a866c0f9211a03d27b6c3b91ed9432e1008f570de61df47f1420784d2081a864d0451ee63d9200ac1750029431e24584890bd6188c2e450c58c5a0c5c34a50c3862a03e281ec041207943062358469217f138c27485c8a17b1f6437b50bb880e42e61be8fa8a16f0ed42b850b589be42ce296854a947f116c244848b08120fec3299075147d42c62f484f2a15f0ed43a550ad8a5e3de2855c289048d42a61a189c8a14f1b8c3bc86eb0e623f8c852c00b1ecd428e092808501f142861d180f90c5e0aa284fc45b090d06460c88034a13b1cfc11847a18a6a076a339c3dd083a0fe433987a0a137103c7d44025804a06a27b4ca7f1ed142667a78076a1070cec841509780b609b284ac42307d1424e1b9908aa12314ec7b4c0611ed1423e24680f9211b0c543af508b807a135c83bd07700c9422683186f0a10f12dc23d508583ce011c03850838a763f2a382c7051fd11f860a487e0a1030edc0a48076a0ff02a42f980aaa0fb134c465c1cb119541ee01e84dd20f3019c83bc705069541d629f90738a7a172282ec03d03fa41747ab5071815202ac2f98fb2a0df055407a506d810203fc452506b8346069c2758246a0d30d7c0fb84fd0b193fde29a81751fed419e7d685c90a7e0e8a832c3390745418e29a8784937f01344df504b876e412a830c02f034d1b6e2768f0e81670d7c36d8f56815b02cc00d80aca0bb4174378505f91220d2282ec6e500cd414e27584e520a5416e32985c8a0b3138c274834f1f5a123482bc5570745415623485c89f0b19943298fad1f0a1722829cfad09161224329829ea0a30c4c3af477b8ef6413e3728feea09b04341f98752a0970524039504986aa)) (q (ReplayFast.packedGroup 6 0xea41e54a5b87d6417a51dc3a3146f0cf451b4a2382760214230908f2225285e0f38566940f0cdc22883af0e9527ae2698350938f0134817499f88ce41ca4bac461023e287a4adc4510901253689490be925f07f41d683cf22661e44005872d219d247602484071f5123a6213844691a3011403848b783fa3d52459c451215d20ee0fe90fa8d070b54828459187820f14284458b8b220e542c540f3810a03ca33fc33b00b63fc233ec10d02163792210c615084244da2dcc6190c890b8e2ee823284f317cc05190aa841f247413c8a63041e0ac42dc420f841e1a0c4e3869d05c6267c17b867d0ec21ffc41d8a670c3a19fc2b5820903fe253241dc27914c6083c35b8a5a8f37102c1234683841e09e453186c514b519f617b827914c6083c34e832504fa297c3608a5a85c709e4531923b123909e6107827905c6271c35f8a5a85c709e410782e30d76296a171c2790e8e267c17b82b713ee297a13cc279138e0b8c4a6867d05620adc34142e384f2271c171867d0f36247233ec20f04f218d43668a3b138e299c30a869d0cfa093413d883b088210ec5038a231e8e466c7d187f48cfb19f413c89c7226e299a33ec20f04f218d43668a3b14ce271c17e87610cfa1ffc503923f08661254511479b85620b0445b89748cfb299c13c89c705fa1854107869d0ec21d8c3ff87b1247e3d1c24d82b1056e22cc4ad899e85c709e44e3821111d109e610782e3129a0cbc13c42e394ce1854107869d00c20b8c18688e90f361b1c52f8209040a1734140856b04d218243f287ff0cfe19f4184849124711e6e18683a1072e24bc104427994ce296c1838615041e1a7403086c71476297c2e6827911d20a0430487e50ffe1a04248849b092a22cc511830f073f03140ad4279841e1b1c52f8a3b0d3a07fc8a2880513e61e8c304824d050620ec0ea81bd0f3627ac21f8439140e466c511420f84f20324531820f14ce1a8451d420f84f2032405a8747133e083c171839f129921ee0fe8e7c873f298c1cf806102da059c43d88b31476122c071884388ee07f4742420f84f203244e3820f14b509e61cf8061072e09e41588843129a07f4744829d133e1d1c4ad8a67116628ec257849b1d45210e02f891d04f20ac40f5802b0032285c4cf88d1138e0b8c18688430351234615882b714c616e62dc8a5a8d07285c4cf42799b4207f44a68279116607f44a680611b96052470f839f072e12bc4dd8a5a84f30824030883f063209a40dc815b11d212442b5816702c6271c13c8a5b0b02299c17e832511a21a0a929c6eb00cd494622080a8a46b176491a524f8bb208ca210c4210c8549364b18324a497174c1185249850a491e2f68fb2927b04dc49e51db8ba6476a922c06100be3a2471480ff1cfd490e3a18232a483018402f8d75053a35e250bc061142d48fe351923d8c2a1a0291ad23504610c4e189858ea477018416a8f9ea473056c459523785fa48d645c8763064907767bd8f5303ba07641c6800f01d948ce30486450f621f9a84cc3b921323fda905c3b9241527de2e689f6927b198c24548278c3a1a0213fc2870be20664124427984fe09e44134251927a05b442f405580a6015412852318e9e034a834c28b048d293614585e71f65280e1d99068916f017c45b487190e2293423c8a02a45f0e7c2444a1786263e6a445c66b0ac901d60068074905f04dc417487190e211d423b8a1690e321c4239888a83930a4435e81c88d1b1a340ac84aea407178c4764fab88a60a749018fab22853d5e0fe8f57035948b610a8279042d48ae09f9214a4530444034522782ea3d9a539c66314e646da912c6690b91488e22d83bd095d4886215850704d946c637791b0a43f07f490ec7f121f2085290cca8b0cae19a490c521b80f6169290ac0472429486622d848907f6172453f833f2259485e1cd8592a42b078c038438986460e228a1c5352285484e0fe8214a0130f04804520ba41601d28eac42723a9484602b8fe2a41f114c9014e9f9d3e11fa906c39b0069327e3548c9e9d6b005c75a520b8dee1f642b952098ae2481e39987daa40b131c2844f599fee3d647f743898c7a0b1a008c38900220e2c901829d0e221cc40ef5203853a042407640898112054407a5201825e0cb417a51ff89d613942e451fd928e3fba8fdc4fd0cf215d28fcc4b507520f428fbc32d0b4547d61d583d094d7018423582a514d50d761d9835ca3e719ac09b8567091613ac2728faca35b2014340519186ee46448d6506980ae1bbc3bc906900e90e3e297829d071e1d34387873101da003c8ac422b84560a6c31a82f2a3e314bc1e887c70a9545be01e834886bb1de4377805706ba01cc20d916ea3df0e742aa848ca3db18d42a451eb86921ea423d51e99eba44e21bdc37b1f51479e23f9025a04a1eb28f2c59d07b5478e2cd83da8db30cec1be86d8a3c30cec36c51df88b64422470c27511c1035605d87ba819b035412680cca3bb185433e51db84ee182284bc059212d476640586e2a3af0eec1de842e980b0a7460251d588b60f042544c778bd617b40988c769f9701241ab4c7781ba02b2590c7e308892ac603781f0952b2c8454a8093012231da54acab115292b1619d8fca95632ac404b8ac4a3a706a40f64a6b94d603e28e8c37d06a1009600b8024a39f118489f51cd805e06a28e5c3b306b9) (ReplayFast.packedGroup 6 0x4bc3358a7681cf039c075800f071a077a9b5c2e5015d408e8119210a6d30fec1f4536781ba302a8dac40b23694d962308814a3df0d2c1a484d307d647ba8a0c3a722814d8e32f9284a6c3041c405535f853a4d7a945c085023203e270cd28b1c2612e470c535f870a0e1c76c535d82ea1e443918182924b116c4925025807a0444812935b8c7a28ca750c3ab1d414cee29a933a8dc30eec3705359810a04640545275a4ea0d2a9abc66b0acd4d56188858ea63f08a498f533b807a4cea955c223044e068a851c14321b542361dd93549ff33fe4851908d25554d561bf83daa6a71ffc34053519c220dc4703534f88da0e8a81cd0af022240e27eac1191fa94d361bf83689f8b05547e252c584063eea881c63922064b129a5c3b70e954d2631b81a8a68f3dd42405193875a464c3cb8076a68b0e3423d52ed81ba04c420592ed14ed3f560428fd4a68717fc30086d0a6830eb48805103807a440a910c3c30da61b3c307868b212e0d9c9108368a67f425c8f0533d887a1b4a99dc3b92673080c3fbc7f700cd4cde82a80fa94cf019c37586e30e621bbc5335157a2ae0f3a99ac29d020a077481c429f88120a7a2b7c5f90bf615ba951c23b25454aae09292aaa6670eac880533181fe4a0481c532f853a0772996c1b912cd46d609e91b4a65714b47bc5263807a135c93152a1823e4a823afc30b059a1d7a994c131091d492606e8131091e05c492480aca5f7037420592fa9347043431c89a2a64f440c8595325a57a1baa465c4dd11954c8e3e786ed224d4c8619f817900694c7e11180aea63b00f498dc067255f4abc37544558a6611543a5531986e600f48538066a62f17a427c51998d02466425f531587564c1a989c2b7042d4c4609b848ea5831b9c3b892c0a61f00f48e480668e17114c3855281876a4a02986c45b0fad450e14e9142a61704b40545309801e3ff2983c52d0ae11eae3d58550a60b08e405653038c0a180425653018c7e15428b2c63522c94bfe0ff853502ea3ff27f2c5351fc94bf63c287d2a5f704c405552f988a635d252fca5f079d4bde19a9002a5eb1ae410552f38f8e1542978c30d06614bbe2ff844aa5db491c05652d79ece1cac96b52eb8a5a0ec43a54f6387e20fb47b152e9866a14bc6a452e186221a621ffc3ff25c1302e2058c0aa5cf198c0f652e58c5e0ab2971c50706d94b8604390948f830b9c05641f98f8207e296fc17909a14b7621180e8a5b71e443b792c0a5b314b42a652d5808e078c96a52d783fe085a96ac139047602c401781aaa5a74acc3ba52d185ca06a2958c4d700824ac41a552cf88a645c2103c265040d4b362588550a5973dec86743538086137c1a952c98446089c0d4424383260a1c1728242a58f01048c852c589ae1542961c9e304294b06021903e92a3088c11385b70b8e13c40d446d5835a254482241fb8a024a6a0fcc1f903f61b52091c12301f14afe95a83cea02314bc80852b789ae14bc95b800506a54af63ec929aa577135c0219191070e0d4a95cc45302120e3a95bd0ad1456433a95ac7c721594a6e29a929a981708ec60552b389623d7a958c775255f12c485652ad83fe15ca953d2a70aa1288e2058a22a55314bc95450b5866a42d2954d2a9253d4aae230848ca55328ac80852a784324a9647d8736a54702140919182a543118407b529f89be152a94ed0c707454a6e0ff8570a5330dcc6fe5297824203ca334d293091219a47d65295a526196c7d652938916123c2048faca1471184851419183420642830c01b20c14a461ce8564a3df15a48f78566a51f04140858da2a51b0eac1d38e04a51712d425d8e1ea5130e9c943c3a91c01440688083ce8f4305d43d052858ac20e74243528387524a0622b874aa15f114429a90aea4ff114c2288ef0a4fb08a411280f8a4f70dc41e7516789720f32095c12b0cd649ea679c66b026e00f48b3806684430884679527b88c2122a93cc0850246012c11d80b0a0ab11ac82a46d789a61b5a448c891069949de1ce848aa4eb25441e95273873a159a938c36f23c149be3c891f8a4db007c01981a2a4d716c42df84f6a4d31814062826ca4cf137487d52658cd604dc5454fbb876a3eea931c37306954986280867b19d5497e2f484f6a4bb25441e544218d46108291bc6a1246d46be01f91aea2a309d48a850ed876e43b2385c0410e153cfe1d68f3ea133080c84c47e188ae1f825e2c275178943be02b90ee90e303f4438401180260042822c0432089413619a904c9fd301047f4524b84ee492a91fc2fd247d0d7e1d9835e904f0c0c413525b877a478a89ec3032279425623190948cbb055432e4d478206351a1a9c3530695492616e9248a4b301247d4495f8bda257a92bc377247748ec1e7525586de4492929c461158948ee4a8834aa2cf0ddc8b3523988c2047c2454fd7823e11847eb4221807a088492951298dd6444e3989158a1f70ddc1a589512249434e1bb91248a9f1f142a744a1896e1282865c11902a603cc1858170a14b17c4278491392261622847c0db22b51c1601e87051fdd088639882208ea70cd43a95073809201c2828c73124a5088610f822121a540be0aa8467023a03d27f8c05721953d561de83da9d4708047c045278a02149a742d0a51ed91fe63c786ef0f221cb43fc4a67a1ea1fc2531c7250e5d297e80187908797)))) (q (q (q (ReplayFast.packedGroup 6 0x146428e8be0966f2f742928ce2966b2d0c28b8b009627148447a4aef88f211dc5024aeb86160aa2574cae915d62cd424f8b3a95d7126c24b8b3695d32bac574849515dd2c3e5888b1308e62c3a21cc43906d210ba0dbc1bb036d426e0dc909aa83b18e4519540f808a04b403851cb88b604d450f441b8766472c9f9841b073a03a286dc461281d02ce02b83b301651fe61d687f907a1433e39690030ef307fc00990ce879b0eb43b687710dde1de43c990db2396125c1e64c39832630e20dbc1b70069506e15c809105c550663148692a82f116c32f91df09160fac07e8752a82b166c846504987821b641be904926eb016c9ba9008a8270cd485754118b2e0f6a83bc03d022241da0c5c65f091d06160c5800503094d3e0e58dd49f3b16c47ce44cf8b8a16fc236417d806605f42e285bf099e4d3aa07c33b07760e8a468c13911a1450687587291ebd28ee86d87972281155632985550cca28eaa06c40b1249502e29d83c520c950262c78589038214329bfd17126fd41661c99058a80f18dc2264fc588ce3f12960d2c126d95016204909e91a307a44685027a73e041c8ec4c39850e491a325c1b9204d191e32385a70c951e6e145879a985b064c5264c298d6a1d025afc6bb06352d761ed807c96b72d6c6148b5d093e30e25adcc2d16b612545af4c2d892e126c61654038672138c8335401826a42129ffc1cb1b9932963538ca4a4bf0ce492f52498816492294cc3772531494e0309252a0c70cdc8314801877220029f6c4e527d94ece14893b29fc302147f053b18bbe4ec27f1c03d1fc54c360ac930ca14301848505059867241628f9c1e523e5431e1ce90c6a7fb18a41d153fb870206928bcc081020645e29fcc45b227d4fde0228fb8a7eb125c6f353f380ae1a241e280b38b1e16240fb84fd016542de29690b6a5d70cdc97548b78002001445b53f1875a4b6e1bb92db165d4fbe021837709ba49d23d4c34b0f5211fa9f6c1790a064ea29d0c1e727414fae1be86daa00314b480090b2a7d3171427953e783ce158a9f2c91304094f8e2c489131e95272e0ff89ca899708044e5404d809a132a9f0c41506f701341bd50d5877243529efc38112393e0e2be8f82a7bb15648585191875a46440009132a7b70fcc7bb53d98c4e0aba978c5010a5a0ec42b852d1a5a2069a18dc58106361a52934c3732099426e18c820ca04f0c649344ca58d3e1a946524fa1851a4bc27a8c03d204e0d32725c4d709ba392a109c1fd04261fc2265c3812135022e19d805f0252118404583a31f42431c2658368818705240618f5121b54f5e02d9374a7ab11840928488824711ac09153d38cbe122a9e8c4d31f954f3e7e590730abe1232884c4e909c63eb488453cd8a06403a263c4c706d1132626484f2a7970f142c9858d0d1216929e4c4c72051299e0fe8a66a0930ce400b8021209107867a781e0a78f07a458553c58dde3db29e1c41512491c4e389878ca78314b479653bf8db2005c85d53bd87d64e9606e88e89d373a6c9d253bb83d24ee633091aaa76f049c90a44cd837e133428653b58466044c38b8744a7671b1c45753b184ea025411a53af87b215929d6c04b047606aa9d5ce531c5e040c71c53a98a7a13428b4c43d22d14e9e1b98ff0a74b0ce489653a389da013c0d353a1825a41ca9cfc10700c93b66082806a81830f94060808c8e271c4c3998ed8936f14bc4db5399826203749cc539d83fa272a9a0c133210946a69a091a91a114e6e111822901954406892879122021cb47b3c0051ecd4e6620580aca71b119c112822927194e5e12f939184a60752985c2230452011498553419a4e46a49a0825f04a60ddc0ea9391272e089c111804b03514e4612f825303aa0f1c2e385b709ee4e4403e53419a4e097c12981d526824e441bb93979eca34129c8c2270446011c0f381a2a68333bc1bb9391268233d29c5c1e527154e460208cfaa4fb047c93e538f8a7644b279fc3ad03fa3cfc59751a99a4e4e3c67a83c723524e0c03e51a983fa4e4468283ad00a21fc48d486f6a723097c12981d527214e561e38f3ca727072c6825391844e088c27681a8a71f0124415538d82aa03ea9c5c225044619ac09b82f28e573d9c0ff872b04293cfe3c8878f0dca1bbc79f5389a26600049a050f98fce18226a2c1ff1a89084e87c82129a8b07f46a25387874e1fcc377878f165d4aa60fe92a8a37707f48dd53859e9e40429c1c05f067201244d95381881e49629bfc78f23e94df602490baa6f704a493e537983d201c293ec46124f93d367a690b2a65700348b842a5807a01ac37584b12655048e04282a502454dde02790baa6eb132c28553738be21722045c42501154b3e967878e92df0dd44b753698a7e0aba4b7c359253237c2045c08b26d10e561ca842312dd4dc60459094a243276c027835709a6139c2a48fad224147b626991eca0eb41d49ab536f8e52152a9b6c03b00d5414682881daa51f13242a285b109e5482629a92090f41499e4838181123d3f8e01d80391d6d1f563e987d50ede1df41a580011fc516ee2dd84f6a4bf0cfc1cd856524be158a912c04324cd149e26e8526998b03fc7704cbf8c0a112247fc8ff020a0444757411d81f603d408e82a88caf195c9124947928e019a201c403010e02aa53bccc5197e146c5e141dfa51e36ec07f8da681d7) (ReplayFast.packedGroup 6 0x102c99484890cca3eb499d87f31b924fb46df49db9fbe3e544ed8f44a0eb079483a545d87d62242a2dc45f0c461232a2cc03b28af0eb44a352778a5e2662679c4072621287e07f8d51011e077c8f980fd0072287c3358dc12622101c6798dbc943f37046e393251b7a287c203845b236e371493b8dcaa8ab12e48fa5277875212e44a351f381fe04346e14d5181fe04346e180ff007203f46a880670dd61b9c258877123e6154431a848f07d6101c1a68dbca3e7135c26c8dbd27f636e23a5c6ef0a5a1d2c0068f6c9aa303fc04780fd1a02077c6818dc70cd647cc9888db907d6101c6de84dd1121149e0e585269a9f353c6a88669a52619a41fd86569f0307f47c051f38cd649dc8f9529d9f5a4a72670c6050c060d9266fc45d08be42fc2b04ca799be33843568ca6a8a7025c119505ba63e3eb4201905b09194dae9b580aaa1c34384a05413982724852a28c46923fd513ea2481e9285551360f293aca1e70dcc879544b8c9a196451b54498caa199c51b508788a218e484351618bda091a4fdc08108a60fcc81e876d0ee63d4c37f8f7522c11ea631189fa887315942b1863509a61ea205ec0bd08711c7e18088d5029a1c7c3ac544785f227da88fc45b127911fe3d38785223e11faa21c4512695510623380f493d70fac4f5543f8a5a44128fec4b523f950ee35e8694a873186415041cf8372073aa1bc3bd07454f461de846307454e5e1f191fea6570e0436d5175807a45d295bc1fd256d4c9e1d9921e8a0f016c2838368a41307fc904532586ee3aa2989d32500cd45d65019174a21b11448098639096e44343e552ab84021f143e784b10ade1e1c39e87951002085c35491f4a467134c99351bd8a5e3cb21e9c4bb07a546ee7b3806694a70f142ca8a52a33311cc350919885b7024406782db23b50fe6162809707f1468614190e58b9a48ca834c27d19753f3e5e288c30fd13e2e14888ae9ed70c447a54d4588ee3f3c89b4d05854e012c52645ab892a48fc2d58f8a98b31764160823098af4ec446188e098ab1194254480785fa1aa406786810ffe1c023d2c2e912f11e7605c80d28b571e9440342a78bce41a2145c0f1054d09262f3828b0491031e06391a085af02e41ee80950f3e107a0ddc2d721c906360dd818c87f3175c11987450dbe1e743fe83f90b5619125fbc00500d52efe1f593d0973b14d41d8878c92a314b41dc878c89e7114425a91e68743097c12981d512a1089e03685c704be089c13082290a1a01741d0858c80db33d42798c5504be0974036820d177e16dc1298d2d1a4e08042cd88af07b22fda279d39700da13cc67a8d2d1a0a33bc2a5c52d0a961f143e786ef0dda3db4000806689e701b42a3939704be097410685c70b6e13cca1c804709a613c46a292ab2706078c0288cf51a5a341c1dc90f71ed61f1439a93130aa113cea1f806d0a8e16dc2e384f3272635145ce4c5580da16f25fbcc5717ee2fc462c855b0a2631525fbc5150a322fdc2ad8c5e98af315c5fa8c610ab6147c62e461b84020ee490e456f875614b43e287870ade1f3c39e86ef040220047b68077042e48b417e932b093a015430d91aca2ff0c8c10b4bbf9a2a01b48d485470b3d01b6a21806d287524ae7af892b0fe101b6a23944104a6097c0ea806d008e50e44a884d32706014468a8f5f19ea1f140fe943680db094c12f81d50b8e16dc9c984f3177e01b49c1825f04c20df402e406d84a6097c0ea93930b6e171c2798bbf06de017c1c1917f06762e4c03689b300a233d48dd8d14977f3e248bf8bbf237a3452a23c07b28813d3e7a791bea88b18e47d25441a876094c12f81d51a0a33bc67a8f5f0f8a1f3c3778f7b0dda22dc03352b3a5661baa952c1fd1ebe4a9410a4d0589a6136426b94411a09510e2a3943aa8834b240278d08a87f1364682543d8a322982a1dd1a91a2a165c6935439808e4b22a1bc6ef237d50d62278a1ea86707f46a1538583fa4e143f944a7894e0c7406286970b8210baa18c305016e207aa17c58d0d292d1e5a38aff0a4a2cc2448c03d1121154e19e833909161062264c553099150b63198a36a41b0ce42b284f8a3730c4434b4c278c563dc23aace3b1cae040c718471b8176125c0a6871d0e361e8c3aa841d0b560a82611d29923712f3679184d91dfd2f261e08382961f2c3c5e48c27186d2f2623c847718452bde5e68bc908ee11cc57b4bcd979a2f6423a8b0297932f2457c4c2788ea309a1d0c3a1241950ae1cd8566a333185424d830923310a8618082a0a853126c184923c99fb33f425f4b3f90fa083c01a486d90da21bc01a4b35a8522cd459f5429a8522bec2898afca853146c2908b3ca42f0e4490b48278ffe209aa13c521178d2cde2868b36a84b05e42e4542380163ff2a10c4b50ff1507e6f1810f02123ab25e4cbc908f22f62662c2bd19894eae6f68de70972378a971c05b07864b8a662c6ab1bd9069e0bb81a691ff0e6424441c5838a4eac47f810d19894eae0e293aaa6730ee4296933881ab127c06a4e359c6a3c2c6f44e358c7a18ec7914b3b867213c253bcb3b14ee14642928be496832d1c5a08afe9c572c9428c8b2899d30ce45f0c55909e12f0619d850c967729dc674851d17d12c4e5898a7c838b2cec0e28e2b021238d20e2c10103892cee08588fe966f2f0459b85150a46147c5f34b37966e)) (q (ReplayFast.packedGroup 6 0x2a7c0c681d285b717949d94235886e10f455d8ab90176125c04b867283830c4435f816f022e0b8416f82cb20a2070434b831b0d2a12442bc8235157e146455b87070e0508d61588283046a1c1c71582db016e2dcc28c8b6c85b70a0c1178c7518da1734355847719fa182211ac2db046a174c10e85f7012208cc39f830517622d3c5cc8511836a50c2182c5d3012208cc39f821d0bee146c5b98c4b036250c20e0c11705960c4435f9051038209dc1418aae85b72e8c28d8c70846b0c1459441c1822e0ac416582df05c2184c11a83110d7e41440e082db18da2c9c5b8851115791c1e0e981e513ad0b6e15882db163e2cb435591db0fce22e4925817f03a50b6e3098707155e2b0c2e986ab08ee19143fd826f93e6476a11ac99b104626bc3598866838318a431585bf0bee045c17082df05960ac418886bf20a209bc16d8c9118da2c9c5b88abd046a08742e98091035e07041198c470ed350c439f42db8c5218ac30985bf05620b6c3838abf104a2b0c2bc8cc1046a1aac23b94370382168455592650ed11c1e3598b7718ea144605b822f8ba608ba16dc6290c5616fc2fb8b1f165a2a4c5948ae7043a1aac11a91db035e070454e87e484df184c303811705c20b7c16582b106221afc82882db0a220c1413787038a362a7a137c0b704de31d4359c6ab08ee4682288c1170596146c5d643058a362bca16dc78b169d09be16d86ab0a362eda0f9c0b70e3d045e18886bf106641440f98331022e18ac31486210b6205b40b78259039209bc18283d70b450c161d18031003e02a42a9844d07b2168a137c6210c5218ac2d885c10afe1a3c1d18ac50062007c21780a90aa6112211ac5791982144419d83c10745045e18886bf20a220cc0b6816f02ce2374198826f03920c7c34b831b0d2a12448a38579022e08d455184d30ab61c1c54583050e06335c6418b4315ba2e1467684770d661764071809127691c0e3818a9b057a0aec5914a9b9bda37a431c86ab1dc22dec0718b388e072d145c38c630e062b7a359c2b905762d12182cbd3174a2f9c55a8a9a822f0c4435f9051106605bc0b388dd06360cc413781c9022e1acc2ad89d7060a2eac28c8bb4860b17ec0d9878b0a3631cc5608c4f043a02dc1829230953b50c458b478b8a362dd2359c6b3176a144c5d746b38a36145c64a411786221afc828883302da05bc0b3831b0d2e1244198826f039219e418f81170d661e2c34b86950aba2a2c2ad8597153a15e49a78517166a146c673847719a52a76842807c8f171afc39cd21b03e11ace180821f0bf61ce4359851316022e8455381b5016e3d74a0d473995e22a745d48ad9172d1ace55a8ded04321ce4550878b16022f5c55386b301c611dc80b4aa195362be45508b9b15b306d41224ab585720aec581870715f52a6e6f686ab04321cdc47d85511bd215742ad8be2822f045c5718b57169a2d4415c8ded0d56144c5ac870716a5045e28b8ab50a362df454d8b8315da02442ad870705722e2423b924f0e8a1c5c08b806303e12ad65b48b6516ce2b943838cc516d52a8e34a85790d2e451c248831b046a2a8c5c28b550a422e02551cab515fa2e945518bdd0122506c05b84fa956b2ad46208ce315b231743818b3c98830c0410f852118c22d0c56e81b10572038ca0d80b71a9a3d7255acc4119062c8c55a87038362091211ad10318e22afc64b8b291762324405b85d301220b6c06786ab0e06326445c86210e0e08d40c08c92a20723745b95051850a0b6419850178122176416293b49f2b16240e0858e9e8b13b42b14f15899a143419f80349a0704949b24a6786464b5a002c1fd14ce14bc0028001202d30ee1de83bb1e292d7602190ea904f209c3d945ab817216aa4edd03b1d25239621791d7095d1f7e22388e5089505ce30292ee8197032c5ae8dbd272a370461d8dc70b2e372499d8d8c81972d746de80fd143e368c9ca8dc10fbe370c7a28dcb0196440c6e340cb96ba36f407e8a1f1b464e546e087df1b8604446dd8f95019636e40b9855f03a613748d941739b72074c4ed40cb83ca08ec02586551a0634040b9856323fe021c0654173807a14ac29d85571b9251340ff817320a13e569ca8dc101fa287c6d187df1b8604446dd8f950476079417a82f30aca0c9c9b44f95a72a370407e8a1f1b461f7c6dc8dc303a6072c5f5847717a93d165ae8dbd01fa287c6d193951b821f7c6e181111b7630ec6e3866118ee36e40e984dd039622441f58af698ef198411d81e5240130ee07e8a1f1b464e546e087df1b862d746de84d7007a019c44886eb08f24b325aeca1f1b464e540268dc093b7072c5ca492583ca15a23efcd031a021f7c6de841527c24f0c63b8dbf1b8a371c19b83af0a5e44723efc7df13b636e42059329124a18d45ae8dc709be4c8c2a84b5d9b8a166c2cb855d0ab2372c6e4874109ba19ec61d47df93b636e46818d0100c61f7c6e38c771b7a102c7e18b5d06de41ea63bcfdf082a3e54274922f1f861174a0147df8fbe01346de47df93b636e4031840b0fbe3f0c1b78b5c93b7340c680806313b636f47a28dc718ee102c7e18b5d1a930dbc7544c779e8a371c9b38d011a06276c6de840b245e4ca44928fc311fe12246e2945b089e35246e4859918ee19ba6a4c3350a5a0ed46a44f459a02340c4ed8dbd007a363403386e30dde) (ReplayFast.packedGroup 6 0xb8c2d040f782960304071811306221afc828811705620b2c16f82e102ce063407b816f041e11d423b8251029a08bc30981c1016e02ec565843315a108be34b86950aee15fc255807d086621c4a1b414d8d7e059c08b82df059603dc089814b0182038c107825108ee0c04188816f05c20ac48288305045e2b8464380b704ea02440e0814d0b4e490c38e422f8226052c0b3811705be0b2c07b80c101c6083c23b832b06221afc0b782e105624144117824515be038c107847708ea2b2c180871b15a210c428c8ac6848b0c4435f9051022e0ac416582df05c203040b3818d0af2330434a8629286e47da117c0e3041e094423b8301050602dc122871b045e31ec2528c4484a312dc1288eb31aa23912252c60100da06bc0da826d190a10a46604305930a212c2c38a8704ea08ba128c4b7096a3bd2107ceaf143e39020e0c0e30e3d052e18886bf20a2045c15882cb05be0b840608167031a05bc18f81c1041e16c434b8305029620344b5414b8b02172c17185770af2087c13a807d0b2e50dc1288853029621fa182c86312d5083e18886bf20a2045c15882cb05be0b840608167031a070417185810af2083c4b581670182087c18886bf02de045c17082df0562414418f880d10c60944429887f03de09d4182817f046a4272171c05f12d5083e2bc86bf0ab625ac7c5820f10fe144c44341c186221afc828811705620b2c16f82e10182059c0c6816f25c21a5431482e3101a0702171c3110d7e1a5431492e120a2045c15882cb05be0b840608167031a0b8c43181c085c71afc1889051022e0b7c15882cb05c203040b3818d25c21a5431489bb05c6217c0e043058bb2174c9d98b4885c70c4435f86950c524b842489051022e0ac416582df05c203040b3818d0382214c05b83050e020b8a182c2ff0e3207f40a742e3816e09de13a80d2838350dc2d14113822e0b7c089887705c20c4435f905105620b2c0608167031a070497086950c520c120e0c87712d5052e11a873f138608c2089c11702ce0c4435f816f05c20ac482881c1011e044c54c8b6516fe13ec0f9411386221afc0b79051022e0b7c0e080ad07d6023c06082e105620c04071827715ae31fc52780b705c61c5438e87570226052c0a682a1076e114430f910e85c709d442780ce84ef030407183110d7e05bc828811705be0704056808f056250e43ab874305c62acc927827705b62b52171c7430182186418886bf20a2045c16f808f05620b2c1708167031a02dc38f849125c207cc4b8896a83e709d492741c183e603040e080e306221afc828811705620b2c16f82e102ce06340b78ad70c3220dc35f831112d632dc970862909220e8c38f84a501762b320f9c0c10382038c18886bf20a2045c15882cb05be0b840b3818d01ee02dc0f982e325c21a5424886130e3d0b8e2c085770afe0e8c4a481fd1cf107ce35f831120a2045c15882df05c203040b382cb038202dc071818d012231fc4b886190e3e12444b592e083830c4435f9051022e0ac4170816702de2a645b28b7f04ea024427d924e831b03dc18886bf02de0c7c018801f0152122c0c692e10d2a16c43098553038220e4458887914a2281404980e315de3aba0e0c4910916007c01880a9066603dc17181c103ee07cc23a85111182204c44f85d9012609d49278ed71d5e1d1436f80e5042e1ee43fe8735097a45c4324451188ea283c071882101263aba0f9c8ab1062038c0f941c18916007c01880a901ee14440e088aa85c7203c5248865111a21cc13a8bc5012a230c927418d8916007c01880a901ee087c2bc8581031a0b8c2888881101e292443288610bf606d418080b704ea1d3c5e2451188ea14442fbc09701262082288ceaf1cfa038c0fe889a85c7063400f803101520b8c4608855102622ac30c85530d66179445e42e3803e00c405481c1110221cc2a985e50bde2224289887c8383122c00f80310152038c0e082e3109a210c40e42e38122261c4b686190aa61acc2f2898283833abc73c847703fa25720c6c21f10722904458897310f229444a580b70bf606d4180827501223d7492740c182ce045c17082df05960ac418886bf20a20704060818d18e626b45ba8b2b193626ac10e82750122493c39f82e30c5618a44dd8c4f046a325c2bc8cc1060b50dc2d081e900f90b8e18d8695189e15e464b82358bf614420c6c0c106221afc08b82e105be0b2c1589051031a0c142e585b10bca178c34b831b092217dc05b8235163e31d46368c6f18d211dc049867318d610dc28a8c66846b02dc08b82cb05620b8c08b82df05961afc11a42e384ea08742fd8c8d18921fa40da8768846b0ac428b851505c61c1c11a45f78bca172c5b18ae716de09d404887e909f71d147e080cc860b1afc7c5423584ea2c9411a8c8885c709d45798baf046b024427d82e2831b1afc1888f8b0b9616c42f286950af231c45b98c8f04ea3f3a060c1c106221afc0b7811705962b040608abf0af250ec2d88f8a81831afc08b82cb062205bc0e08ac1157a41445578a9705be2a4c1708ac30bb211dc11a8ab7018212448dc85b111da147454f40c1822e0b2c18886bf02de41445578a9703822b0416f8a9305c22b0c2ec8291157a11dc11a860105b62adc5618a93157a11dc4118825155e01b424780ad1572025c7698447228e10a4060826d0a3a))) (q (q (ReplayFast.packedGroup 6 0x18948ff43a584e6083401b84ed0ab20e948468e08874b134c6f98d991bfe385c1b9902284e7012c27682731b5209cc025855f0ab20e9484688d918350e960258dac86d70f142c4427384e6157c2ac8c1a84e700642ab801f009617a4276820d074a10641f083a307be082c0d0819b008e005c2ac84d304e60a5c03e427394ee0dac329844118463d5406986830a3a33ac6408ca919a22b6c13986a9092a02e48a5468397da2f945e7835b092a30ec212c7051b050e960cd855f0ab2109414b83a51835194e66a851d17a91096023801709da156431a84d30ca60fcc7f487731eea32ac1f98c2323c235fc705810d12b50d9e00b801b084a0fa41c983668ceb12dc8f3465389da37c22c8c603003e006427285570b220e8c311846323fd107623291fe841b156420e819b041a29dc14b86030ca613942b7829f13a6414a14bc3db07760efc902420d883a194c32f819b008e007c01b80190036139427685570abe17a42ac84d30bfe0a4c1298257052e414c7d691ff053e111c1d19095084a143410683a5972a147461e420d8cd6197c3298f8b0526095c12a83a5077e19d41068bf08ceb2f0c1088c0c8ce707f474b43a5874a03f46118caf02be445c15486731bc619d48d18e3f1cce2fe471346759d223c745fc8ee48ce748ec6fd84b91be9187e2ff84448ba717fc53b456f8a8e169a20ec01b0cd61074230811f2199120e1ea807c883b006c2af841d0c3e19ac2e98f9f04ce15bc241461f8ca613942f485ff087a47fc7d6843707d1174e33586531dee157c20e865f09060cc412d856f82da414a241c66b0abe155c2ac84ed0032007c02381a10cbe00dc2418ded187e30443588c3289072c1c24185850ade38946c48dcb0b4307fc99a456f8646304220ec65f0cd60894129825d24fa0cc46838d311a020c8c602420b8342007c00c84ed0aae157c269856f083a09742d085870cbe11842c2820a8b43089402580470b42198432f86b9028216045838d568b430974310801f00321a5c105938f0b0f34242c0c04b008e33bc67d87051a3510762b7836f0c4218040d0804b0336011c00f80370032139427685570abe17a42ac84d323fe160420e85850726113c288846907c2161c7a5891304c6168428745bd808e13b46bd45a9808e36022d0c04706fe01f22c3c6610cbe1ae40a08f43160e379c6ef8439838a468c7298e391c5e10e438583f3092e30822c2c3a3158a0efc1c1441d8c4218040258047003616843a091230d3640cc330865f266e10740a081c5168116063008c2727a22f241d1456f833613942ac856f0b0e1ae435a85810b0a40d22c0c5870a8e45cc2d3856f0c4218040cd84e50aae17a42ac85808b0f15bc3108601033613942ab85e90ab21a5c12e85818b0247fa2b7c62109ca155c2f485470b0e0f143488689282215bc2d3d1a91a29161e2ab819b09ca17a42ac858714ee168635a829304aa082a2c3c601003e00642de8591184e0e8a2c0c6210b0230a43a0869b0b0b107453b45818096011c00f80190afe1604330865f0d6a29dc2c283a308d205040e28b468b0318842b7826304aa14341498a768aff006400b83c306ce0f8c841456fa25e007c00c86010d2a309c89545118c0a18949cb450ba1c20d5227dcf97206206a2252c0af26d6293220ec2630d16142a1ebc3b708a2401a182d2591f120fac26987ab09010c0630d820100023dfa171c6210bc21ad4337424f892a1ffc7d1923d049e466a143c485203d090e04a81f2845f078c83941d78ade4b620e7c6270ce906de2f184f0822f1734355860881e309d404885d9058a075a069c6c31f15029e07882ae813b332465082e318f202741448c1f036e0ac486b8cbd014e332c1618b33013e090ca1340a785120ac486b8cbd04a2509a04ecc1f036e029c5e38ca1159233241718c79013a1fb47e0822f18b6331c06980b716f2073c64582b7022e332a0e7c683048a332c1618b3281a709f406941178aba0ac41178c5b0d06322c15a8b3300de07d40cf8116836f32d46508cc905c631e404e87ef12c61ac413e832505f20bdc62d8c8b183e0b3c34186cd1bd9029e1718c79014e064c60f40a785c631e41438cb51942332404e87ef12c61ac413e80a705623ecc2f9844c814f0c9417c81cf18b502766508cb50d6209f450089ff17f632b430485cf197a0c045e3827f050e066404e80a7036e0742180c27d0c12173c65e851b198e330c7c1821118b50b8e6648cb519421ac48ed8cc9194232d41808ac905c61ac413e87ef12c632ec0b18b7886030b8c358827d23b61fb43f78fc112c63d2406942e38d620ac415f82c10566307c5998ccb1916189c8ed87e71172331c037855d03ea05fc0b48ac9276232b42428f98851702e462b41bb81e20c540dd425185ce30e2122c2d3051508be1088c1f19420b6414290d7022f148465e40bb8176125c358906904fa1d944f987a3022d083e2f193b2831b101c247414d82da059c5744117883a16a430441138e2e1d62060c1130622045c06086bf1ed618ac34a857906360e7403e81e92795044e35f80c11ed6128c0b783d90896111c07bc5e51f1503064dd86bf022e0c4482882b105960b7c17080c102ce06340a6814b022605bc03e83d7041e122c0e080f7113a22fc44c8811012211dc43d420fa7fa32da0e0c029003202a20a6c1e900f6) (ReplayFast.packedGroup 6 0x28245328399067228f424381cb08e63bfa3acc033003e23ac28a851311b623e421e86370352233c46f88fd07320ce400f80310886121c47384a5102e11cc04a8ec48e2b16a448f8517119116a62ad84fd0e2a1acc2d44757812a3ada3a2c51b0a3a27e2390c47310f11c7e5448a8d0d42292a38ec13326f116f62de89108e370ce419d83828e2f27e44fe869f14011c5690185590ab61c1c1ea470b86720cec6ad85011ad11c1e498892d0d56246a2c8c59111f91c0e19c833b1e12140478646b3867e0ce4019801f229e1a6e2f184f68d07144c4fc467d86760cfc28483391ab635a42808a6c8ceb146c47a4655867e0ce419e926d09ee41ba329c39b052622bc312c5e30ac116de12985b7115d161e2c38a748b7b24b428c89228b5324b4491851b1191164646b86ad11f1161e53886ad1399161653a851d11f916065408a7d0d5a27422bfca4715021aac53e456f92e61aa44c5455787660012073c29d01cd14461ec89b889e71d2446b44838be6092a23fd0a9137911ee48782b3120d0fa6301826704d618044e743d586760f541f4935107aa0ce419d847b0706120c23f81d31bba072c46d448387aa16944fa447f83ce24420c1c00f030511ee1ea807c83bb0774390443987e633921eac3d507d20cec21c86f11c0e1fcc6d044398dca47021f4c3391bf50f5603d8d88879b040402089fa874b17a4278419d831e067401a436b8406465a14bc6850da109ce72f93851c910836085936c8417101c8e841a182aa451a0cdc0dd081604c482d414d834205b414b81a10d860534330820d0096066c02385590416180c69e8d331a6e043c5a0420b852e068436184d30ab2155c276820d04e605342bf8019003e0f341ea83a30cc2082c025819b008e139423f81c506d5068626985590abe155c276820d04e60dbc0a6857f0032007c1e683d50746144422782970c9a19840d0804b008e00dc9a191ff074a11fc1f081411f3e2c1c21c8e4e879b09cc023801f0032155c1e6848307450f361f4827309da0e0c269820d029a15fc14b864d002e0e4c288836d0c0647fc1f083cc87d3164413984ed09a615642af8557041a0dbc0a6857f052e1934330820b0342012c023803700361b449a1843d086e47fc1f4844f08fe07140a08f9f08f62c1c21cc4391bcd11ee72a8e591cae12d458843cd8d860f2e0b7844886d71a0c5a0414d8d360a5c330820d009613b46d4867d052e19842768ddf1a163424139804700fa120c1d28df50032155c00f83a3052e1934330820d0416068402580470abe47fc23483e31f3e05040a68b06852f134c2ab827306de08341b5858107960a5c025801f00320f548d183a3079a04340838cff08fe368a1e6c20d0096347c6d7847f23e50dae14b827309da0f54685820d003e0064276855709a60e8c1b5858708fd0dae14b80190aae007c1d1844f06d60f2c1e6820d009600dc27686350d2a37cc33a8df4879b0834025819b003e006427685570ab20ef41d18467079a1a5423d8d09074911ee30185ff2606057c5a043cd8032155c00f83bd0746119c139836f041a012c269858123460e946a88cfe87970a5c106804b008e007c00c84ed0aae134c2bf83cb077a0e941d193031a7a34cc69d846702861c2c69a43cb8b7a08342d4804b008e35cc1b5827306de011c01b863507e6360c22884b723d50dae14b827306de0834105804b008e13b42ab855906d634fc72e8d411c6e39bc19a903d0eda0e9473a84511c524d2c846853509e639da1d2c01f0032155c1d2436b84e60dbc01b84ed09a641e46fd4297841a012c023803709da18d42c8829706d63c7c79283cd1cb90dae2c884ed008e083402580370c6a0f2c78e8e551e3612dc1b543cb8b2213b4139836f0ade08341e587910d660f4c79043cb8c6a15642af84ed008e012c0d0820d04e60dbc1e5820b0f4e37d425c8cdb08f637ca23fc62528a111ee139820d0096007c00c84ed0aae18d4519867b0d2a043408886531d923af42c2865528a10f2e7188e591cae0ea422884b9079631f452287910f4e11fc04b847a852f1644139836f041a012c02380370c6a134c1a587710f261a6c14b87031cce39947198451096e0fcc8f5470387a639ac359c3a922cd0a5e73a8e691c6e0a5c737459189da09cc2b78383002e0f04213859106d91a6e139836f09a600dc83c4695a3e61a52341c37f0d051a563da8ec48d0713cc28446539ac204346a5457f808e160469c436b9e363b0c1b58f1c89e70efc212cf950a1e16221e6cf27079a3b2a1d2d3d1077a188c8ff436b88a204348f3429787e6114425a91ea84e709cc276854723520e942bf919506d60a5c0258047006e18d426984f306961dc43c983cb084a36c22e9c6030ba515fe00c85570ab22b148c4857e86d7082c2ab85590b220daa1d2c29704e60f1c0258047006e005c2768635074a308c1bb91e109e735ec6d48df5079b043427943a584e60a5c0258047006e13b426983a521f644946bd8da9209e1e421d2cd871bf21c146da429784e6083401b84ed09a60a5c6f990fb1c2d0a5e2a3827323520834105803709da155c2af855909a60e9430185910afe46546f9829706950e962c483c3232a306a14bcd991bfe0f347094273841a082c2ab855904e60e9414b8589077e382214bc273041a156414b8e088aff00642ab857f158a)) (q (ReplayFast.packedGroup 6 0x3c4a3abc1c909f20f5435783391bee18e45e68a3c847b0f540e48339047a1d5c27c8df70c723bfc26c891e847b0ce41ea81c91c6a00cc00f884b047a4b42425c033003e1d5c90188528eaf0f54252c6ad12590576421815d094a072433b82eb07aa24b4358891a894b057440883d4846301bc0f7415d908608c4425885d02ba0b94526415d90ba261c0ae88ed039213e45328339003e00c42f28a1910be21343ab84a5012a1364763485f867e0cec221874913fa177628a8a7482bb261c0e484f914ca177419c88fd03023bfc42f83d507320ce41c88a51087612dc780815d0955217e19c833d109a1d5c21985e5083228d404780b922a11d5e4268339003e00c450c84a50ead13e619f833909f121760e4833f067206dc019801f0c6e06a419f833b15021d2453a81c913ae1eaa429c6370355212e118893089f3178c27c42319086072433b85e10cda189c175884b10b2214c48f82e905d6241c17482eb0066007c2f0885903560ac419c82710bba2174494890b1fb223249338eff046214bc39f854d108e1f2c89e8f7522d9217619c8df690b30cfc59d48538bc207243368621108619dc1758934909717840e4866d0cee0bac31083d50d5224d2421c14b03920f5443588431096222443c86af0d52223444785e10c4219b2425c14b10d6212c1ea4843829621ac1ea88431112212e35888789087052c435883303920f5419f833d0bfe21e43548885111e20de036865705c520ce1cc848a904b1a9453e47b5873217942a9475587aa007c01880a9016211042bf4739861a4d52383c88d11121aac43c4579867e0cec2bc414b867e0cec0a587070f6a14340e4873914da3e3c3df867514ba178c7c547078296072419f833b0e0e24a44eb87b50a1a2324488851d12451c1e0a58f8e85c316a44aa42dd91fa27f42918a64859b2c4c52e423d867e0ce4019801f09ea13c411e81a2829707241ea83990672007c018833b02da059c0b780f5059a0b6417080a90916052c34a807b0b4a0e0c61189f482970e644428879111a052c350888e859b0b7442e801f00e200c41cc80f506720b3434ac6950ea90b7600f83d5006202a416e86370e0d0b36018839901ea0cfc19c848b059a225c48580e31a9d1c7e38f882514aa1a7c52848258d4a1aac54848238bd610622bec33f067615f47a0481d8c1a2a443548a5090270744408ca890d62294238bc39b067e0ce42b2856103ca1a6a339ca8d0d462a222d4c1ff0ce5083e35589c483a31ab43578a4a8393074410785a90aba0724496471593e21d2446d41c983a216a42ac855d00da07241cd833f0066007c016839106761c5429087170c0218847c2944912f206ac40885798af21422408c1d311dd1c5e03683d50e2e1a9c35284f314820cfc19d86030a1a51243dac2571f191c5e19f833b14f21d2448044f3867e0cec27989cc8e2b156403683d5067e0cec52c86030a1214342bc944904ae098c53483310d4e27222d4c20f03a207241ea833f067616a438a85090af21c5c3da852114ca1a7c53447b58e3e0f523c9c5230a4a298238bc1d1041e156c496833b067e07240e8820f0b521c5428485970af20f54292871b0e2d1c5638a83d48b53083c0e881c907aa16a438aca7114ea1aac52045a9867e0cec2d485088cfb0cfc19d8a590e9223aa2d4c33f06761d242bc88f911fa1a7c480420f83a201b41ea839b07320cfc19c8033003e00c419d85ff0c6e083c28487490a1a45342bc86dd0b2e06a412b8263052622bc2b385e50b5219541989311289e0b2c16f80f901621e4c33e88cf11be1c5442c467d86760ce4291867d070627f23c9c01f006202c419c8a0912ee21f438ac695012e38c233ec5230e360ce44b489e110de060423c8efe8cab27644ee86a1138916a61ea85a90caa08444ae465587aa183635786a314a916a647e86a31201083e0e881c9041e1574491420f83920f5453a820f14f21a84520420f839229d40e8839b0b52273410780c10acd16a61ea86af148107461ea867d03920cfc19d8a6d0a1a097c12b82630ca616a44e88331289215fa0e4c1c90c1a19543c981c90c1a195433a84fd14ba29f44e8828d0e2a0f541cd83390722159454081970d3e49ac0e88a8504c606e4a17467d87360e448c3867c8e2b157c49446758cea29f232ac65305222742306c1c907aa1ed42ff86370b6e194c38a860d0caa1efc52e855f101b2a043f4c6af148d1efe28b88f48f6b07242d447938a2629f22d4c5a914f91c5614a86528b530f543588a468a2318043108a36839316a438a81c92856248434184e187b21c6a0e4c5a907aa15743c985a90a22072438d8682839307242ae85a907aa13843c5ca650d5e28f2270c71511da172c0e485110f16064c2ae817f0b52151c28a84c509c21efc36f871b0f5625a43b4c27118b1072627e87150f16079428885a30ed2064c0bf85a913aa272428a84c503911da67d08833242d07262a3839b072223b42e585e509c21efc36f876903923e842c9476992ca26e44de93b1088620a2288c78b03ca1c542d483d50b2e1c0c19185111f1e1da23d5ca650a2a27f2288c36f1f1e14423c9c513147a1aac532478b83a61c52341c683287a27b2341c5150d051da64e4851513711d664f0851514111c562d48033003e1c542ae87590a2e146c28e8a6113da18dc21e81a90a2e) (q (ReplayFast.packedGroup 6 0x290232ac2f907aa1abc09e833f0676480c31b88ed0e9228f44b985e5148208741388a050bf606d41a189e9088620e489c80b71eb917de90186b28bbb156c0db458786720cec61144a5923e0d0c48a4479929e0d0c4a24231916a0d0c455420f867e0cec38a41c9868628f20aec339067a17cc20c414b8bee25b40488830812f284404b897e827b0f540a5815d027a065640e8654827b11e4107815d032a17fc09e80fd029607241ea8399067e0ce4019801f067a00c42f08231094a28dc32b862701f2161c03885c31fb206dc8e945c38bba2742252c06d0bba12922c3c587143e393c0808e3a8b0f3af475581051c6108c619c813d01fa06542f084790296083c19e84190b0e058c2e18231137a2a5423a8ec48b870ce441c8973012236a22c3c339067a06542f08479083207243368627073604f407e83910cee29ac1078587133a25cc50288b1012e038c755458786720cf40ca85e108f210640e4866d0c4e0e6c09e80fd072219dc535820f029608c44c78965137a283c451423188f2083c1ea86a9046111e61078195027a03f400f8031054505760ca8637032a04f407e801f00620574151d251016105760a58587054625944ec8195027a03f40e483d5067e0ce419e88331c6a0bbc7db85e5137a11e40ae4587832a17842b7c5b70a210a8e0ca813d01fa07241cc8339003e00c410782a308821234058856f027a03f400f820f00620654151844101620e642468339130e286404b8ec50b0311d452842a3841e04f407e81c90672007c01880a90b0221344c382a301223b1a2c0c13d01fa083c00f8031015220cc0e483390adf37dc1ea8639027a0b0c19c8ec50b0e3c2a151c13d01fa083c00f80310152052c19c884d130e024415f8ebd05de0a6c2c0420f8c6e06520e8c249242a0a9a0cac3d5041e204c107813d03a206541ea41d1841e15bc2e181d10546088c2f685108b8708f4107c14b07aa2754107814b13aa15bc25285110bd22724290851309e5074609e80fd003e00c40e885c28adf0f540a5856f1ef9083e10789d883a3052c1ea82230bda144433981d08d2b14bc88d4673844617b4288856e8b8702c4205813d01fa007c01880b10bd6052c0e483d50cda18842b781d183a22712252c06d13a10a8e1ea833f06720cf435886a7046217ac20c856f148e1804310806d053d08c609e81c9094a19dc15182310b0f04f407e81c9073200c42c380f90b2340bc454458781fa0ce434a92150b0e3c8c0818ee68b0f0ce419d85871e263bfc9c28e928b0f0ce40818dbc8547072433b813d01fa0ce419d8ec11d8e0a8c34a92151d6e4e1473d42a3839219dc09e80fd073200c407c82a305aa40bc89789348b030ce419d8ec121de39ea252c13d01fa23fa118ca1d012e262a0cac0fd07320ce400f80310ade292c30086210b8601b451b85eb0bda12240588a15130611d40aec0971d8904f60e4833907aa08c409e833f09e217a43cd413d832a04f4019801f0356057442181c90732129424282eb227e07c2252c231106d08f640983d4832b08c40ca8843029607241ea88530b0208f42c884a50d5a19cc2bc85870c1a145c530460d867e0ce485244a587aa08c40e488431022065211ec1c907aa08c4421819510a604f40c984a5126108c609e81c90066007c1189349036f0cfc19c81b684630f541188195038e183409e87e910b908c60ae83991fb2212a09ec15d108608f41188a4d027a0922118c23d032a210c0e483d504621ab4408c81110a70f5417485ed126e15ba27cc2e5125908c60e48843046224b211ec4f9047a20de1ea879b9026065211ec4f9032a0f5411e878b948e170e3588a7c847b0f540ca84f9108605742b78601047a072419f833d00da195c2e186b1125a04d40fa45c39496170c29088e68b870cfc19d87490a2629022b7c56f14aa1a9c525456f8d621aa454644f9832a07241ea84f90bc215bc2e182e311da239c35489008c1b248447a45dd950a1aa452345c38bfe057419f833d0b6e195a2b7c4f90bc2210c0ae823d09a606540e483d5067215bc2e18d550cde0bac933456f8bc217fc19f8339067a195c51b82e30c4e15bc0c08ef90566267435489b489f308f426984f90c1a0b7430689fd067e0cec3a485dc8c1b05741cc843d090d13e611e819502ba0f541cc84f90fd2183424385170a4615e421e89f089f306541ea86af02ba239c1cc884a847b06540ae81c907aa08f43cd84f90f151e6e19c84f514ca1ab4530423d867e0ce411e93170eaf28f43588a60847b0cfc19e85ff09f228f43548a5d106e29a20e8c6a513b906560a5890f03a2057442181c9032a04fc0f7419583a2210c0e4819483a3210c01981d1003e1d5c968814b02ba0e643cd81ab05d608f44ea884b91da1794243479b85ca243a3abc14b03a22724487875713aa08f40c9852111ad08f64e4833f0066007c19d81a90e9208f23abc75703a205741cc8033003e121c2f2879b11da06a23abc1d1029627144e8814b139200cc00f875713aa24849a4475782960f5435289dd0af208f628989cc83a305740e4833f06720e940e4833907320cfc7c9848682bb210c0ae814b03a227640e4867705d6243a0e8c3d503920ce46fb86391be50576421833907aa07240ae8e35047a07443ab81e3109637dc31c89db1cad07460e883d490970ce419d8f170c72) (ReplayFast.packedGroup 6 0xad44b4848510d9091635483d50066007c01380310d8227f412682b105860b0415b891110da25a44c982a7014a27848cc8245114d093635483d50d8227f4126880912c6200c3d886151e8e278489b827b088220b2126d23f072a124424a88a70cda2792107c20f049a05bc4fa806d0a2217ac2f0844c849b083c4f48a0113ea1b141ea86a501a627e2107c9fd0596083c35e89f90b9a1a74126816f105a0a0c3f28847073200cc00f80270062059c0b688a710da03d418d8f43132509364fe832d0595083e4fe82cb041e236c140824d13e10a0614689fd05960c2450089e913ca12544fe861505961a744fc86c9050215f408b89410fca0c1c9a9428d93fa280430a82cb0d3a27a414689f1061227e436482810afa045c4a087e5060e1ffc3408395092219b445343098d8e2032146c9fd059609363a286c713e9083e4fe8a010c2a0b2c34e89e9038e0a344fa806d0d8e083c4fc85cd049a0c243f287ff0c220e544a0864b114d0c26141816f105909364fc85cd05961a744f28495061220144f987a3022e476c141824d0d0625a4416919b04fe028c4f043098c2a0b2c34e8611061247744a088a70ad6426a184c309093e48f2433ca1510c727e41a18a6090c320b41a1883c90bf0cfc674485d844617b42e448538bfe32fa425c4951459210e4e486a914d1121605284848f171e2c4e84837938212544ee479f8f3e2402419c01f006221cc05581c4851f007c018828e904b209452348298bc2144240ec0a10bd61212408c5eb0a21121619c833d090a1062301c33f067a16441668603101a17a47e8480d867e0cec3a785088ff717a45f047e9950a15b4536479f8f3e126c44947bb84d6097ca25479f8922125433688e28f37124424a866d14511d561cd856121ae15922fbc5f711f91d3e1cd801f005a009c1c8803106763e5478a85888e7f0cfc19e822326e51c7e48782c1120d1c562ff86010d95144e53e8a6d0a262972355c33f17811a6e13e8bfa8cdb0cf419d80c5085d0a0e14186088cab0a0c13d89d48ca717642e689828c931a0c33e89f10a3e29c2308c56d228906d60da82cb13b106561658195152117ee24b8a388bef233c16088d68bbf0cfc19c869a8b2319d4536428b88ba0a2a2bfc39d2185093e350824e8a0f177ca2944d5867a4f42253c3371739115601e834a872b1a84a14433187764d3218dc2bd28710c3e1df941081a7178406942df8786141a16ec31125e90b2e31a809081170dfc04542bba6864882151c3b327e50a4601c9330851717041ca42658072268a121c3b508a907ce19f833b0e91072628c88ee82cb499c464409783922812048c0910c6e06d4048809713a205942ee89c9027a11044de8343088626e20b2c96513a217744e4813d105205944de8343137210dc4e084dd051505962ee89c90bca10f447689b90183148c46b4097812206541cc833d07220cec04b826504ba0c44187830b05ba0c9c52a89b5118a12bc2f3842f131628e415d93f4812f02441488331003e00c404b816505be414415182df003e03049bc921a81830b7c04887b500620b2c2ee81f30562065409e8033003e009c18d854703ca129c0608865167e21a443985d90c3211cc1a1864910da1fec22187430486203a060c47709aa030433944d58676110c0a58ecf21923aea253c1950182295218dc5dd05220cfc019801f067607bc0d487490b3a07540dc80c1242d086e04a914883e70e64308416582da05920cbc339067a179420c4165832a02440b2863705e5059601889350b22059204bc92901220a44198839905be414424587550f6a0a4409e8f8b0ca6178c442809714ba2bbc26b8ed482830e6400f8031015e121c0a0409187aa024435581b5138a0f5404886ab0e3e15fc060891a82d7156c078c19709e902460ca81b513aa2a34188809120a224b2048c983036a275404882c5043502460da89d5130603c40b5884903e6024410dc16d111105ae0da816f13a90596188821a81e306d44ea8195151a0c441cc80310e7e211c078884902ca05ac45e80f5111250e410d89ac81e30654546833b01e202dc05c88bd094e28c2078c1b513aa260c0b680f1111106561ea8679032a1c7a16ec39b0732099c185942c832b0f540ca8a810d42291a0cac19505ba110c21e884d086e294431b8a19146a261c24a80b9012a09d43cf87ba85bb17740ca82dd13f906562ee83d50d4228f430a83d50d4217e409e85d5032a110c21e8839086e18dc5028a21063625ca0cac3d50d42065426a80f7140913561ea86a1027a0d0c4f4431b87ba087426e84d5233a4ec20cac679032a0f520dac3d5063e06d433c8194847b28641a18a64836b08f418d81b50bba2a020dac3d5101a0c6c548857914ea17ec31b8987043a09c416e89fd087a28642fb88ed086e110c2d88a35109a2d7c05c895d11c20be40da874e8bef299428b88fc85bb299409e836f068628642f288ed05b90c6e1ea86af047a195440e880d063616c447685f68cab08f433686548d6723ac353c51d14b119ce5008a6906862872336c3d50d5e04f419f833b103a252c25382f9144217f433692030c6e23b43a48a3d12e61794520821d04e228140da834313d2110c41c80b923d119b61ea880d0bee207232ac23d07aa1abc40e880d129622c432a85f78cda28f42eec5dd0bed19b647385790a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc2f08a36850311ec485427f84fe219415a896084ff0afc1598868848b1c6c122427d8bc21ad42b7415d812e057423f42318e3e24c20aec6a90ce5029e19f8339046205743fd82350462027c1c8824523c61834053424d824e4de2053c01f00621b340b7816d014d091606a833b2531045e30683390066007c08b415d81aa057453e4235813e0f541198231013e06542f4885e84672094542423181aa0cfc19d87930d06192433e87490a3e23e2108c21114aa17ec4624211842222c424a88ac8423126c24f8a20841f114497f420790c220c20e7c58701a9060619f833d10b9027e04f80d502ba027c53e415d867e0cec2928519017a23d208bc1a309e902f63a48a6c814f02a4050844c81470cb436940a18732057204fc0d500da027c35f82cb048a15e413c8a750a322a2204fc485039e027c16082b70142260c12689ac814303540e78485013e0b0415b806d051a0f5435b833f067602844dd8939042217dc3a4823081430354107860106721cfc316926b033e242a04fc1cf01aa01b4242828d07aa1adc04f86530142029c13e80bd10f225cc0518aef022e43e41cc88b90f621da4119864309be023c51e815d8bde154a08bcaef00da180419f833d0c260e52051c27d23b60fe43f388b90f62028a05ec48501aa073c04f80a1014e09f4036828d022e1fb43dc80bd10ca11dc1bb84c2817b03540368485051a073c04f80a1014e09f408b87e711720e641ea86b70ca61da4119808f017a11dc23988730636154a05ec17f022e1f9c3d8865307aa1adc0368601067e0ce419e86450c8e184c30b85470b9202f41f584f50be9029e036828d0ca6292c444898308ee09c4053832505f226ec4ac40a784e21d943b187430f62141c051c7690c8a191c30b80bc8143073c04f865301aa01b4242828d0c020cfc19e833b014605744c1821d04e202844d6862d1f6e17bc53080a7064a1d943b087430ed2060449688f905a626ec3a482ab12b229c40b488bd046a2122053c3170c5a121417d80a71179028613882f70c32028453082070c86137c91a420784e249343fe40a185ee01b419f8339067a17bc2e4926b02fe1da445c86df0ec61ff410385b9109211bc050841882bb073c04f865301aa01b4242828d04fa182405181cf013e194c06a806d090a0a34300833f06720cf43f387ef11721ec44b183090bde3edc2e4861324d619140bf846f0ed210644b080a105ee081c41040bda1ba3e4494f40a381aa01b4242828d039e028c2bc80bd07aa1adc0ae42318a3225ea0aec399090e035419d80e586e637fa05ec4730502292a051c0d5142a15e428c8a0c813f073c06a806d090a0a3405e80a3013e025c13f8a1504fa173430487e70fde1ec44b1815d01ca18b4118427f81aa218c2e8827d0c121f9c3f787b112c605747a380e50c2608c616882ab197608c20aec6190c86151c25282e5156103964cb83431341027e300833f067a17cc0528fb70b920574309846f013e09f4872409f814a057423785f3135a298417b85d50c8a1ff44b18207013e2122051c0bd039e03540368485051a0f5435b8399091603945258889049a26b44318a6108ee0bdc50a85d50b72028c3fe884912c6081e32a832481cb035410780bd839e03540368485051a0f5435b8601073215e439f86130d0e18b4103848b01ca02f2051c0a302b9039613f80e5133909fe2e6827d022e1f9c3d8864508ee21a4072c2f713ed02f630984d30666292c44489ad08ee0bdc05e88490caa0c943b087630ece211c3d887b911aa191c26180e50792437a05eca71067a009c1c8833b017a28c41ad8f3102c6125c45e420781aa01b4242828d07aa180439f86850c5a1a1c30985f1039e12fc103809f813e13e48554207935a0bdc525833d0676212432a83250ec61ec47a38a15014a09fc22588f9085e08441038958897f180439f861301aa01b4146827d0b9a18243f387b10c86151c30641cf81aa01b4242828d07aa1adc0e78a88890b03544ea85790a3227321cac5c9063717bc107430981aa083e292820e851b204c28888110bd21d5c1a18a050d622852140c519148109e62f48510849b180419f833d0c5a3edc39f85f310cd091606a8793041f15e4324411787aa1adc08b81cf8a3215e453a41bb80da06ea06ac9f500da083c05d80d503771aec41481b481ab083c4fa80bb137227a44fc86b104fa0f5435b89fd01aa06ec08b87ef12c6073c4538cbb05620b0413c8968839f083c4fa80bb02c603520ddc9f913fa26e413e89e90d6227842398bfb0fda1ee44f4833d067612fc2488b2081ab11344dc89e913f21ac41ea86b713fa0cfc19e80d505820adc4b489930be63eda06ac9e913f226e435883d50d6e27f4a2389bb128102ee03689b913d20cfc19c8a010d520bf41ea824513f21b3413e80d5017620b422685eb064a1d940b989f328960a0c2e784f113d902ee4f48a010376278421a89e50176058c45341bb84fa1aa45fd87ef12c644d206ac9e9140209144fc827d0d5201b41cc833d07220cec126828113c22fec3f28fa3039e257c4b482b3132606ec25788a70fc603544f241cf85620e64019801f004e00c44368489057e0ad44b48911132617b42ae81ce85030ac4019801f004e00c440e827910da0afc4b4424d867e00cc00f833d004e00c422685eb02e6172431389930566) (ReplayFast.packedGroup 6 0x8d40538097013e02440da86d30e3610f421b8141067e1b3c19e860b1f6e0f1c221869d022e2844239884501aa09ec4b384c3035e28b406089a90f7a17f405c821f0ea1045e04b81168283025c52340e5896a28ea06ac09701222742060c33f067a0bf417b8a851f6e26a2053c09f012206d404b871502820cfc19d86d30d9e182c052850d0a12097c3428a36814b29743df8a6c812f027c04881b5067e0cec0538211012e10f406a81cf22e614242c280a511ce147452040a581ca08f404f839b0732024405381bb00da17fc04b85e5146e18cc10881b5067e0cec21e80d5039e45cc28480a502ba030416882a6814b025c053843d01aa039411e8211012206ec0a080a5036203061088141067e0cec04f8091036a029c04b843d039e45cc28480d50d6603040198211003e05040d484d70baa027c04881b50b36071413d8421056208c403d81f4847b01b405385ff012e179451b8613038a027c04881bb0f6a21ac4478433011e09ec43a80b9092a201a072c0a7012e027c1cc833b01fa11dc245843d01ca035210dc2c31a89025e0ca809f012206d41cc848702820cfc19d83d90b32035428480968423027c0a08399067e0cec3a48211090e138406a8097812e086c0a0809f01aa08f419d83730eb211cc6ff421b828228341a18a5884230cfc19d8749038a027c04880a70376050421e843301aa0dcc103821114ea273452085ab1451084606a8373038a027c04881410f56145451e89c90b562892103ca690a2a29e20e2c09f012206d40538141067e0cec0e283d90b3203542848207088220f428a8840840f091419f833b013e02440da81c50b3214241ec80d5014e06ec0a08399072219cc1038967087606e4254847906e63814700856d04360842122c33f0676027c04881b5038a166428483d901aa029c1228441102e14744204245867e0cec04f8091036a07142cc850907b203540a086b30686148c46f41c5813e02440da80a70376050434e81cf088610dc21e884d1072214441e88351062175c239824f0c2a1fd426b86408283027c04881b50282177c0e286d2814f13840534141838a050404f80910da606d2119d4130f1d0716270824482830cec122814106720e0a0a0c2450886027c04881b50c1621641198399090e0e6c19f833d00620f649d786cf0e2e079c0cf8fb7038a03ee0a0815f01f50716018801f015e0e6407c81c51109091604f8091036a0cfc19c8391014e073c30591e309e108ce19c833f1f26027c04881b5072206548f1859b2679065619c833b0706073a048c3390676065416580910d8e029c050c3d9070502460b68091046a10fc04f833f0672007c01882330bde0284054828f048a1d547c9424587360cfc16c823b241908ce11a8197087a02420cac091013e06545448233087a08d61c883db039d08ce16d8090832b181c05384e1022f027c540409590e6052c407809510c9034608b81968127024c50c85811119024e577872110e5024604f8399003e00c40b7816d090e02ac048832d05962864426888d14a2024c23a8dae812305b41cc803102ce03d400f816f0156027c24380d10122029c11981c50e0e0f5435f8884812305b41cc803102ce03d47a1801f02de02ac35e82a701220652119c339067601ec1c14195873200c407a8487143222344d88a511182283c4c340d1813e06541c880d1014e073c36383da81a3034438d41b38bfe0e6c1cc801f0062088c2f38a370c660b24153816d0155034604f8399090e06541cc801f006201ec0b7832d02da059c05580f5038a20cc42a8879111e4664446409f81a2091405383d9013e05940cbc33f0676144c3a482cc82cb0cfc19c83a481a3034c13e823307aa03442e1415d9202147453c40d184660f540b282fb0bfe091419f833d00da0f647ec85dd0cae03540ae84410866065c04780d1036329a4291890081a317e411a899d138a288441c88e7043e0c0c13d80b901a21c0440f81b10366252c2be8a40846b210c35480c082bb057406a423382ca17fc04f833f067a1b04328825f04a60ce400f81d507424e4c47a416585f6178404f824507220b8c0b286c107b6216421e843708862a1440685f9148e26a452e8a11108a28b4536821f0c3a176c26280b9092a3d82113c399072212a46f38a4710962a120b2c09f07aa0b8c17d82450c6a170c17c8fd90bba03541138843068a08cc03d81f102ca0a0493b8de88467027c33b801f00624bec15341658066007c0d481f102ca0a047234227848a027c17183d505f203542e185dd1fb2239c2918a3c84371e6c520409f843609f411983d504361804122809f07b21e2c18882dd044e09e4a248a2f0599089e00f83910676097c10282268467086c30086b70d6a1eeca25801f0062009c016833b1e2a08d210dc245003e0e44119859b0c9a0f6c3dd83090bfe1b0c17d828d0302094c21e84370886259c98f82ab25924e4c47388d311c6235c46788df102e1e7c159821a86130914119859b0f762034184944b046b094c11a4309901a096c11ac1d50b2108ce12283d5061208d41ec823286130f541228033003e0e4419d85ff05f60be406a83db00da15742ac8fd901a618dca24914f02ca0a041b98efa85f30f6417c42fb844a189c14642f981a6170a172c05707ad0aae2f4833f067200cc00f84f109ee19842af906a851b)) (q (ReplayFast.packedGroup 6 0x306c0378b30836714d40ff8fab08a6004498441b1801e07620d7c81b0f2e49ea0d4c6310559066626c8f5e832f004495c41958086149a0c0c7d3253505ae37d872320190596396922682bb441c7e5414b86221ae4897414188b603a209dc989082a04ec7ef9059279d04f61018f4f1fed045e2da846c822b0f4c19189e68227193482140fb889a029422540f3886212b2078c3cf0f2223ec8de40e3823203ca06ac53503fe4bf47dd40d191ba1b42060c2b1055a2c1a05ec2e7248d02ee0de850e816301842358a82814b17bc76d40a1803e43149c788a8813f038c08a81130541025e00f81bf038600d204ac01f1e964ff434b40939972143c53b40918072287c035403387d60d42018c1cb1bb500b61c09172804f30c461785171721007e01984e10062172c00f8547004d007e0498091027a00b400f86b50e9d007e01680310b96024c2ff809107360ce400f85611aca025c51b402d812617fc048813d07360ce40168f291ace512c00f8560805b00b40498091027a1ad419f833b0a12027c00f932d014900b600f8031012600cc048839b067e0ce419d85611e2e10f4284850114ea175c506401f812600b401885cb0066216438b80a1012204f421e860f0eaa007a016c093012204f43618094803f007c0b6802c8063024c048813d006202c436186c113a102c60498033012204f405080b10d7a10f40d9816d003d02c601889d90162024c2ff8033012204f41cc833f06720cf419d843d0c1610dc24389bd138a1b3c4e083dd08e63edc2fe83f71e26357c6ae898f0f3228dc30c87dd012e13fc28489cc8163024c0198091027a0e6419c83910d8e1aec4e289d9087a10dc24389bd106e12a42398f208143024c221803280630c7c0498091027a0ce401886b50d820254406874f014202c46b340a180620284048813d01260bec36086b50bfe00cc19f833d2896194421b80bb04a2089c558827e8177024c048813d0d6a1b04406831f012a0292058c0a5265a027a050c093012204f43608928812b024c2f082fb0bfe024409e88590c9a03042af8181050100c60a080310446024c2ff85e7146e025c04883391bf20cfc19d850914da14040488339067637ba018c31f012600cc048813d06720cec1c183d9087a110c305802d0126024409e8339067600cc305838307b21c5c013c859004e0294019833906760e0c04983d9004e02441cd8391265a1634170402d867e0cf4048813d0d9e3edc494801f00620e6403780fa803f00c400f80af0732121c048833901a1009e04985ff012204f419f801f005a009c018833b101a3c54284825f0d0a0572049c095012600cc048813d06720cec05086d2812b024c05e80bb018202544e680b1044608944bd82b3134902c605d8095148202f4048813d0cb20e6419c83912896144430289df14f228a424a8d62812b02f4048813d0f761aaa049c0bd012204f419d80930d8a1eec04a81f30a1e0b3204ac091027a024c36280bb14d9024e05e8091027a0e6c06a86bf0aca15840498f870b21024e06a80bd012204f435f80f10c020e6419f8339003e00b401380310676142478a868504be28dc0a5848702da024c0588ec502de0252078c2850736159416c875481ab06540198091027a0f6436440d1812a024c76240bd8282035406880bb067e0cec05e40d5867a0cec06a880d012204f419f85090d12007c0188027005a3c54134842f04be0ce40f981970c063e4c1e586d281ab144c0788590817702ec0488339022e37da05dc03309c2035405d8f870ce902c6019801f006202c421f80a882970e6c2f585ef0ac102560a58094822f045c0a0c4e10065045e06a8547125219d4078c33901e1035627e803309c2144a060c091027a198419c8d571ab2512a05dc091027a0e6c19f8339067a0e4433a856524be17a433081990176461c3a7944b0d723edc1408d568177024409e87bb0e164e44a254033812204f419f8339067608d40e785990a1200cc06081c70c9205ac2de4033867e0cec11a8091027a073c2cc85090b361b1c0dd81b7017600cc29186a6806708d40e78091027a1b1c0dd80bb0b3606dc01981170282145406a88eb056230b448f4141812204f411a86c107360e6436381bb00da17fc01981170bce28dc31981cf067e0cec2cc850911de248c1678c2c81ab024409e82350d820e6c1cc86c7037601b42ff85e7146e18cc0e780bb0b3606dc2cc85150e060b3c48f4033846a024409e86c7039e166c0db81bb017603540a085ff00da0b04019815d8c1628da0a0c235012204f40e7859b036e1b0419f833b0b3214243d58a74822f08d40e78091027a1b1c0dd80bb0b3606dc19f833b0b3214244bb851512f500ce11a8091027a1b1c0e7859b036e06ec05d80d504e200ca06ac4f30a2a2722019c5d9046a024409e86c703760cfc19d81cf0b32142405d859b036e081c30a86c107360e64319869d0066007c013803101aa14543818a3d1392086c59f82d3123d035611a8091027a1b1c0dd833f0676073c2cc85090176166c0db8207067237dc52084f314b248dc26c87688183030406a85250e8a29c206ac1c911f1030611a8091027a1a7419d88db13f21d1429089f113da15f42bc9205128228042b58595060e059430689fd12d244ec1378804814f181430f409f8fd2255204bc091027a1a143a74091812e) (ReplayFast.packedGroup 6 0x1bec39181828887072c02b9326887f4f942c640f381e21a247ca80f2822f09e408b8670887703946cb40f3907e03ca21cc381061d108603090c1049d104e1f083e3088910160e58dd282fb09e4338403582fa00d4046c3e701190fe66f88f651ba50fde131850f12250f7629d81e51e890f563728ffa87a7041c06543cb81ba4a8a1e4c23b025e460a0c0c23503010e9e31d8ee2874b0ff47d4433d89ce05e419e41238246101493c43a38cd624921cdc1e526ad0e6626d83f1068d0e56814868f18a90e4634780b28717006c8e642e18a7e0b821bac53d25bd0dc629a92ac81cb0394415435b8b2a2f521a2d0bf06a10d0e14080c9213d0c5e20593d5062d0c6e280931285bb04dc33442458102089a0dfd16b24dd06de4598244835b1b8c7f7419982224d6a078c53b14a503961ba80e5037e04a40cc908501e23d5c23083a7036e122424583eb0c6a06b46728e94835b0f3c3c888fb1f4906660d680f181ca06fc0948fd281cb0dd418d819901e2039408d90851c2903c6072892f1b3103960788f5705ba3d5c1a1819901ca046c8428d9c868703c41d38343125e06dc9638d92868703c41e3896e81e303c40cc837501ca046c8428f571b3903c60cc822f074e0dd41a180f11b210d0e1ba892e858b114425a8e9f23f106660cc81ad9eae0d0a0ccc345033201247ab82c51b3a1c746c58d91035a072c01f822d26b90d167ab8d8e83333d5c0d6879111f606646c7433d8a82134214fc541053d0cee74d93f8866701bc2ad8afe837f0c6c1d38337026a06fc199943514bd0cce19981bf125e3632199c3a7037e0c6c09a82c5066e0f3c3c8876f11f61e3c2978a5f1f4a4a0c2278635091a2a2c6d883eb231e37d20dfc1bf1b8e0c6c09a833d037e371c0df831b026a0e9c84283331b7906fe18d833b068a06fc6ce4345826a0cf68398fbf0abe063219dc33d067637da19fd2db1bb10cf619f8081063604d4842833d0687363c36a8d92867b0cdc02b93870fe60cf46e7433f863604d484282c5074e36a496d8da486774e1c6ce43399bea49946ef431b81ca06fc6cc422b9b9e13646fb40e5867e0c6c11580e5068608bc1d38dbb01e2371a115c31b04560cfc0728339066e0e9c0d68791010208bc229870d20060cea19cc1ad0f220cdc1d38453200637da18dc1ad0f1e1bbc18d87f31b190c6e19f81ad0f2203941d3833706720c6a1a1cee7125e3a0a117c133045d0ce622987a721fe14ac19c433f868606b43c888fb067e371c0cc8db8867f3d5c19f4343845603940d687910e461bec1a1804906b636e40e581830e3a36ea0c1c03f021e08b40c1834486b701240d687910e1a02041ad871d241e37321adc1ad0f22040c04080490e461bec0e58f57068a1c746c84345845a40321a1c1d31b7a373c08183c706b20e0c0e58af500de2e3a19fc337074e114c52f8d9c867b1bc400ac03f00290cee9078de88673421481b84ed01fa0fac8168a1684573d5c0dbc2c51b1506be29d82db078a159c12782e90cce118ca1281aa81cb06bc07282c5074e24bc9638e7c835f03941d392c701ca06bc162892f1cf106be1628d8b01ca015c22983a7200d039607293871b31039619c82c5074e03940d784391d6106be22981af008240f41f9808102060f343b687731bd23d4c37f8f750266078c6a3809b045612020d7c2c51b65039616283a7210a03f409980e50872368a072c3a70872114c6c58da701ca06bc0de8db11b6a06dc6db422780ae089a19cc3a7270e4b6c6c74333a5b636e218fc417273229ec1738316863706fc6c94317a81a0c46924895725d90c2608d841285f71db481e42c586ea0b1417d81bf1b264e8418442c585f606fc1628d930613271c26981ad0f2223ec7af8d9c858b06fc17d8d9303a6271c26988d1008a04b4038855b0abe06b43c887231b1e072c6c88aff030a0b145f54307825a421217dc2fb074e3d5c6ce8303a56a2cba17ed30521d10bee7ab812d210a3d946c742f99eca3752044c0891fa90b8e31f93451e590b6e1e282da85c3119412742dd86e2364a16dc4650a86093a16cc53521fd04ee02f813a85a710bc22342d18e623dec3ca87c5224a42cc1b790e284ff14f413f42cd8f221dbc16642cf8cca5012166c66b03d24f1c09f803723dd09a60428fe104d10b2e1e2918913bd0b261e291871ee2093a0cec377207d007e00f819c8587007c82b42ad803e516a155c01f25390a8600f87a8851f007ca1b40bf803e02fa063c01f018d0a3600f90908503007c9c74191803e064213fc01f20cd09f600f89b284f3007c311426f803e44b2134c01f2141094e00f8f6884a3007c4b5424f803e0e8a01ac01f006909163c791f8847b280c3b642358dca1cb48dd4231a2be0d1a113d1772095087e0fe80ee84374b3c89241af875a06ba108d293252a193c14f8488836308048994147897245fc4f183d081df0a7422b814921021bc4386872d036203ba02ac5350402450c3988f7b0e5a1bdc3a687350fa643547b6908108b2085c9168573028e015419191ac840f004c1c5936f030d07ce1f9804106ee455a0e7c3f3066a1e9c3b7878509023fa429590e683933e6422641c787e611f20e2d12503871e443c7872d0dde3a120dfc3a723621fca0dbc53b036d06f631e84bb1d3e47120ddc4d725e62cba0dbc595054503960a480e4836b))) (q (q (ReplayFast.packedGroup 6 0x365c0a481a91d7e2d3c0fe8b99107e0c641cf92e280b300d403e805900de10ec6f8406f806a01f44688dad1c12374c26e8fe90eea1c9c2028b5c80b300d46cb8e091ba601f402f90831bc6016402481d3080a02946e0810900de36b40c18737242501be6f1940f03523afc03740a5806a10140e980a500b300d46f18d971c12374c6f884dd080a02f46d680591b823afc08481fd03ba2d7205ec4dd0339016601a8d1500b101be0378af2814b01f402f908308ce00d46f180a50446089412e825f28664e0c6a18d6f040a01441db821317320acc5cb40a58a760f0c03e83e900be03cc841405980fa046c02f908308d6119c29d804508b210fc2ca805907860fa4233816302a641fc23f8f4b20aa095c28189ce80b3038c154825501ba11fa01ac059036a374402c807d00be00d414081b50a7602940f48b0b26ae00dc02484d318464a2491d8dee814b016403e805f006a0a042a391a9036a378468992890396365496d8def24263efc09d873709a60fe46d5405980fa00d429d8059014a07a45859357006e0124269852124ae373a052c53b00fa00d402f925300b20a046eb8db91b9a087c6c7405980fa151c8d4803500be420c22f853b24a60a0405e81e9161619ac9ab8017009213dc05281cb1eca364c6fa80591b7902f603e805f210614ec01a92530352074c14081130396045405e8595037a0ddc6c98df503e7087c6de41bd83963d946fa851f1bf502961e1836f06d23f6c98885030149045603e937d006b01f408a88d1006a37546c78da5075a1c7402481f31b9d04560da8035022a37420bdc6310551045603e81150a8e46a401a8dd51b9a363c1468db902f6141c6ee4115806a363c6ea8dd71b9a47e43c786ef0f2a1cec3c8872d075207f43f882170016076415a82b7058903ce8609018806b01f40da803503d24eec0798dff1c0e12ec0e981cb172103ce01a811501e637cc96d83ad1b3103ce03e803501e604540e9828d2776234438e8017006e49c40de8da91bf636f40e584bb020604cc57c41bd89ba48ec93a83ad0976368208ac43b00f903ce03e80352776386407993ef087637ca079c07d006a10ec9dd8e1901e647e43ca873b0396010c9098d9281e74fbc6fa4035806a151c8d4807d00be06d429d8dff1b2a344c6f08115078a0a341278dbf089e04249f88def009243842858fcb06de06f40798e06822b06d46ca85111c0100d601a81150786151c8d4853b07d2146a0bdc5950619045601a842725c601f42be805f2106118c16d83c30a8e46a429d83e905f215bc2bd80d9022a0dbc80488e90896140c2f285c8822b072c08a8f651bf502f65ca8bb300de2bfc15c82b5057a2e9c5dd8beb050a02f2089cd911bce36ec9ff8059875a052441d403580fa05ec10c805f2106151c8d484cf07860df46709259205218c413c83e107d63e2485c804903a614ec01a80590226386412581cb0666156c5c843338aca2fac5d982bd0665092e6f28de71b76369c0818512843301f40bd805f210611b42be81cb03a60be41258e190431092e2ca835b17be12d426e8df482f7151c8d4807d02f61344210417b839615f403e817b1c3208649f78df28433092c19182190e761e541e891f9075a366a125cdfb0086387a0bdc3c30a7616548c3811b03a6017c84184690a8e46a421f824b05f216042af865902f641522c0d18b202a2bda17ccdf306ee0be2125c3c30a7616548c3846b2356196482a824b0a06244c2c482a90d722c1a2becd9127e2377a21fc3c3230e046c022808501ba41fc838905504ae140c21f457b82b21a4425645798d5e0adc6f6430d878614ec8c3805f2106118c16d80f10d1216247ca8503040a172418686590c4a1b2a2b7c0f1107e442a01ac3c300691346268856d823641ca268c55b203105ee1e1850309a205ec21f4553863a44ba293d1d91db11496097908e88430df41e1853b230e018421090650ac20d541a880170bd60da428190548a430eb46c7451f864612e44f7451b8db20df400b80210a1512fe1d4930e833b12fc7f440359fb60b7c21580348087010c1bb925d033914668ec91548a2f47248aa41138786338416f85950652044c15d451587d60d0a289c4b508a23a9c8fc45118396143e8fc87950a1b1cec909450783fa0a7428340d7809608ec09780d72301141e0848389265e1d6a079c3c50a76165407944ff8cd633ca27cc111020e3a0227bc5af0b7513ce93583f70d2e1092278c109114913861e68d8a89b709e44bc44c581ba125a25fcf73235d05ae0b58736894b00e460a449f94f64e6406e840b0cbe501a24bc1e5079200bc9d6447f810a0464838447b82220e22221c1590fad0b2616d82c882fb14ec81085630ace16540be443b80921c720dac1b50876110c0728dd2836b06d421d86db206e01f421e853b03ce3d142ca84ed142e421402f903700ae0ecc117828704f2160c2bd81fd243a11ec5fa41b5836a01f21fcc723235d06d60da835918460fe20dac47f210a03f41ac8383184606d223fc595210a03f40f3804701ca0d641c18c230e3a11fc6f183231c21125636d8c22890b1abc24043f981ca0fe223fcb0d02da303223dc51b0a2e317a236d26b08d910662f5901f11a210620dcc58d037210fa236c4cf08da16d427b4479839635da22cc087010a11b217dca0305f51116286843e8307) (ReplayFast.packedGroup 6 0x5d429a82031ff9056e1ce845f08ba47fc2b0414d82f63e6c030824e82771a6434982550b6222ba08bd2e5030503ee1c993e281a7006c0de40a18e8e028205fc4e506e902ee28d9048813b01b42aa408b8776022a049c5fd1ec5021e1bb919080b309d480b4035a50e2a3a015c0bf02b5009e10c8111010d007629d801d006a009c2ca84ed0139009e01a801d0b2a04ec00e8547036a0164111811700561ae4069864d0cc2165401a853b084a0e5c0a6855f0a8e088c03e83830126009a015c53b006a00742ca802b0139025e8df83d50de1021e0848e3c8057151c0da80590446045c00e864d006a01f4043802b0127421427684e50a8e088c1c181a302d203ea015c059010e00742a381b5044600ac08b4087806a01f402c801d0b2a151c0da8223022e1934330908500be05342af84ed0a8e088c0ce8383060e009c08d82a71f3e06446f0402b8176165435a932d0b15007601a801d00fa05b484240278ba6024c53b91ff04ae05dc0438096803b151c0da80590446045c01a802b004e0f1403e805f210a079c14082e10f4a00740d481a302f906a601a807d008e00ac013805f0502151c0da80590446045c1e282e1210a1e9429d824f08c610640f381ab02ee007449083830f8611320bec04f078a06bc0be41a78b6616fc33841a384b609ac0ea40278056151c0da80590446045c31a80350a76009c490807d210a079c02380fd034e40dc80e83eb0346220c38e912f03520c8c0ee8c0e8353379c6f185131e21069e01a807d210a04d401a807d210a03f42a381b500b2088c08b80270c6a068c0f389210371068e7978f35058a3cca013c02b0a8e06d402c8223022e00d40d1855d003a18dc0d390370db64e8c266807d210a4e84174828722c21884218856d12ae009c9d58b5b03ba3cd20d3c1b5006a01642a38223022e00ac0d1855d003a18dc0d48047034e418475a805f264207320eec32318261a9460b41cd87062cda0d4c0350056151c0da80590446045c0d1855d003a18dc0d481b9833a0e0c60c8c1d0d6230320d1c02b006a04ee29d809da7ce01f2015c547036a016411181170a76156404e83c5005602ec0dc402b806a151c0da80590446045c0a6855f0a76156427284eb013a0b2401581a30c6e04ec276890503b9027602c8547036a088c08b8559013a220c05d912f12fa162a04ec03500b2151c0da8223022e15640e684ed0706156404e912f04c6024a04ec383033a02747038caf0d5232720e6c2930dba095c12a912f0399088e8d48d6a8433394476f81071e2104ee29d805f0591045e01a813b00b2045c2ca853b006a3d140ce83831835021e043906a8427087c71e42058716460a0eecf2f1cc63c6479f8e9c839b08142c541bd87ca031a0d4cf2f1cc63c6425f8f34822f00d429d8117142e01f20cec36f0929045e01a807d210a05b401a807d03ce44c402f81b500b213b4703811718460e0c0d48601033a09420d4c09d0352329464f41a9996a32cc34f8cb0833b18ac20991fe83370fdc04a8424822f016401a84eb036a066c2ad807d210a011c45782550e3a046c7cd81171bc1066e01a853b00fa079c2b240c7818e10ba08bc6371f16300a02cc117006a04ec01a80590a76066c9f683c30ac6159c0368fa71f09066e133819c822f00d408b813b83ce01f208bc11702760164133803527da13ac12e8fad210600ac00c82550336220c835413b827606761e1853b04d608148cf413b80b2151c2d3803520a604d403e4117806a0164915807c822b118c20e4113808200f46b9408d87860b7c670808c817b1ce4089405980b200d49a0807c811b425c86c826c80b301f402f9083006a14ec2a381170b4e045402c84630431016608b81bd0ab2165401a853b00fa079c02f9083210a046c0d484eb025a04542a385a702d2057c0b680bd00b20a9c4578437180609546f38f4b16b5016601a9083035213b40ce901523fe112431583610856023402c40bd822e06f42ac8595006a01f40f3805f2106421408d81a9025a05b4276813b054e300c05e93ab183104ee16f8117037a15642ca80350a7601f40f3805f2106421408d81a902d204b40b684eb078604ec123825904aa02341028f4b0426164a09dcc031bda4eac09d41bd806a14ec03e81e700be420c8428117025a04542a385a702d20f0c2b2827923fe0f8c1f081bd054e11220dec0350a7601f40f3805f210642141e180470a8e045c2d381150aca09e48ff83e70cfe0f841f18169036a11244b38b95185630045548c25039a0b5a08bc07d00be420c01a804703ce42141e1853b142e158c13c8595037a407c4bc81dd035605dc3e1811b2386045a0c8cc0d17fa0acc603408d83220234841421985b647fa02ccc0327560162109c363089507764b392e3086e0b7a0dec55d09b6007205ec0bd1bc506761f183e10891060e46e83131f3504ee61b8c350d5a303a02cc13b00b1054e20880ac827f012c03080850cfe3f5209dcca7194a33743518ca280b301646f6411587860fa2089cf95040a163a079c31d0632163a05ec3771bbd01be21384b280b32ffc61b82c1181d00d601a81b51bfa01f402c805f2106117c29d925300de23440f4813f0cd64d5c052c0a5055e029412a830b1f9a0bd2052c2f305e20a147e6406f806a01f402c840503a614ec929805f0502420c6f18dc11c16)) (q (ReplayFast.packedGroup 6 0xb8409a93d30afe277c1b0430d861a3852134c3ad0752366a092c461024a09a21cac36f26ea49c2065c10501950e2e0ef8d75020235ca1c2c52f1fba153a1bac4e11b190dae0728fc51c09075e09a8a8b27f217ac22d805f078a09bc4ef81d705410d8e22b915c8283017c1378541078604d49fc8a8b218e0a84216814086c310b4863435b80be0f0409a8a3e869f04dc7ad43458802445a185c535258902c602483c306fa0c2c7c48ce101610cfe50f8fbc831b05a40c6433382aa4a82196c4151fbe47b424640a7826e029c3348fc3098d0c9e20390bb06fa082c1b3832589c613a420380a712990c760278b091fd610c41aa40f38a7e40ac1a24011820e114c008402b81e600aa181c0e51c09004629a829d00221c4a058cfeb09de02c2177c2ef06050c666d991fd1c350c4e2b582e2861b12d470d4203a3f21e3c03ac6ef040601d4857414d855218bc0a6430b86fa0e92181c37d0db2402400b805b20620d5205dc37d0782338405d42ef878a0ba41be8ce085d30df416f83c3084e40242bd850301b20e54474409f8786017c1be8f8924b2338412e85ef201e078404f42e386fa1b647c4900900b640c20f0c37d24b23e2402f900905b64f2207cc2030a6a119ca2080f902860a6c0f0836a83f314e40fc42c18c7e1a520b5c1cb045a05ac10a42bf8df2428a153c21f1c75056e1d4815a830b08b40e584d9030906a633d81a884fb169400e85a284e31374382419586e606520c8c3230321045608a82c2847f0c8c0de4235870a0e343fb41cd89b20732119c10d0c723fbc13286e9071a4d1a10ec373256108663e28fa483e70cac193826c83af4b7453f4153847e054a0e8c45725fd06d60408faa82b70eb475040ef8cbe056c9e940d184020ee429a82350fee1bc417440a3840245e204fc4cf1505016611980ef1bee087410c83a9036a01f4077823300b203440eb82b1026a018c237893d0cc60cb4051845f0d9e07442d48209224640cc6328b1d189a2d8430c809e83a324f422f832d0cc604d434582af05de29ec0e841d79dd2075c74c40d180b208cc07782191b2607cc6ef4059836a03bc119846100b224f46fd4059846603bc6fd81b508c249f4070821d00fa04d402f80ef08de08cc88b92390cb6034451183fb02c6059c9a182710b5208241608b1d155a31441538059188509c60728a831d1e308c497421d81de09c20ebc45702920b8a02cc21d057e016474581d71e1903be1818d9d04fa0c0c10c81b507520c2c186922b1bd20ea41bb8b2f0f221e3c39686ef03fa22dc07791571fae371a186c3a9067d0c2e9878d84860709f410c83a9060509f61858e0c81a3193c95080d10ebe11040b8426189be4b4c86e40d195d6034202ec26104be017413e430b8432365c17cc3b709ae42b40fe82f792561f1400592ca85eb4acc033426b89ae22420dac23304d637dc13581b51c290ba60008f6c836b0864174826b03690a0e00087f0836b12d41d480e506ee2cbc0da87910ede40f41cc8db301ba2b4c06687010e123e8c3f7828319b210f421b8ccd199e0fb405c841e85d309ac706423d847a4112135c23304d637cc13582e9046601f410c82f5075247e43c888fb237a11446ef81e3124e400a17ac26b0466074c27a82571b9d09ae174821905ea0ea426b826a85eb0ba410c91f90f220ea422892f685d308cc6f88e0905d2365a179cffd00160f5a174c2e904310bc61b992b685d30edc16b42e3a00a07f4378807685af114497442b981ca37ba138cdf104670ae413882330593039470142b980fa012485d82b8858b41cc8788fca857301f4138823304320b140e9918d05722f52162c37d24b20fac9c0822f1bd23854289810f1b650b063689035063a05c215ec50d0dd50ae625a8e1484e301f4119821904e23efc1d4891d056f04d41b7834f079e1f1c15942718466039410c82711bfe12d415ac7f91b290ace7e58fb5091d0a1e26c8d8e84e301f402490bb00fa08cc1388218850b4c045df82e284e30ea41be8f8909a647c41be8f8909a60ea425a826b9ebe1f147bd8d99125607f487a4267875212d422891f9128e1e4412dc0072005061e0e584d9030d02267f0808884673834119807d04b604d47df84e71c22345c68a821084b708cc03e822f0432382412d87c51b2e098e228852f07ae00349a5425b9bc646f47044233880a074c119826308de04d448e8fbf080e06341b784d31796096c31a84c3254e15443db87c913e61e2434d852884c738440e98405172a07b412d81d3080a2e541588133065a2bfc5dd8e0904c611dc5e58beb05aa0b9c5d98ba705ee09c4192876513e6213c8ed8be9088210cc552879d179d08ce20281d30465098e23a847315fe0bac5f540a38cc6028a12ec5b527d1096e0e9840517a9095e26c91b284970cdc1d790de848f0edc00240d3805e034a112c3f50fb9086670d82251c1637d41bb8218844b089470d423383de2e52112ce0b00fa366c10c83ad06de088e29781fd1f12134c7af892b0f8a002c7bd81da843324bc6cd4185a6021ca40c241dd84024c5201dc1cb007645020e6c1cb228106f60ff8235142506e61d5930e836f1e4486941b586ee32ba0d7d4190d2618ac12741ab88a20cd406ac3b501a906a60ff817d8a6a05f491341a3846647e20c8cefd2381060e29a81b682fb481c2b941778772) (q (ReplayFast.packedGroup 6 0x36a40518dbc808f0f1c842811b008e1c7400e80bb0086364c6fc8df31bbe36f41d681b28063036c1e3801d2352060c0ad80ab078e007402a8d9f0062143c70e405580921c741be90b91f12134c02a81a3073e47e46eb41a3a44e070c39791f90e4a379c8d78db080ab363c6cd81ff096a072c02a415b878e00748d4818302b6010c6c98df91be6080c6fa41838176060a055c0ab1c2d060e1e083c7003a010c6c98df91b9e04f61d69209027a070c27e80512036449206dc0db27d605f602183c7003a364c6bd814781a237e206dd1a901b60f1c00e8147078e00740be84b51c3a366c6c184cb1bad05f61e3801d02fa367c6c394591bb505f61e3801d073204a206dc3c7003a02ec06d41479b3236046ea934f1d46385a094c3d123ea0eb46cf40db8086364c6bd8df90996373a055cdd5269e024e0ba872a810f010c1e3801d1bf207fc6e792271ef61cd48d3407180be0cea02ad2c323e9010e1e3805500e203940218e03253224ba021c0db105601c402183ad010e015471093f1165e37643c8878f24561cb43778de903fa1fc400581db03b214ac14e92531b8d010e1bb8071125e015470a809306ee01c402a81291c3647e43c786ef075a010c6ec828300aa01c40948e1b23f21e443b7903d1b66037409680450e1a0eb491d915709a60fac05592d527ee01fc6f484f11b8d04a61bb805500e2039470180871c4234ac69383ad084e4b8c2bd80d927e22cbc6ec87910f1e1dbc377903d1b6604b417e83eb05060d22049c09301b70ddc4978070812701546c282c900aa00f40388e1501260c34a2b409380aa01c41d68fc50a2e371a038c37700aa01c413492bf1b3901c6049805f00aa36740438d9f00e23664137852b01b6363c1bb835281b7024c02a80711b3233d40438d9f019b48ac0eb4071812601546ce83772576363c02380cd1b22078c0998070819b01546ce80871b3e03946ca83772576363c0498cf919ea18fc2138fc525c615ec6c6837501b6135c0848453025a08c41f582fc812701546ce93251ae1021e04380cd1b36024c0dc83ab066a04a46cc81471b1a48e431a86951f4a1f1425887870f2a0dc424991f4828f14b419a8457216a1e346c787332456450c6c841298a5a06fa066c0930372033409a8a8b0c6a0eac0dd40cd810e033207cd1e12012014427e8f6d217a0772043c087012503360668d8d1f8a03946ca40cd9b32024c19a80f8812701546ce809307d60ddc066409380aa04a46e38093239e06e2094c0551b3a08041d583350252386c22b9089210104a60dc809300aa039470183c100be116c1278d9d0ad64fe41f58395019b0eac0d8800122ad024e02a83351c2a024c0c18e1a812701540728e031f8a0ddc02a83c71b8e12440728e031b3a349469483ab0ad60cd489281b10f220004029876f21fe48ec8ab903d0a6214cc2ed83ed1b66024c2d680dd084e1c242cf80cd159d021e100808681f30ddc10d40a98c7e4aac96c4055878e0074054830300aa03e40d1812881f303941e3801d01524a3419a8dff00aa365409481471b7e093409393b7003637440ba80f9041e38020a3c0e5015237fc02a812911a236ac0f483c7003a4a342298103039e06da02ac12901ca02a402a811b210a48946e84055815203946f08d111a1a0f1c00e928d066a36fc02a8d948253039405483c71afa4a641cb40a981520f1c00e8d9f071604a40a393b702f9051e05483c7003a37240a380a9078e0074094838b2456376c9f88d9e828f02a41e3801d071604a44688db503d2367c1d68e170206114c0e791c6825302a41e3801d1b3e0eb41c58547235237ac0da81d11b92118409481fd06c24f4c70e81471c4907460da80a9078e00746f58d9f1a5e0e2c2a391a9043e0d6c70e41b581520f1c00e8d9f1c2e07440da8db51bd6043c0fe82090716046c1b58e1d096a2c6a0e8c3c7003a02a470b8deb1b9206d46da8377079906d605483c7003a367c1c5830702fb4fc46ed40a9871602a40be81a386ee0b34869417d871602a409a908507560cd40d181b508c24f4c1b1817d03a236421b1c39f28aa37720e8c1ff07560cd40a3817d1b4106d60da8dcd03a236ea0dac1ff06c636346dc817d83fe05f20d1c38b015204d484283c7003a151c8d48361075d02a60d1838b01524d041ea40a9834637940548e1307560e2c19a8d99040206d46d7917b1b86046c84283d4836b366410083071baa05f684c8177093a05f20d1c38b036a02a438e804703460ebe9128dd6836b02a41c583c7003a0ebc10481b5023642140d18de71b62375c1f9810f045a07fc58c8483162906d61d58335036a060c6908de71a4601546e243af860e0ddc1d740a9871602a49a083d501520e2c38e8037002e4d0446883ab23c20dbc1e791570f220fcc39692271b490f569128dd4875f0eac1e783998f2205941cf40a98716109c7e283af06de40248f084fd0046005c02880a907560cd41cc83ab036a3db495e86f6836b36446c581b51b1902a609680dd060e02a4526844a875f0eac1e783af07aa070c6cc43d587560f3c3c8876f207a070c6c543af87160c1c912839f8386363a1cccd191a3a36646f280551b850e2e1e3801d0372361c79f8d9e86c714d41b141b986ee06e20e2cd731af235d41c5917c837306e40e28d70872f00f4999436180be0f0422d824f0a7a) (ReplayFast.packedGroup 6 0x4a5a174c46908d647fc88c42e39fd63c3a150c2a1007236a20fcc53703f109a61de82688247181418e41058772048a073c10501cd022e9bd808a80eb0dcc03a40fb873a03ea0fdc3b103f50b4615c83dc81a700a406942cd9ede0072164c30f00390ae62cb801c81130464044420787721d2a013c46f004d001e0e583b909b240040038206856f4ce470a42b59fde3692159d33903b90a8699c8df6850b4ce46ec42838402206c85e92f084db14b442b8f7900024f143e24071839601c4000861a80e3072c100807084d33d6c1508a8a825305d4533812884cf087c0d94219a1ee0862002c0050809096e002927e849b001475f4231800a507a111c0052295086e00284bc8423001468a420f800a345a105c0051bc5080e0028d6e83ff00146bf41e1800a13020eec0051c19076e0028f3a83b3001476841d7800a0de20e8c0051e71073e0028d6c838b001479b41c3800a382a0dfc0051be106ee0028ec2837300146d641b7800a383a0dac0051d5906ce0028ef28363001476e41a3800a354a0c6c0051de1061e0028eee830700146e0417d800a3baa0adc0051d99055e0028dfc82830014795413d800a3822094c0051c2103f60028f0481f300146e940ef800a3c0a072c0051d7102a60028d968147166c07740718c36085400580710e6d02760028ff11bf9024e1e0845b049d021e0308461013a48e203ac4d70fa901c63918186808715248b2834c8063072c0494005808601c415c804300e200c46c983ad00ea00146bd4075808601c46c983ad010e028c6848d0b0062151c09a80a91bea01d425c8dfb0422140c2a080ab09a64b7c11540a9814604d402f804300e2021c6848d0b0062151c90c8140810f010c03880310a8e0f1c6fc83ab015237d46c9815b010e04a2054c04300e237e46c98201014600c47e380f902860dbc8c940a3808601c46848d0b0062151c1e38df300ea12d425d8df51bf60f0421380a31bf21a2488580e925c615ec62a815708c60364194826d0c1e112436688231f3208dc14c807d0272074a051c04300e2364c1d68df300ea12d46fa8fc51b7a114c018874b01f21e3c92a407580e2010c03a8030812f19ec0ae40758ff2364a038c0e500ea0eb46ca809700ea0ea41c380710062028c88293771bad028e9df809780ea025c134407580e2039403a8031000a365203ac0750062151c1be83c3014642ec203820b034a005c1b485031fce42c40c6844c814701c401880a3000a3662051c097014601c204bc07105de1b647e28cf51a3607f46808051012d028e018800504ce366a03ac07101ca00c403a83031b2a0c042a582010a464e2203ac071006202a405180752176082c01b923280eb01d40188547078e386434e815c81470df401880a305dd02a603a80310a8e0f1c69682ef1c3a021e25c815c80eb01c401881290f221e3c37288fb0dde43f403380690002001c043937f1b3e0eb403a408781fa0e34227854d08e2021c7b68d8b065a3662043cdb5065a385a03ac03102521e44372825b00cd01c603a803101ca35f46878d13010e02a46ff80712512247415b8fbe8153021c0728031015212d425d8e011c0e19746df8d95075a04f40cb8de0827b08bc6e884d9015502a607282b50061021e0728d0d006238140438dff026a365495584070565021e0728e051a1a00c46ca80a91bc208bc6e882d1244d01d6018808704d201d46b8813d1b0202ec105415d8b3e01620adc7950f1e1f64091413d810e01d46c18d71284200c203ac049217601d2091c6ef141501d6134803100ea036e1be82228177134c055407584d200c46cd8d99096a01d46c8822f050e47c2055c1fd05ee3d7a043c08719de0bba043c0ab06fa47847c4805109a6021a055c2e319ea33e40f040a381f233d2043c031075a24aa03ac03107a21e443d388fb050900c601882c901ca00c41e3801d251a46a40218def1c0a344c03a80a303ce13b481b86db06de44940ff85350f2a1f642b884fd010d028e0188dd10062072c1e3801d0126381203ac3c7003a00c470280431bde4a346be80a300ea3742051c0311afa0f1c00e89cb1c09021e05f902902ba40ac2d1864d142d01d636d836f2201011e233824e8063010c0188df7008e4df40238043006237dc6c29377008e010c0188d9d1bee376489386e31ea601d470d8fc912ea36cc8368dc680eb00c40238043277e37da023c043006236746fb91a91c2a011c04380a31c3647e43c780751c420df49c080b11b66371c081880a80eb00c470a80a31c3647e43c78d9d075a01d2051c043006237dc0238d2b2352028c0f08e208147010c0188df70626011a043c0311b3a021c70a8e1b23f21e5439d918d2425021e01880871c42010c6fb80471a5646a40f04087806238546ce83ad010e080c70d4087806236746ec83c10279011e0188e151b3a0eb40218d2b1bee46a46c280471bb2021c71080a31c360c648fc87910f1e1b949b092291b8e37a409185030679028e02180311a5637dc8d482e8810f00c46c280d11b39011e0188d851b3a010c6958df72352449c0238e2128b20ba418640478dca1e4437186ef0062010c6ce8df71eda47d402886d9061900c6018804728024df40434047a352011c0184055838a360a023c32702f900c61e3801d2352036c0189085060e046c02393eb0086364c6fc8df31bea))))) (q (q (q (ReplayFast.packedGroup 6 0x63c9d4850502a23f52001d1a506de0ae429d9187009603746c18d8119de35e46be83b71406087c3f8876d1aea1bc437980831f724d64386877d05d210f4001835f03261daa059c2c906de0ae4846853b00f60efc092814b0166084a0a5c2b90a760374098840b14f6062c0a5855302e104e62628c77061d00be039807b1af604e42a3807300f600bc0fa84f503a6392c23c8b92805f04e4039801300f6151c0158d81066a360c6bc83b708a2135c31f838480070d2c1a3800307d613c47dc8d748057012c1df80dd02624e64205812514f64bec1209115245e0ab4337802f0b32052c0158170827301cc03d8d7b0026151c039807b027213d40e98e4b018a360423c8bd103a6360c6bb84b704ad031609780dd2732102c40a9249236a18dc22e8449089a03141bf842e8273004c2a3807300f6022406bc0dd079208a401180d704764a8c0978153077e0dfc670836905be24fc0f9820502e2255c0ea408985e235f2041d18701124a2c46e8f9480e701cc0ff801d03ba020c10580131436267c09e8113849a044a041c1bf003a07740418013143604b400e800509ea074c26b8bd115f604f423a81ac810704e4009407380fa06fc00981c900e6020c105801d030e099c0ed418784160cd410e408381ba4c2c096804500be4e642058417063e4bec20182411f86214c88a819f0556020c96f850307060b4a039c01d03ba004c0e48227066a061c12d83350386060c1db814900e5061e0e281d1030d089e915831e839300740ee81c9066a082c0098045010a4bec10ec1c3027a0edc22882c08393004c06e93f707d600741e581dd035b098407c41138c7e044a080d35f032d01e619a8ff280e714bc0fe90051ffa1bc403c401380260404146849100e600741df82b90a763d54846836f1bde36a46de8a030dc601ec6bd80391fde3b6419c8df2820301cc6d48073002600741df82b90a760404164908d06de37bc0e48a03035a37ca0e4c313211a36f450f8def048a37d2080c07300260be400e407380e6004c080801d077e0ae429d82c9211a0dbc8ba8daa8203004c00e807b1ae501ce009801d077e0ae429d8101051a3d541b78073143e41348a986e3140607241bf8dfe8393007415c8f5506de0efc29d91530dc6280c3a983eb282e007415c908d0686381a039c01d05723d541b7807b051a0efc29d908d00e635f4986826f24ca0c041579241134d0406009810103920ae400e908d05920dbc826905d1bfd072600e83bf057214ec1ed831306de287c8a986e314060dfc700880b1b7d040619a8013003a0efc15c853b002a01ce00e83bf057214ec03d908d059236046be836f05f50056189807b1aea360c0408149211a0edc6be91a500e6089c37881011af2222c0f280151aed022e1f588e8807f0f140458f55073a00fa089c52f06b6290a06cc59906fe0b7c06c808d065e183c0e482ba80830efc0309239222e0c4c13c829e802701040098df702260cb46bd4113808201ec0df404180260104701811320ba3612089c04100f60772020d31d022601ec02041138026044c8798d7c841f0ecc29790070fe6114c3788d7511f619748058d8881170efc1ae836f1ea901060098157043a06e201fc36f1405004e009803f0082022c6fb8da91b9e37cc7f786eb0e6205d2045c041007e004c0458db31bb209c470a4041802600fc7f180411bee08ac6e74041808200fc0458db3041e0afc70d408ba63a00fe009808b1bee36a46e7803f0455022e020808b04a301ec6c2408b808201ec00992a91aed010600980f903ba06fc26f81b90082001418c40138026022c1b08df71b52342c684837f05be0c9c213820f1be609446fd823307d615ec06c88e886c34c746d982bf1c36083c70a82bd8e0a41347f7852305790afe1bf803d057e385422893db096e45cc71142bf876e07f43fb87e10a560afc6e342518b323d52107c37f23c2008484691d508b60942045c01303ba06fc0dc92af21f9004e009808b041e0be603d8d7a841f01ec6b980cd1b09022e009820f1bee36a46f98d0b1af60dfc91591730116377c6fd8dbd02020d82107c01300f60dfc6c08d85211a0be46c191e108b647540108250802707fc0df81b9066a004c09e81bf03ba033629784d71ffd004e108820f03ba48ac105852f019a070c09a83b7002644740c183fb081229fc92940ab876e02aa1bac07b1b0d05d60ba90d086e316fc310940886d7069ca04414b829602f21b1c119015903ee28180fa845708ac0e5831886c30a741b0875b074d0d561aa815686c307f4997435b94563e921aad38501f1074629781fd03a10d4e375834d8e6212c47af81fd2022134c7878ddc867b005c0118525212d0cee7ce88ba80270a7422b83b701020404452838f0e22004c889432d8aae37ba193c2471be9084e73082131ca1095e12b85991b110c76097915a863305d48758a6321a10a8e2cc83bf0d120a8a161c06105d20b0a189c06108c2093a175c2b90a760b341758560861f00741df82b90a760c3427981e522610c3621283f7225d04961df8124860736042ab8dfe83a30edc22b942321d905060e58afa81df0744077814082fb05f49c281b081df4e1407742bf80c2436a151c2a308360e743bf82bf095d0c062a1839085fb4a3c1aa42f78de23db20bdc7870209011e1de804681eb048404280f502f6) (ReplayFast.packedGroup 6 0x2c3a012c00500060094009402787023ea41a8844d088e005c12e85e3115e3f9c12c8331085d00961c08027080e0d447d484d3006e0bd200fc003000a0e04026802d002600940278fa907d63c3c269801f1fde08cc1a9401f803e36c2012c003000a4fec0138013800a000c1df807b07020b241ed802d002600940e984791b02360c6bb8d8909b218e425b8bd106762f62012c003000a0e0403d8f0f09a602ac6c14013800a000c1c084071f5200dc1a884d300f64fec23c83191aed001600e81dd000a01f40098003003a00bc1aa4013800a01f400191cb027a0104117811304150016001807d0026103c06e812d21720b144df80ad01a600145268448800b000c009812d081e0374162800520e63fb47c3804b015a01641738af680270104001804b004a004c105813d04b608c402e81b90c7e0c141be807280bb06d40c281b080270094001804b00820074099805900ba017c036809f002601ce0e180c302ad017e0e9800515fe040c0dc405d8006010400e81a3013e05f202cc003008200740e7809f01dd0096001804b008208bc105813d0462060c31f825b060a0df401281968097012402f801d080e04d485d83571f8644fc8399115055a123c02e845d00964b9c13e830c80970fa47f540419e7a000c4ba801d00820f149c68fc502aa119c8b184af08461a3c0ff811b0ada00ac09181a1000a074c0f6840d05aa2bdc0774041803a0774020800303fe01cc00e804b0d3a016403680031f12134c0ab80b1000a4a92025c003009601ce1be81568097000c4ba925907fa103400181570786338402593830406073c02883d680970184541905504fa03ea020c01d03ba010417281c28083000c4ba813c805f0df48049259279a3e22015c3c508ce277c129401fa21a36da009c15b270a0392001c013003e0f0c06e802f00e6007c1bf82c9000600ac1938df68057004c06e801f078600ac017c3ff084e01cc1bf802f19c24e94804844b08ca104428191730b6e1722015c01300e6007c1bf82c90056000c020804b1c3638546e383d30a31012e0098003003e01cc020837f059200ac02583d323821b8c7a986eb0e6202246e2808d0202379a046c37f059204bc06b84d703a613d40a08dd6811301041bf82c90056012c8e082630dc5012e19a8dc303a2384a020c37f059200ac16f83c319c2037486580410096023470d8e1504b204fc6ec91270dd23dd40428de90332388c2cc832901b2183c14b408581ba432c1e1837f0232012c670808d04b204fc16f833d065608dc05681d322d20a62020c3c306fe0104025c06d07b5010606e90cb02320dfc04684d711220fac7dc80ad089a08dc682403fa4fa0102013c2471c25007e001801f004e0ae41968df6804f007c15c8003002600fc01385990056380c01e80670dd612c426b8dff2026381a01fd05d0005009e00f82b90006308c75481dc803f007c684801f1bde007c04480030026009ca06828d1be600a61e9903a804f022400e83bf0a76000c00f82c906de280c3718013230e031c6f991271b9e04e49148dde803f022400e83bf0a76007c12f85c70889007e05980890a7600741df91870006004c06e82c906de007c1ff940d004e012c07191c120be1b9c1f5877108aa134c2b08371005219642e480f10d1202fc28280bd107e1b4421b910a80530dc40d389790ce2502405785e100521124251824e804f41ec6e8401f81120074164836f077e004c06e80b3000614ec8c380c7004e00fc6ff8085003e3802042c1111bc1007e8a9875323461b8c1f584d326c20b346df92c100c204640428fb91ba202b400b801e807f14ec33086d70ac1009e164836f00c6004c0628dff012a009c01f8e00812b00741df853b00c2432c0cd809506d6158201fc01d077e14ec8a9875323461b8c37483eb09a63dd42b0863506e200fc4bc8362818b296c06240c781ba04c49cc840b14f603ac0c582ed102a18dc7c2831708ba11240bc804b018d031629d830f059a158417587c081670224001853b003a0efc1b99174811302246fb8003065a0226001807301124174701402b8816503401593d5018a0c42015c0dd281a302c0154089877e35241ed40739e7a000a01fd36114663bb201ac82703c100961d980348007004c06e8073077e000c1ff802506fe338447490090a06104401784651eaa01b42e4402f86fe478400b802301ba109c22586e101d2057c4a14025804a01cc03d83bf011214ec15c82c906de02cc17c8072804b000c039801301ba00fc15c8599005e0dfc21388e92012478422587df082224fc31b8024805f01cc01f82b9005d00fe009804b000601cc03d80dd059600fc1bf842711d20b7c80482c923c215ec2258411127e0e8419e933f052a29ba01fc00300e60b2c009940d133e01ec1df808905920dbc0718d791afa35d46c08109007e0a8c14e875b07123622071c04b025e079411d84c5273644c44a98114811301cc017c07b1af601ec0448d84800701cc03d8d7b000601cc03d83bf005e14ec15c82c9211a0dbc059cd77047a35f2017c07300f600bc6c24003805e01cc009807b077e03740018e5b1cb20ae484681391c9e038c1534003802600bc039807b077e094415c908d027202cc00182c881c7012c030805d01070ae429d91870096046404290cb01064d6483f814d05d208e486b905501c6)) (q (ReplayFast.packedGroup 6 0x8bc01281c3210245e437c807903750126072802522f203f2015c18d024e082458240278006009c0ff802580563f140138025066a00140db818307720b640028027036e08041dc802b084e0f0437887d31eda4354028814306da47ec256402b804e00140db815700ae0bdc0db82010e5a00ac0c1811b03420a6c0248a5703b9012608d90850f4203e2015c45320c5009e03d8003000a009419a802b1f8a4be4013402b8006361c014d3a71af9009e00180051b0e08041dc837f201213f47f24025800a000c0148049004e01ec03682ef234a006c6be83751aea0cdc1d984531eda1be44a88d85265611e490f401b804e01b41c0802b077a01842338155004a093c079801a809300a4002800303fe06dc108804907720bbc0ab805303ba1c74100820b0a0201640c1810900ba503c0dc809d010206740b580f880bb079c90480f880b3012438e820b0ada267c18481e7037201fc07c810f02d5014e10882ef02ae001414181b6809f000c6bd404b82362644184403b86fe4022014c1bf00060be2011c12f0476070424b82e123fd00261e0806e8007034400280410012000c6da804d1bf2267ca068e1707a6008c7108ea92126135c1b78e05277a3d42011c0410012000c6da940d1c2e01346fc803d133e37241de939f0dd23dd422983d301ba00ec8f18e250052381421391e120124e9422587df0046005c02d83eb082218dc4578f51090213ec18e84dd0c7a3732014c009000636d4a068e17133e00a201dc0410012000c6da940d1c2e267c1e9837f0075010600281b68067206c37b87d903f5008622884a0801303440028e1d0042010401980031b6a06dc06e804d1bf2012c00492a31196376a025c0031b6a06dc6818e17009a37e408890251c4a505401dd03b1c0900ce0db80031b6a01346fc803d1c3a00840208dc9204e385c07580090196149a010c005048e387200fd1e10042007a017c039021a411a013c3811ea900661c08018804b0ff49b8401fa01247849eb809280373d5403682ef00560ef4030916308ce011c211842911ca18a400f859d0d1a0bf400d811c803f013c1d282e280333d5422d840727f60d447d4909f003217a4264828e801701b47e3900923aa002c0ac87d1267d002e7e391d5084e058c47b4009800a37aa001c02f0012000c0a34009803e0024002932b01a24e746ed4009803e00bc00e81b7037e002400580f909fe009a005c01d036e1b6c1b7837d0139002601781bf003e00740db80090db640dc1b7837d080e055c012813c8013082c085801f005e06fc00e81b7007203e4116820d0dd61b8c37387270dde1bf440d8f6d02ae002c004837d031227ac04d40279eb204f2012c77b2421007e00f8039000a009200fc027000a00bc00f8df9070200e403386eb0e62014c02581a502ea376a013c041003f00ec1dc8027005e00e46938df70702007c025810d04023fbc37586e30dd21f643778f7510363db486a8e0300a20bbc84683311c3613f422885750936314c23e8f83006500ee0178039011e0a841c0801f00be012a013c36f005e009c00f8041000a37e40d284071bb60d44269803a803f00bc01c808f00b20a844ba81a5143e007a02cc02f1bee25d450f81a520823762013c36f005e00e4047804b021a0174150805f1a4a34a469380650dc61b9c37786fd10363db470181d7001a0bbc3c087831c361c24a218243004e14c402c405f811e00bc150852d021a00e44c084d31e1e007e00f828480bb00e40258053008101661f7822480a700e403386e3000a014c1318e1c80a700e403386e30dde00140178df91a5a0bbc3f98e0480970adc0028e1680830014710403788a611440c18fc5038500be99d8341000606dc15e8d2f1c2e00bc0fe905d1c0a4234a0a83bb1c4a021c0c88dc91bd61f849328e1c805f0d04001803926363882013c00900a6026413b809a804b0acc0db401f89b23d340354013876a4bfa002c003000a0e041648013003e01ec01b8d84803f000c002804d005a0e041648013003e013c7d483eb004a36cc7118fef021a00e40fe86eb0dd208d439d8f751eee121410b4025800600141c0801300f60b246c2401f804a007c009800500060e0403d82c903de009c783934f1f01009e1df838107b601b4164802d009a25d42038351005e3ea40138f9d04ba005c06f816f02d23f34060848f1bd20a4c0538b20806f4e746ec4025800a000c1c0801f03a6004c03d82c9005a11e47368975080e00bc72180271ce205240b181ef1695007e009800500060e0416493fb1c29004e001800507020094016804d003e004c02086eb096251141a64013800a000c1df807b0702004c01783db00da0bbc181402f87020b24203909f1eb60d3c1a885e902be1faa00fc00500060efc03d8381004a0b240f781d307b601b400982ef08f2231c017801f04e500be1c0826f080e427c1a8854127b900ae0b98163260500960018005070200b41df83db1e1e134c009806d09de013c7d483fd0056009402693fb005e0f4c03486eb0962404c1a6402f867e36ba012c005000601ec9fd8d81003f001400183bf00f60e041ed806d00260bbc8d2820f1af9004e00f8013000a000c1df838107b601ec164802d009a07bc012802f07d600dc020d127056900de37586e9069a3dd411990871b6100be237838106a2009c7ce81691176) (ReplayFast.packedGroup 6 0xec4038403f86e63aa415c805680470dcc7548015004600fc98c8055077e015c1b9907b006614ec1108373209a0d6401e805d03ca470482f80270082008402186eb0dc60fc41f680dd0106044483b87310eba3d4c503804909a6039c14e93350ac205140fc863506420b1a02ec53b230e0d0489882cd0112134c161805d234500fe01e803f07620c6a01fc03d007e019a044d3b9061e0b3201fc37320f63aa437586e70eba1dc422a916f00ae00dc019800300aa134c1f59363074600fc94280170086012431a83230196289a011c37320f63aa402b80330046000ca06941724ca008400b804321fa429c08587530a2a0152011c037077a00f400a904d004203744cf83ff00460124021939f08a60a7499a86eb0dda129c0fb875d00aa03c423d8016810f01ec018406f802e00a403a8639009a1bac374802109623dd40868265071a01ba03fc381005101f602a80290a5a50fc026803300423c3c086899480ef005c1dd8045077e015419b8065006201dc010804d005200f40ca803318ee40e4021407780ca00c40868077265600a41b983f30ea501de0328031208200ca03ac029009a01ce7f7802080e314040c0406f890227ac2a84069977a2fbc3578bda803b00740db406580f6001a02fc63524ed0006000828680bb000427c405b8002491202cc0011d11015e0008d9c80ab00046cf40538002053a028c0011cfd013e0008e8c80970004743404980023632022c0011b29010e0008d908083000467b4037800233e2019c0011b1d00c60008d708057000475240298002364a013c0011b3500860008d8a802f00046d04015800233d2005c3b50351001e00080a8800b1c4438787310dd22fdc8ac40039b320006000807b000500060008006800700a4000c0150002116c00183bd13be00140054015802e0054018802a8007005c03e4001802a00c401380170002001400180211ce500c600b80010006360c00b8003003207fa013c0031af6005e0138017026a2a2c31a82190029009e002807b036d005e00080051c3a005c9ef80011bea0054010c201077214b47bc87c50f0e4c1c3e7873d04da147410a40178002070a004c009049d002e1bf800b21190006000807b002a151c2488005002e010404b801510021f6c37c8036802f001c91c8635002d001e003813c802f00140db801525b205ec3e2400180fa00040108003006635f2000c0050006361c00a852d0052000c100801709fa42dc3e987db00e223ec3b786f91aee3db484093fb000235d46bd811f09ae010a00bc201002a14b40028547005242342ce806d06fe0eec67083b706620d948c2801700a2016c85d920b1eda0ca433c86f114e6013c19a8785092607c41048bf2803f4fec203838104920d4422682891f99005600a807b004d00560018d85000a000c6c38045005204dc013866b09160e741c9801f02fe03ac27f926500060ee46b98d831af60cd400a859b035200c2022c01f02fe0014001847903a607f410481eb1715009e03e801f03ba001c09e813502fe009c105866b11a207a4095848b08be02949394027800a06dc09a81290cbe2a2c91c81650de200dc0e1401f803e009c0ee807d000e500409e401f803e009a012c28b09a9007e03d8025003e00a600380031b01007e010932b000a000c6788cef040200a40228d7d07760dfc00f8087093e015416e85c50b66139483a404580064e9c6bd402980064cac6bd8021211a00a2013c0f900f6000c6bb40098afe12a42328629049d001e003807b0011003633d84b717b5001e0068007000a000c0138d871af6360c1dc82d6805700140018d871afa35ec1dc852d00ea08047fa400d801a00960018d84800f00340018d85000e00860028020800f009c0048381004a11441dc8003000e35dc05d8f0e804b000c6c1400d800a000c00680271b050036012800900564cac01084510006013c19a800d1b110096004802b2656000c0128d7a805700240108003040200ac2cd81d308f208245cf402b89220084001802b0063000c0188e4c805719ec25b81d308f22f6c09d874125c22f5c5ec86ad1771009622880210012000ca0a91a5066a0ee48448f6c8043000c6c3400d877214d497e830a801301f40128009041600840068049079603e2012c021001a01040ee8121210a234410080450772037423f825501ea050c03b80530de1008601080250385008602083b908a200dc378802b0042433c0d94021800a00ac2488041006e1bd43d783b9029200840ae402b808200ac01bc2012102060a015c041001a234410586f10e5a450c1838ff70361003602581dd00820804015820b00b2003402b81b902ae009401b81c322f6060c08d908502ee03e202cc0410056082c7b686f10e5a450c0c180411eda1bc408d908500a5012e015820b001301049e087c50dde1e1c103810510364354400844f0386055c0a18679001100ae025802b0082080402c81d9036600948bc81da80b3012c9a0802504b60162025c02b03ba07a49a0804b00b211440e1405980820ee402986f101f23db400692fe80a71cb4020922701f100ae015807100810126020817f077200940e18451216a06fc06d8354805703e402481e3045e00940158053037d00ae070804104020014228802b08e20862029c335008214b410083b905e6070a024c183008214b410083b90092))) (q (q (ReplayFast.packedGroup 6 0x26643718635250248e402440118082002c0008057001a01542968009004e1054010803921fa266437586e30c6a1cc491c80490ef24a02000c0650062000c00080110052103c00c40018016015c0098007002200a4296840f070200844c084d31e1e0002009c00d00a90046006805500220024009802680330194018810d0041004e1da82d7000500361f58041000e0034008802d04d600a2008c00b00ad003602083eb00160efc00a8057006e005c0068003080e102c20483fb0052008453f84d70626287c7a8400d8016015c0048027210e1eb437691c100e9002e0038011001a00a4020803d0026010c0048027001600cc00a8037066a015400c80170a6a40e4001865f014648e409880490522008200cc0550082004c11f80428027004c004802680270064417839d08ba117c009938b073600dc8ff4013800e00644178011089e004c0068029066a002c6ee80d51bb500660038011000e004c00680290006005c0d5805480270034014800b0b361984020803303ca31dc9488569004220bc26987050005002e0048013000e0044001817f03a6002c2cd802700aa072c22883b511e64bfa005c0190016005a00cc00700220152009c007001200340148335003220bc2278011004e004c02a40198086001c00c80410562003401484dd003e000c32f801b2472077c00e92c0803f137483b801d86e65054022401b8cbe517499440198022005c02a800b8012002c013401180820ae4006908d0052008c0224009802200a400c80650062001c00482b9004642340224009803201940188009003600844cf83d322a61ba47ba86e70ee20124229803d000e0374011804506fe5054213803b274a005c22587df07d6104407b88af069211f42408f510fa2148c31a86a100d1006e004801900ca00c408683f3000e454c934904d0dd20dbc0228f7524b60b2402a80171f8a01242299111090a06f200cc01900ca00c44cf80110012015c014801b0eee1bb4039401b89ae3fa401040198092001c00c807b0062015c0048107002200a401e806b0dce1dc406e84d72116498c7a8836f0116011200cc0570042002400880cd005100460038087000e003400383410012004402b8381005a01ba008c0070012005402b805500360bbc024845307a614b4022833707624bac3a686e30e623d9c03540098082004402b80030012001c88f8043281a006401080290216422c152836f22e60152008c00308b600249e99265023e04c40088183003a082c01f81b88023000c004845b27a6197c8ef83bd0b3605b40af8fb10da50026001804100223cf401283bd08b60024255815f008d00260258f3d06de00940048635003e032403f805b2115007e01293c30069004679e80250022116c031801f03e204dc023c48b0c6a006401ac02b24ed007e79e8009077a116c00f816302d212ac21a922e803f24641de83db0922206410d87b70f66213c38c801f0e8e26ec484890305fe011c44a8167006a09ec4864047816e014a01ac061119a057c48b885b0172287c067401f80c2116c248922302b2057c0b3848b27b224644998909121a1aa401a40099e7a0ef422d824f0012150402383db00da15dc91184a902be007a023c04d008e3cf41de845b049e002416d84430a5600940088063009e09a40f882a902da0f640158999182230242bc8c32809b011c22d8009004a3ebc0af802b00be122a023c0191e79002679e8011008e0ef422d8009049e01342a285b3009619bc027c431069d01361de8279009710c484f4047877a4792015c03d0051007e22d83bd13be007a012c01100ad007e7ad83df218d004679e83bd08b6277c00f801124ca116c0128ded008e013a012cf3d24ca0094199801100560ae40258059053a269a025cf3d24ca009419980110056116c023c0470192122a023c2c90572057c0b68faf086e2412015c02b00960c8c49d829d02da263200fc281003d00961de80a1029a0c5491140119e7a15ac93283bd08b6277c00a940d059e004400f802500b2014401f8dec804b02d406488ed1f1e058200fc2cf002a0ef422d824f004a09fa008c45b13be018408f8a3e801b003402080270022000c023828d133e015400f8020808f012421c80668023003401383bd008200dc00a93c308b6499401080430022012414e803f00aa502c15c8117134d00fe01c85a0802301841a28046801b004400689750005003600683bf00aa4cac019800b00ed00360388011007e11840018061092201541c0932b23c600cc0e98017035e003201fc037002a004403090650a7601541a28003007e0134010403f8082007e0869041265600ca008c011000601740218037002a12441c0804d2656101c00f803f0592008401981d306a23ea42e085c508ba01540e5822d22120d9c3498509090e2e3400b80450aba4982008c01108720152038c2b91c590046020805d008601241da801080bb0174024806780ca00c402a804d2656008401980ff20810176033805d010d019e168853b05720efc832803303a6072c478405d877e0ae429d918700ba0054001866b19bd017616883d30066017400b866120fa462a02ec2d100664db43748f750a760ae4519863520fa1582020c065006100fe203832506a100be01e845307e6071c040802f1142026c24c80b704ea088a006c1cb0019008e011803f00aa) (ReplayFast.packedGroup 3 0x3dd40098045283a00a41e99413010a0152006c00b00ae14bc03280310012009c0038001236e000c00680211fde1b8c503804506fe004403280310016015c3e68fee801b002c00091b700060034004802708a20194018805724f2004c019802b03990036004802708a2002c02b852f00ca00c41e9800d0042004c014802b0f9a01aa009c009004e002c02b800700020dec7f6804509a6092a006c06500620f4c024869d0016015c0048027000e3fbc3718a07008a0dfc0068011805200b403e400d9fde1ba47ba86e70dfa1b8c7a986ed005e01e2000c00100820034004800b00ae009c02a852d002200a401583352382)) (q (ReplayFast.packedGroup 2 0x1292002c00700860194018800b00ae002401380011ff201240658457053a004c00280ed0056003c894806a800f002c02b852f00ca00c40008007000604dc88b9311091218d4227854d0f9e1bb404880210026470401440078016015c00680170a5e01940188009004e001c228900b04ca1f143e58021140e) (q (ReplayFast.packedGroup 1 0x1c021800b00ae14bc0328031002a00dc0008005004200e425286eb0962002401481cd224200ca004c00b00ae0194018852f000e010c00280210f9a) (ReplayFast.packedGroup 0 0xb0002000c003804300ae01944db80308003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30598 : (runProg 6 (evenMask 217) (s30598,get4 s30598 0) p30598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h24 h38 h52 h56 h68 h71 h72 h80 h85 h102 h108 h112
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1158 24),Z4588,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2148,(R (R Z5439 u22 22) u56 56),Z2148,Z2148⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6851 u4 4) u68 68),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4172,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1403 27),(R Z4716 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),(R Z5643 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3234,(R Z7057 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z677,Z4312,Z677,Z677⟩,⟨(R u27 Z1565 27),Z5085,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2600 52),(R (R Z5966 u4 4) u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3432,Z7526,Z3432,Z3432⟩⟩,⟨⟨Z898,Z4458,Z898,Z898⟩,⟨(R u108 Z1855 108),Z5298,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2841,(R (R Z6725 u4 4) u68 68),Z2841,Z2841⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4072,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4624 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2195 u44 44),(R Z5473 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z6881 u4 4) u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z498,Z4210,Z498,Z498⟩,⟨Z1470,(R Z4945 u112 112),Z1470,Z1470⟩,⟨Z2406,Z5716,Z2406,Z2406⟩,⟨Z3267,(R Z7165 u71 71),Z3267,Z3267⟩⟩,⟨⟨Z702,(R Z4350 u22 22),Z702,Z702⟩,⟨(R u24 Z1617 24),Z5116,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 Z2662 52),(R (R Z6009 u4 4) u68 68),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3488,Z7754,Z3488,Z3488⟩⟩,⟨⟨Z929,Z4492,Z929,Z929⟩,⟨(R u101 Z1903 101),Z5337,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2909 u88 88),(R (R (R Z6747 u4 4) u68 68) u71 71),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,(R Z4656 u112 112),Z1353,Z1353⟩,⟨(R u108 Z2265 108),Z5516,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3179,Z6926,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z554 91),Z4248,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,Z4999,Z1513,Z1513⟩,⟨(R (R Z2460 u16 16) u44 44),Z5780,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3301,Z7248,Z3301,Z3301⟩⟩,⟨⟨Z722,Z4384,Z722,Z722⟩,⟨Z1712,(R Z5183 u56 56),Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z6100,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩,⟨⟨(R u91 Z980 91),Z4524,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1995 101),Z5377,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2940 121),(R (R Z6771 u4 4) u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4136,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1385 91),Z4684,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z5578,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3199,Z7004,Z3199,Z3199⟩⟩,⟨⟨Z618,Z4282,Z618,Z618⟩,⟨Z1541,Z5054,Z1541,Z1541⟩,⟨Z2566,(R Z5852 u112 112),Z2566,Z2566⟩,⟨Z3341,Z7347,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z806 80),Z4424,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1800,(R Z5231 u56 56),Z1800,Z1800⟩,⟨(R Z2800 u102 102),Z6548,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3614⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4556,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z5405,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),(R (R Z6830 u4 4) u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4600,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2155 108),(R (R Z5450 u22 22) u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3075 u44 44),(R (R Z6857 u4 4) u68 68),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u65 Z443 65),Z4180,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1423 91),Z4724,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z5666,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3245,(R Z7067 u71 71),Z3245,Z3245⟩⟩,⟨⟨Z681,(R Z4322 u22 22),Z681,Z681⟩,⟨(R u27 Z1572 27),(R Z5090 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2641 u116 116),(R (R Z5990 u4 4) u68 68),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3439,Z7688,Z3439,Z3439⟩⟩,⟨⟨(R Z908 u22 22),Z4466,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1882 37),Z5310,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2853,(R (R Z6730 u4 4) u68 68),Z2853,Z2853⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4632,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),(R (R Z5481 u22 22) u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3142 121),(R Z6900 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z506,Z4218,Z506,Z506⟩,⟨(R Z1495 u85 85),(R (R Z4962 u22 22) u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2429 u112 112),(R Z5743 u56 56),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3274,Z7177,Z3274,Z3274⟩⟩,⟨⟨Z706,(R (R Z4356 u22 22) u56 56),Z706,Z706⟩,⟨(R u80 Z1642 80),Z5133,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z6019 u4 4) u68 68),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3496,Z7766,Z3496,Z3496⟩⟩,⟨⟨Z933,(R Z4500 u56 56),Z933,Z933⟩,⟨(R u37 Z1960 37),Z5349,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2917 57),(R (R Z6754 u4 4) u68 68),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1357,(R Z4662 u112 112),Z1357,Z1357⟩,⟨(R (R u108 Z2272 108) u112 112),Z5526,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3183,Z6953,Z3183,Z3183⟩⟩,⟨⟨Z560,(R Z4256 u22 22),Z560,Z560⟩,⟨Z1527,Z5020,Z1527,Z1527⟩,⟨(R u121 Z2519 121),Z5787,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3311 u112 112),Z7255,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z739,(R Z4394 u112 112),Z739,Z739⟩,⟨(R Z1734 u38 38),Z5190,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6191,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3572⟩,⟨⟨(R u52 Z993 52),Z4532,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z2016,(R Z5383 u112 112),Z2016,Z2016⟩,⟨(R u121 Z2945 121),(R (R Z6777 u4 4) u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4144,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1390 91),Z4692,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z5589,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3203,Z7015,Z3203,Z3203⟩⟩,⟨⟨(R Z640 u5 5),Z4290,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1545,Z5065,Z1545,Z1545⟩,⟨Z2584,(R Z5863 u56 56),Z2584,Z2584⟩,⟨Z3376,Z7361,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4432,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1814,Z5244,Z1814,Z1814⟩,⟨(R Z2805 u102 102),Z6564,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3619⟩,⟨⟨Z1141,(R Z4564 u112 112),Z1141,Z1141⟩,⟨Z2112,(R Z5412 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2977 121),(R (R Z6836 u4 4) u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4054,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1206 24),(R Z4608 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2159 108),(R (R Z5460 u22 22) u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z3100 u116 116),(R (R Z6862 u4 4) u68 68),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z471,Z4190,Z471,Z471⟩,⟨(R u91 Z1427 91),Z4732,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R Z5688 u112 112),Z2382,Z2382⟩,⟨Z3257,(R Z7129 u71 71),Z3257,Z3257⟩⟩,⟨⟨Z691,(R Z4332 u22 22),Z691,Z691⟩,⟨(R u91 Z1586 91),(R (R Z5095 u22 22) u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,(R (R Z5995 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3447,Z7699,Z3447,Z3447⟩⟩,⟨⟨Z918,Z4474,Z918,Z918⟩,⟨(R u101 Z1894 101),(R (R Z5320 u22 22) u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2857,(R (R (R Z6737 u4 4) u68 68) u71 71),Z2857,Z2857⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1329,Z4640,Z1329,Z1329⟩,⟨(R u108 Z2251 108),(R (R Z5489 u22 22) u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3150 121),Z6907,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z510,(R Z4228 u112 112),Z510,Z510⟩,⟨Z1500,Z4980,Z1500,Z1500⟩,⟨(R Z2433 u112 112),(R Z5771 u112 112),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3283,Z7185,Z3283,Z3283⟩⟩,⟨⟨(R u80 Z710 80),(R Z4364 u22 22),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1654 u88 88),(R Z5153 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u37 Z2712 37),(R (R Z6026 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3524,Z7782,Z3524,Z3524⟩⟩,⟨⟨(R u27 Z941 27),Z4508,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),Z5358,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,⟨(R u27 Z1377 27),(R Z4668 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),(R Z5538 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3188,Z6983,Z3188,Z3188⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4266,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1532,Z5034,Z1532,Z1532⟩,⟨Z2537,(R Z5828 u56 56),Z2537,Z2537⟩,⟨(R Z3315 u112 112),Z7269,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R u80 Z751 80),Z4402,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1759 u102 102),(R Z5201 u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6256,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3579⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z4540 u56 56),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5397 u112 112),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R (R Z6797 u4 4) u68 68),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3818⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4154,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u27 Z1395 27),Z4700,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2339,Z5593,Z2339,Z2339⟩,⟨Z3207,Z7028,Z3207,Z3207⟩⟩,⟨⟨Z647,(R Z4298 u56 56),Z647,Z647⟩,⟨Z1550,Z5075,Z1550,Z1550⟩,⟨(R Z2588 u116 116),(R (R Z5956 u4 4) u68 68),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3384,Z7372,Z3384,Z3384⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4442 u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1819,(R Z5251 u112 112),Z1819,Z1819⟩,⟨(R Z2829 u56 56),(R (R (R Z6713 u4 4) u68 68) u71 71),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3635⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z4572,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2134,(R Z5421 u22 22),Z2134,Z2134⟩,⟨(R u121 Z2981 121),(R (R Z6840 u4 4) u68 68),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4062 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4616,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2168,(R (R Z5466 u22 22) u112 112),Z2168,Z2168⟩,⟨(R u57 Z3112 57),(R (R Z6873 u4 4) u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z481,Z4198,Z481,Z481⟩,⟨Z1446,(R Z4930 u112 112),Z1446,Z1446⟩,⟨Z2391,Z5700,Z2391,Z2391⟩,⟨Z3262,(R Z7136 u71 71),Z3262,Z3262⟩⟩,⟨⟨(R u80 Z698 80),(R (R Z4342 u22 22) u112 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1596 91),Z5106,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2655 52),(R (R Z6005 u4 4) u68 68),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3460,Z7740,Z3460,Z3460⟩⟩,⟨⟨Z924,Z4482,Z924,Z924⟩,⟨(R u101 Z1898 101),Z5328,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2893,(R (R (R Z6742 u4 4) u68 68) u71 71),Z2893,Z2893⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4096 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1347,Z4648,Z1347,Z1347⟩,⟨(R u108 Z2258 108),(R (R Z5493 u22 22) u112 112),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3172,Z6921,Z3172,Z3172⟩⟩,⟨⟨(R u27 Z522 27),(R Z4238 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1506,Z4993,Z1506,Z1506⟩,⟨Z2443,(R Z5775 u56 56),Z2443,Z2443⟩,⟨Z3294,Z7207,Z3294,Z3294⟩⟩,⟨⟨Z714,Z4372,Z714,Z714⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5173 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6062,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3548,Z7805,Z3548,Z3548⟩⟩,⟨⟨(R u91 Z967 91),Z4516,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1974 37),(R Z5366 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),(R (R Z6765 u4 4) u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1381 91),Z4676,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2296 37),Z5548,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3195,Z6996,Z3195,Z3195⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4274,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1537,Z5042,Z1537,Z1537⟩,⟨(R u52 Z2554 52),(R (R Z5847 u56 56) u112 112),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3326,Z7282,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z760 80),Z4412,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1765,Z5206,Z1765,Z1765⟩,⟨Z2790,Z6496,Z2790,Z2790⟩,Z3595⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4548,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u72 Z2056 72),(R Z5401 u112 112),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2953 57),(R (R Z6803 u4 4) u68 68),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3824⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4164 u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1399 27),Z4708,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z5616,Z2348,Z2348⟩,⟨Z3211,(R Z7037 u71 71),Z3211,Z3211⟩⟩,⟨⟨Z669,Z4304,Z669,Z669⟩,⟨(R u27 Z1558 27),(R Z5081 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2592,(R (R (R Z5960 u4 4) u68 68) u71 71),Z2592,Z2592⟩,⟨Z3390,Z7512,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z866 65),Z4450,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5276,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2837,(R (R Z6720 u4 4) u68 68),Z2837,Z2837⟩,Z3642⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),Z4580,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2140 u44 44),(R Z5431 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6846 u4 4) u68 68),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1164 21),(R Z4594 u112 112),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2150,(R Z5441 u22 22),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6853 u4 4) u68 68),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4174 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1404 27),(R Z4718 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,Z5644,Z2365,Z2365⟩,⟨Z3236,(R Z7058 u71 71),Z3236,Z3236⟩⟩,⟨⟨Z678,(R Z4314 u22 22),Z678,Z678⟩,⟨(R u27 Z1566 27),Z5086,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2632,(R (R Z5968 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3433,Z7540,Z3433,Z3433⟩⟩,⟨⟨(R Z904 u22 22),Z4460,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5300,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2842,(R (R Z6726 u4 4) u68 68),Z2842,Z2842⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4626,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),(R (R Z5474 u22 22) u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3136 121),(R (R Z6882 u4 4) u68 68),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨Z1476,Z4947,Z1476,Z1476⟩,⟨Z2420,(R Z5735 u112 112),Z2420,Z2420⟩,⟨Z3268,(R Z7166 u71 71),Z3268,Z3268⟩⟩,⟨⟨Z703,(R Z4352 u22 22),Z703,Z703⟩,⟨(R u24 Z1621 24),Z5122,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2663 52),(R (R Z6011 u4 4) u68 68),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3489,Z7756,Z3489,Z3489⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨(R (R u101 Z1904 101) u102 102),Z5340,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6748 u4 4) u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4106 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1354,(R (R Z4658 u56 56) u112 112),Z1354,Z1354⟩,⟨(R u108 Z2269 108),(R Z5517 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,Z6929,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z555 91),Z4250,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1516,Z5000,Z1516,Z1516⟩,⟨(R (R Z2461 u16 16) u44 44),Z5782,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3303,Z7249,Z3303,Z3303⟩⟩,⟨⟨Z724,Z4386,Z724,Z724⟩,⟨Z1726,Z5184,Z1726,Z1726⟩,⟨(R u101 Z2740 101),(R Z6138 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3566⟩,⟨⟨(R u91 Z982 91),(R Z4526 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1996 101),(R Z5378 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2941 121),(R (R Z6773 u4 4) u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3799⟩⟩,⟨⟨⟨Z247,Z4138,Z247,Z247⟩,⟨(R u91 Z1387 91),Z4686,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z5579,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3200,Z7008,Z3200,Z3200⟩⟩,⟨⟨Z621,Z4284,Z621,Z621⟩,⟨Z1542,Z5057,Z1542,Z1542⟩,⟨Z2573,Z5854,Z2573,Z2573⟩,⟨Z3372,Z7348,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4426,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1811,Z5235,Z1811,Z1811⟩,⟨(R Z2802 u102 102),Z6552,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3615⟩,⟨⟨Z1138,Z4558,Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z5406,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),(R (R Z6831 u4 4) u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3890,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4602,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2156 108),(R Z5452 u22 22),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u108 Z3090 108),(R (R Z6858 u4 4) u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4182,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),Z4726,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z5671,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3246,(R Z7118 u71 71),Z3246,Z3246⟩⟩,⟨⟨Z688,(R Z4324 u22 22),Z688,Z688⟩,⟨(R u91 Z1580 91),(R Z5091 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2642 u116 116),(R (R Z5992 u4 4) u68 68),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3441,Z7691,Z3441,Z3441⟩⟩,⟨⟨(R Z909 u22 22),Z4468,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1883 37),(R Z5313 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2854,(R (R (R Z6731 u4 4) u68 68) u71 71),Z2854,Z2854⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,(R Z4634 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2205 108),(R (R Z5484 u22 22) u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3143 121),Z6901,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z507,Z4220,Z507,Z507⟩,⟨Z1496,Z4967,Z1496,Z1496⟩,⟨(R Z2430 u112 112),(R Z5757 u56 56),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3276,Z7178,Z3276,Z3276⟩⟩,⟨⟨Z707,(R Z4358 u22 22),Z707,Z707⟩,⟨(R u80 Z1644 80),Z5135,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2700,(R (R Z6020 u4 4) u68 68),Z2700,Z2700⟩,⟨Z3517,Z7770,Z3517,Z3517⟩⟩,⟨⟨Z934,Z4502,Z934,Z934⟩,⟨(R u37 Z1961 37),Z5353,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2924 57),(R (R Z6755 u4 4) u68 68),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R Z4664 u112 112),Z1358,Z1358⟩,⟨(R (R u108 Z2274 108) u112 112),Z5527,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3184,Z6956,Z3184,Z3184⟩⟩,⟨⟨Z565,Z4258,Z565,Z565⟩,⟨Z1528,Z5027,Z1528,Z1528⟩,⟨(R u121 Z2525 121),Z5788,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3312,Z7256,Z3312,Z3312⟩⟩,⟨⟨(R Z745 u16 16),(R Z4396 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1735 u38 38),(R Z5193 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6196,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3574⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),Z4534,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5386 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2946,(R (R Z6778 u4 4) u68 68),Z2946,Z2946⟩,Z3814⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4148,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1391 91),(R Z4694 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z5590,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3204,Z7022,Z3204,Z3204⟩⟩,⟨⟨(R Z642 u5 5),Z4292,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1546,(R Z5066 u112 112),Z1546,Z1546⟩,⟨Z2585,(R Z5865 u56 56),Z2585,Z2585⟩,⟨Z3378,Z7362,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z815 80),Z4434,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1815,Z5245,Z1815,Z1815⟩,⟨Z2806,Z6570,Z2806,Z2806⟩,Z3620⟩,⟨⟨(R (R Z1142 u85 85) u88 88),Z4566,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2117,(R Z5413 u56 56),Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R (R Z6837 u4 4) u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4056,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4610,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2160,(R Z5461 u22 22),Z2160,Z2160⟩,⟨Z3105,(R (R Z6869 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨Z472,Z4192,Z472,Z472⟩,⟨(R u91 Z1428 91),Z4909,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2385,Z5693,Z2385,Z2385⟩,⟨Z3258,(R Z7131 u71 71),Z3258,Z3258⟩⟩,⟨⟨(R Z694 u16 16),(R Z4334 u22 22),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1590 91),(R Z5100 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2649 52),(R (R Z5996 u4 4) u68 68),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3449,Z7735,Z3449,Z3449⟩⟩,⟨⟨Z920,Z4476,Z920,Z920⟩,⟨(R u101 Z1895 101),(R Z5321 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2858,(R (R (R Z6738 u4 4) u68 68) u71 71),Z2858,Z2858⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1330,Z4642,Z1330,Z1330⟩,⟨(R u108 Z2252 108),(R (R (R Z5490 u22 22) u56 56) u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3155,Z6909,Z3155,Z3155⟩⟩,⟨⟨Z511,Z4230,Z511,Z511⟩,⟨Z1501,(R Z4984 u112 112),Z1501,Z1501⟩,⟨Z2434,(R Z5772 u112 112),Z2434,Z2434⟩,⟨(R Z3286 u56 56),Z7187,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4366 u22 22),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1659,Z5156,Z1659,Z1659⟩,⟨(R u37 Z2714 37),Z6036,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3525,Z7786,Z3525,Z3525⟩⟩,⟨⟨(R u27 Z945 27),Z4510,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1971 37),(R Z5359 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),(R (R Z6761 u4 4) u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1378 91),(R Z4670 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),(R Z5544 u112 112),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3192,Z6986,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4268,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1534,(R (R Z5038 u56 56) u112 112),Z1534,Z1534⟩,⟨Z2541,(R Z5840 u112 112),Z2541,Z2541⟩,⟨(R Z3316 u112 112),Z7278,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4406 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1760 u102 102),Z5202,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2780,Z6262,Z2780,Z2780⟩,Z3589⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z4542,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5398 u112 112),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R (R Z6798 u4 4) u68 68),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4156,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),Z4702,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z5595,Z2341,Z2341⟩,⟨Z3208,Z7029,Z3208,Z3208⟩⟩,⟨⟨Z665,(R Z4299 u56 56),Z665,Z665⟩,⟨Z1551,Z5076,Z1551,Z1551⟩,⟨(R Z2589 u116 116),(R (R (R Z5957 u4 4) u68 68) u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3385,Z7374,Z3385,Z3385⟩⟩,⟨⟨Z830,(R Z4444 u112 112),Z830,Z830⟩,⟨(R u52 Z1821 52),Z5253,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2830 u56 56),(R (R Z6714 u4 4) u68 68),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3637⟩,⟨⟨(R Z1146 u85 85),(R Z4574 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2135,(R (R Z5424 u22 22) u112 112),Z2135,Z2135⟩,⟨(R u121 Z2982 121),(R (R Z6842 u4 4) u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,Z4618,Z1254,Z1254⟩,⟨Z2170,(R (R Z5469 u22 22) u56 56),Z2170,Z2170⟩,⟨(R u57 Z3117 57),(R (R Z6875 u4 4) u68 68),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z484,Z4200,Z484,Z484⟩,⟨Z1447,Z4934,Z1447,Z1447⟩,⟨Z2392,Z5705,Z2392,Z2392⟩,⟨Z3263,(R Z7137 u71 71),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z699 80),(R (R Z4344 u22 22) u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1597 91),(R Z5108 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2656 52),(R (R Z6006 u4 4) u68 68),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3462,Z7742,Z3462,Z3462⟩⟩,⟨⟨Z925,(R Z4486 u112 112),Z925,Z925⟩,⟨(R u101 Z1899 101),(R Z5333 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2899,(R (R (R Z6743 u4 4) u68 68) u71 71),Z2899,Z2899⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4098,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,(R Z4650 u112 112),Z1350,Z1350⟩,⟨(R u108 Z2259 108),(R Z5498 u22 22),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3173,Z6922,Z3173,Z3173⟩⟩,⟨⟨(R u27 Z531 27),Z4242,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,Z4994,Z1507,Z1507⟩,⟨Z2449,Z5776,Z2449,Z2449⟩,⟨Z3295,Z7209,Z3295,Z3295⟩⟩,⟨⟨Z715,Z4374,Z715,Z715⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5177 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),Z6064,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3550,Z7809,Z3550,Z3550⟩⟩,⟨⟨(R u91 Z970 91),Z4518,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1985 101),(R Z5369 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2936 121),(R (R Z6768 u4 4) u68 68),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4130 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1382 91),(R Z4678 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z5550,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3196,Z6998,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z603 80),Z4276,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1538,(R Z5047 u56 56),Z1538,Z1538⟩,⟨(R u52 Z2555 52),(R (R Z5849 u56 56) u112 112),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3331,Z7309,Z3331,Z3331⟩⟩,⟨⟨(R Z776 u71 71),Z4414,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1773,(R Z5214 u22 22),Z1773,Z1773⟩,⟨Z2792,Z6536,Z2792,Z2792⟩,Z3598⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4550,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2058 u102 102) u112 112),(R Z5402 u112 112),(R (R Z2058 u102 102) u112 112),(R (R Z2058 u102 102) u112 112)⟩,⟨(R u57 Z2954 57),(R (R Z6804 u4 4) u68 68),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u80 (R u72 Z394 72) 80),Z4166,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1400 27),(R Z4710 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2350 u38 38),Z5630,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3219,(R Z7043 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z670,Z4306,Z670,Z670⟩,⟨(R u27 Z1559 27),Z5082,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2593 u116 116),(R (R Z5962 u4 4) u68 68),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3413,Z7513,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z872 65),Z4452,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1845,(R Z5293 u112 112),Z1845,Z1845⟩,⟨Z2838,(R (R Z6721 u4 4) u68 68),Z2838,Z2838⟩,Z3644⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z4582,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u108 Z2144 108),(R Z5432 u22 22),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6847 u4 4) u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z4596 u112 112),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2152,(R Z5443 u22 22),Z2152,Z2152⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6854 u4 4) u68 68),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1421 91),(R Z4720 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z5645,Z2374,Z2374⟩,⟨Z3239,(R Z7062 u71 71),Z3239,Z3239⟩⟩,⟨⟨Z679,(R Z4318 u22 22),Z679,Z679⟩,⟨(R u27 Z1570 27),(R Z5088 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2633,(R (R Z5974 u4 4) u68 68),Z2633,Z2633⟩,⟨Z3434,Z7541,Z3434,Z3434⟩⟩,⟨⟨(R Z905 u22 22),Z4462,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 Z1879 37),Z5304,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2849,(R (R Z6728 u4 4) u68 68),Z2849,Z2849⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4628,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2198 108),(R (R Z5477 u22 22) u56 56),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),(R (R Z6883 u4 4) u68 68),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z504,Z4214,Z504,Z504⟩,⟨Z1483,(R Z4948 u56 56),Z1483,Z1483⟩,⟨Z2425,(R Z5736 u112 112),Z2425,Z2425⟩,⟨Z3270,(R Z7172 u71 71),Z3270,Z3270⟩⟩,⟨⟨Z704,(R (R Z4354 u22 22) u56 56),Z704,Z704⟩,⟨(R Z1629 u16 16),Z5128,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2667 52),(R (R Z6017 u4 4) u68 68),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3491,Z7758,Z3491,Z3491⟩⟩,⟨⟨Z931,Z4496,Z931,Z931⟩,⟨Z1958,Z5347,Z1958,Z1958⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6750 u4 4) u68 68),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,(R (R Z4659 u56 56) u112 112),Z1355,Z1355⟩,⟨(R (R u108 Z2270 108) u112 112),Z5519,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3181,Z6931,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z557 91),Z4252,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,Z5003,Z1519,Z1519⟩,⟨(R u57 Z2490 57),(R Z5783 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3305,Z7251,Z3305,Z3305⟩⟩,⟨⟨Z737,Z4388,Z737,Z737⟩,⟨Z1728,Z5185,Z1728,Z1728⟩,⟨(R Z2748 u85 85),(R Z6162 u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3569⟩,⟨⟨Z985,(R Z4528 u112 112),Z985,Z985⟩,⟨(R u101 Z1998 101),Z5379,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2942 121),(R (R Z6774 u4 4) u68 68),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4140,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1388 91),Z4688,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R Z5582 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3201,Z7010,Z3201,Z3201⟩⟩,⟨⟨Z628,(R Z4286 u112 112),Z628,Z628⟩,⟨Z1543,Z5060,Z1543,Z1543⟩,⟨Z2574,(R Z5857 u56 56),Z2574,Z2574⟩,⟨Z3373,Z7354,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z809 80),Z4428,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1812,(R Z5240 u112 112),Z1812,Z1812⟩,⟨(R Z2803 u102 102),Z6558,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3616⟩,⟨⟨Z1139,Z4560,Z1139,Z1139⟩,⟨(R u121 Z2106 121),(R Z5408 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R Z6833 u4 4) u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4050,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4604,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u108 Z2157 108),(R Z5454 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3094 108),(R (R Z6860 u4 4) u68 68),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z455,Z4184,Z455,Z455⟩,⟨(R u91 Z1425 91),Z4728,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2380 u102 102),Z5674,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3247,(R Z7126 u71 71),Z3247,Z3247⟩⟩,⟨⟨Z689,(R Z4326 u22 22),Z689,Z689⟩,⟨(R u91 Z1584 91),(R Z5092 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2644 u116 116),(R (R Z5993 u4 4) u68 68),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3443,Z7695,Z3443,Z3443⟩⟩,⟨⟨Z910,Z4470,Z910,Z910⟩,⟨(R u37 Z1885 37),(R Z5314 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2855,(R (R (R Z6732 u4 4) u68 68) u71 71),Z2855,Z2855⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1324,(R Z4636 u56 56),Z1324,Z1324⟩,⟨Z2207,(R Z5487 u22 22),Z2207,Z2207⟩,⟨(R u121 Z3144 121),Z6903,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z508,Z4224,Z508,Z508⟩,⟨(R Z1498 u85 85),(R Z4975 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2431 u112 112),Z5760,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3277,Z7180,Z3277,Z3277⟩⟩,⟨⟨(R u80 Z708 80),(R Z4360 u22 22),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1648 80),Z5136,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u37 Z2703 37),(R (R Z6022 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3519,Z7771,Z3519,Z3519⟩⟩,⟨⟨Z935,Z4504,Z935,Z935⟩,⟨(R u37 Z1962 37),(R Z5356 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),(R (R Z6756 u4 4) u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1365 27),(R Z4666 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5528 u56 56),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3186,Z6958,Z3186,Z3186⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4262,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1530,(R Z5029 u112 112),Z1530,Z1530⟩,⟨(R u121 Z2529 121),(R (R Z5798 u56 56) u112 112),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3313 u112 112),Z7257,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R Z747 u16 16),Z4398,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1737 u38 38),Z5195,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6251,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3575⟩,⟨⟨(R u52 (R u24 Z1007 24) 52),Z4536,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5388,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),(R (R Z6795 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3816⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4150,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1393 91),(R Z4696 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,(R Z5591 u112 112),Z2325,Z2325⟩,⟨Z3205,Z7024,Z3205,Z3205⟩⟩,⟨⟨(R Z643 u5 5),Z4294,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1547,Z5070,Z1547,Z1547⟩,⟨Z2586,Z5866,Z2586,Z2586⟩,⟨Z3380,Z7369,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4436,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1817,Z5248,Z1817,Z1817⟩,⟨Z2824,Z6606,Z2824,Z2824⟩,Z3632⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z4568,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2122,(R Z5414 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2979 121),(R (R Z6838 u4 4) u68 68),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4612,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2161,(R Z5462 u22 22),Z2161,Z2161⟩,⟨(R u57 Z3106 57),(R (R Z6871 u4 4) u68 68),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z475,(R Z4194 u22 22),Z475,Z475⟩,⟨(R u91 Z1429 91),Z4910,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z5695,Z2388,Z2388⟩,⟨Z3259,(R Z7134 u71 71),Z3259,Z3259⟩⟩,⟨⟨(R Z695 u16 16),(R Z4336 u22 22),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1591 91),Z5102,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2650 52),(R (R Z5998 u4 4) u68 68),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3454,Z7736,Z3454,Z3454⟩⟩,⟨⟨Z921,Z4478,Z921,Z921⟩,⟨(R u101 Z1896 101),(R (R Z5323 u22 22) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2887,(R (R (R Z6739 u4 4) u68 68) u71 71),Z2887,Z2887⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1331,Z4644,Z1331,Z1331⟩,⟨(R u108 Z2253 108),(R (R Z5491 u22 22) u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3158,Z6911,Z3158,Z3158⟩⟩,⟨⟨Z512,Z4232,Z512,Z512⟩,⟨Z1503,Z4986,Z1503,Z1503⟩,⟨Z2437,(R Z5773 u112 112),Z2437,Z2437⟩,⟨Z3291,Z7204,Z3291,Z3291⟩⟩,⟨⟨(R u80 Z712 80),(R Z4368 u22 22),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5165 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6040,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3545,Z7790,Z3545,Z3545⟩⟩,⟨⟨(R u27 Z954 27),Z4512,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),Z5360,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),(R (R Z6762 u4 4) u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4124,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1379 91),(R Z4672 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z5545,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3193,Z6993,Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4270,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1535,(R Z5039 u112 112),Z1535,Z1535⟩,⟨(R u52 Z2544 52),(R (R Z5843 u56 56) u112 112),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3319,Z7280,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z754 80),(R Z4408 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1761 u102 102),Z5203,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2781,Z6362,Z2781,Z2781⟩,Z3591⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z4544,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u72 Z2044 72),(R (R Z5399 u56 56) u112 112),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2951 57),(R (R Z6800 u4 4) u68 68),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4160,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),Z4704,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z5596,Z2342,Z2342⟩,⟨Z3209,Z7030,Z3209,Z3209⟩⟩,⟨⟨Z666,(R Z4300 u56 56),Z666,Z666⟩,⟨Z1552,Z5078,Z1552,Z1552⟩,⟨(R Z2590 u116 116),(R (R (R Z5958 u4 4) u68 68) u71 71),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3386,Z7376,Z3386,Z3386⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4446,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u52 Z1824 52),Z5255,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2831 u56 56),(R (R Z6715 u4 4) u68 68),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3639⟩,⟨⟨(R Z1147 u88 88),(R Z4576 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,(R Z5426 u22 22),Z2136,Z2136⟩,⟨Z2998,(R (R Z6843 u4 4) u68 68),Z2998,Z2998⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4620,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),(R Z5470 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3118 57),(R (R Z6876 u4 4) u68 68),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z495,Z4202,Z495,Z495⟩,⟨(R u21 Z1455 21),Z4939,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2398,(R Z5713 u56 56),Z2398,Z2398⟩,⟨Z3264,(R Z7144 u71 71),Z3264,Z3264⟩⟩,⟨⟨(R u80 Z700 80),(R Z4346 u22 22),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1598 91),(R Z5111 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2657 52),(R (R Z6007 u4 4) u68 68),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3463,Z7743,Z3463,Z3463⟩⟩,⟨⟨Z926,(R Z4488 u112 112),Z926,Z926⟩,⟨(R u101 Z1901 101),Z5334,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z6745 u4 4) u68 68) u71 71),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1351,(R Z4652 u112 112),Z1351,Z1351⟩,⟨(R u108 Z2263 108),(R (R Z5499 u22 22) u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3174,Z6923,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z548 91),Z4244,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1510,(R Z4995 u112 112),Z1510,Z1510⟩,⟨(R (R Z2457 u16 16) u44 44),Z5778,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3297,Z7238,Z3297,Z3297⟩⟩,⟨⟨Z716,Z4378,Z716,Z716⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5178,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),Z6080,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3551⟩,⟨⟨(R u91 Z971 91),Z4520,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1986 101),Z5372,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2938 121),(R (R Z6769 u4 4) u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z4132 u22 22),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1383 91),(R Z4680 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z5572,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3197,Z7000,Z3197,Z3197⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4278,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1539,Z5048,Z1539,Z1539⟩,⟨(R u52 Z2557 52),(R Z5850 u112 112),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3337,Z7312,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z804 80),Z4416,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1787,(R (R Z5215 u22 22) u112 112),Z1787,Z1787⟩,⟨Z2794,Z6545,Z2794,Z2794⟩,Z3603⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4552,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),Z5403,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R (R Z6805 u4 4) u68 68),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3833⟩⟩,⟨⟨⟨(R (R u72 (R (R Z402 u68 68) u71 71) 72) u88 88),Z4168,(R (R u72 (R (R Z402 u68 68) u71 71) 72) u88 88),(R (R u72 (R (R Z402 u68 68) u71 71) 72) u88 88)⟩,⟨(R u27 Z1401 27),(R Z4712 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),(R (R Z5634 u56 56) u112 112),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3232,(R Z7047 u71 71),Z3232,Z3232⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨(R u27 Z1560 27),Z5083,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,(R (R Z5963 u4 4) u68 68),Z2594,Z2594⟩,⟨Z3415,Z7516,Z3415,Z3415⟩⟩,⟨⟨(R Z878 u85 85),(R Z4454 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u108 Z1846 108),(R Z5295 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2839,(R (R Z6722 u4 4) u68 68),Z2839,Z2839⟩,Z3645⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z4584,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u108 Z2145 108),(R Z5433 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6848 u4 4) u68 68),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4598,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2154 108),(R Z5444 u22 22),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3052,(R (R Z6855 u4 4) u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1422 91),Z4722,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z5650,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3240,(R Z7066 u71 71),Z3240,Z3240⟩⟩,⟨⟨Z680,(R Z4320 u22 22),Z680,Z680⟩,⟨(R u27 Z1571 27),(R Z5089 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,(R (R Z5986 u4 4) u68 68),Z2639,Z2639⟩,⟨Z3437,Z7554,Z3437,Z3437⟩⟩,⟨⟨(R Z906 u22 22),Z4464,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1880 37),Z5305,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2850,(R (R Z6729 u4 4) u68 68),Z2850,Z2850⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4630,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2201 108),(R Z5479 u22 22),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3138 121),(R Z6893 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z505,Z4216,Z505,Z505⟩,⟨(R Z1494 u85 85),Z4949,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,(R Z5737 u112 112),Z2427,Z2427⟩,⟨Z3271,Z7174,Z3271,Z3271⟩⟩,⟨⟨Z705,(R (R Z4355 u22 22) u56 56),Z705,Z705⟩,⟨(R u80 Z1635 80),(R Z5131 u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z6018 u4 4) u68 68),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3495,Z7762,Z3495,Z3495⟩⟩,⟨⟨Z932,(R Z4498 u56 56),Z932,Z932⟩,⟨(R u37 Z1959 37),(R Z5348 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2915 57),(R (R Z6753 u4 4) u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4110,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1356,(R (R Z4660 u56 56) u112 112),Z1356,Z1356⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5525 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3182,Z6948,Z3182,Z3182⟩⟩,⟨⟨(R u91 Z558 91),(R Z4254 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1524 u22 22),Z5019,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u121 Z2516 121),(R Z5785 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3308,Z7254,Z3308,Z3308⟩⟩,⟨⟨Z738,Z4390,Z738,Z738⟩,⟨(R Z1733 u38 38),(R Z5187 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2753,(R Z6167 u71 71),Z2753,Z2753⟩,Z3570⟩,⟨⟨Z989,Z4530,Z989,Z989⟩,⟨Z2011,Z5381,Z2011,Z2011⟩,⟨(R u121 Z2943 121),(R (R Z6776 u4 4) u68 68),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4142,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),Z4690,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z5588,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3202,Z7011,Z3202,Z3202⟩⟩,⟨⟨(R Z639 u5 5),(R Z4288 u112 112),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1544,Z5061,Z1544,Z1544⟩,⟨Z2577,Z5860,Z2577,Z2577⟩,⟨Z3375,Z7359,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4430,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1813,Z5241,Z1813,Z1813⟩,⟨(R Z2804 u102 102),Z6562,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3618⟩,⟨⟨Z1140,(R Z4562 u112 112),Z1140,Z1140⟩,⟨(R u121 Z2109 121),Z5409,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4606 u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2158 108),(R (R Z5457 u22 22) u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3097 108),(R (R Z6861 u4 4) u68 68),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨(R u91 Z1426 91),Z4730,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2381 u102 102) u112 112),Z5675,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3251,(R Z7128 u71 71),Z3251,Z3251⟩⟩,⟨⟨Z690,(R Z4328 u22 22),Z690,Z690⟩,⟨(R u91 Z1585 91),(R Z5093 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2645 u116 116),(R (R Z5994 u4 4) u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3446,Z7696,Z3446,Z3446⟩⟩,⟨⟨Z914,Z4472,Z914,Z914⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5317 u22 22),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2856,(R (R (R Z6734 u4 4) u68 68) u71 71),Z2856,Z2856⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1328,Z4638,Z1328,Z1328⟩,⟨Z2222,(R (R Z5488 u22 22) u112 112),Z2222,Z2222⟩,⟨(R u121 Z3149 121),Z6906,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z509,(R Z4226 u112 112),Z509,Z509⟩,⟨(R Z1499 u85 85),Z4979,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2432 u112 112),(R (R Z5770 u56 56) u112 112),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3280,Z7182,Z3280,Z3280⟩⟩,⟨⟨(R u80 Z709 80),(R Z4362 u22 22),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1651 80),Z5139,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6024 u4 4) u68 68),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3521,Z7775,Z3521,Z3521⟩⟩,⟨⟨Z936,Z4506,Z936,Z936⟩,⟨(R u37 Z1969 37),Z5357,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),(R (R Z6758 u4 4) u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4118,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1372 27),(R Z4667 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2276,Z5529,Z2276,Z2276⟩,⟨Z3187,Z6982,Z3187,Z3187⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4264,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1531,(R Z5032 u56 56),Z1531,Z1531⟩,⟨(R u121 Z2532 121),(R (R Z5819 u56 56) u112 112),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3314 u112 112),Z7259,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R Z749 u16 16),Z4400,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1752,Z5196,Z1752,Z1752⟩,⟨(R (R Z2778 u22 22) u38 38),Z6254,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3578⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z4538 u56 56),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5393 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z6796 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3817⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4152,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1394,Z4698,Z1394,Z1394⟩,⟨Z2329,Z5592,Z2329,Z2329⟩,⟨Z3206,Z7026,Z3206,Z3206⟩⟩,⟨⟨(R Z644 u5 5),Z4296,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1549,Z5072,Z1549,Z1549⟩,⟨Z2587,(R (R Z5954 u4 4) u68 68),Z2587,Z2587⟩,⟨Z3382,Z7371,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4438,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1818,Z5249,Z1818,Z1818⟩,⟨(R Z2827 u56 56),Z6610,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3633⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z4570,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2124,Z5417,Z2124,Z2124⟩,⟨(R u121 Z2980 121),(R (R Z6839 u4 4) u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4614,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2163,(R Z5463 u22 22),Z2163,Z2163⟩,⟨(R u57 Z3110 57),(R (R Z6872 u4 4) u68 68),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z478,(R Z4196 u22 22),Z478,Z478⟩,⟨(R u91 Z1430 91),Z4925,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z5699,Z2389,Z2389⟩,⟨Z3260,(R Z7135 u71 71),Z3260,Z3260⟩⟩,⟨⟨(R Z697 u16 16),(R Z4338 u22 22),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u91 Z1592 91),Z5103,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2651 52),(R (R Z6000 u4 4) u68 68),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3456,Z7738,Z3456,Z3456⟩⟩,⟨⟨Z922,Z4480,Z922,Z922⟩,⟨(R u101 Z1897 101),Z5327,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2888,(R (R (R Z6740 u4 4) u68 68) u71 71),Z2888,Z2888⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R Z4094 u112 112),Z35,Z35⟩,⟨Z1345,Z4646,Z1345,Z1345⟩,⟨(R u108 Z2257 108),(R (R Z5492 u22 22) u112 112),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3161,Z6916,Z3161,Z3161⟩⟩,⟨⟨(R u27 Z518 27),Z4234,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z4992,Z1504,Z1504⟩,⟨Z2438,Z5774,Z2438,Z2438⟩,⟨Z3292,Z7205,Z3292,Z3292⟩⟩,⟨⟨(R u80 Z713 80),Z4370,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5171,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6060,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3546,Z7803,Z3546,Z3546⟩⟩,⟨⟨(R u91 Z964 91),Z4514,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1973 37),Z5361,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),(R (R Z6763 u4 4) u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4126,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1380 91),Z4674,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),Z5546,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3194,Z6995,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z592 80),Z4272,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1536,(R Z5040 u112 112),Z1536,Z1536⟩,⟨(R u52 Z2553 52),(R Z5844 u112 112),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3322,Z7281,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z757 80),Z4410,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1763 u102 102),Z5205,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2784,Z6494,Z2784,Z2784⟩,Z3593⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z4546,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u72 Z2047 72),(R Z5400 u112 112),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 Z2952 57),(R (R Z6801 u4 4) u68 68),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4162 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z4706,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z5599,Z2345,Z2345⟩,⟨Z3210,Z7036,Z3210,Z3210⟩⟩,⟨⟨Z668,Z4302,Z668,Z668⟩,⟨(R u27 Z1554 27),Z5079,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2591 u116 116),(R (R (R Z5959 u4 4) u68 68) u71 71),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3388,Z7383,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z859 65),Z4448,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u52 Z1830 52),Z5256,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2834,(R (R Z6717 u4 4) u68 68),Z2834,Z2834⟩,Z3641⟩,⟨⟨Z1148,Z4578,Z1148,Z1148⟩,⟨(R Z2138 u44 44),(R Z5428 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6845 u4 4) u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4622 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),(R Z5472 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3123 57),(R (R Z6877 u4 4) u68 68),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z497,Z4204,Z497,Z497⟩,⟨(R u21 Z1461 21),Z4940,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2401,Z5714,Z2401,Z2401⟩,⟨Z3265,(R Z7162 u71 71),Z3265,Z3265⟩⟩,⟨⟨(R u80 Z701 80),(R Z4348 u22 22),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1606,Z5115,Z1606,Z1606⟩,⟨(R u52 Z2661 52),(R (R Z6008 u4 4) u68 68),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3465,Z7747,Z3465,Z3465⟩⟩,⟨⟨Z927,Z4490,Z927,Z927⟩,⟨(R u101 Z1902 101),(R Z5336 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R (R Z6746 u4 4) u68 68) u71 71),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1352,(R Z4654 u112 112),Z1352,Z1352⟩,⟨(R u108 Z2264 108),(R (R Z5503 u22 22) u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3178,Z6924,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z550 91),Z4246,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,Z4997,Z1512,Z1512⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z5779 u56 56),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3299,Z7242,Z3299,Z3299⟩⟩,⟨⟨Z717,Z4382,Z717,Z717⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5180,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),Z6098,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3563⟩,⟨⟨(R u91 Z977 91),Z4522,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1987 101),Z5376,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2939 121),(R (R Z6770 u4 4) u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4134,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1384 91),Z4682,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),Z5574,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3198,Z7003,Z3198,Z3198⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4280,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1540,Z5049,Z1540,Z1540⟩,⟨Z2560,(R Z5851 u112 112),Z2560,Z2560⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4422,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1788,(R Z5221 u22 22),Z1788,Z1788⟩,⟨Z2797,Z6546,Z2797,Z2797⟩,Z3613⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4554,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),(R Z5404 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),(R (R Z6829 u4 4) u68 68),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3835⟩⟩,⟨⟨⟨Z406,Z4170,Z406,Z406⟩,⟨(R u27 Z1402 27),(R Z4714 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),(R Z5636 u112 112),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3233,(R Z7052 u71 71),Z3233,Z3233⟩⟩,⟨⟨Z676,Z4310,Z676,Z676⟩,⟨(R u27 Z1564 27),(R Z5084 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2597 52),(R (R Z5964 u4 4) u68 68),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3417,Z7525,Z3417,Z3417⟩⟩,⟨⟨Z883,(R Z4456 u56 56),Z883,Z883⟩,⟨(R u108 Z1849 108),(R Z5296 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2840,(R (R Z6723 u4 4) u68 68),Z2840,Z2840⟩,Z3651⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z4586,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2147 108),(R (R Z5436 u22 22) u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6850 u4 4) u68 68),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30598 ok30598)
